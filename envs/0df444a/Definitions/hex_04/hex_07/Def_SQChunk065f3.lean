-- Prove2me | Definitions.hex_04.hex_07.Def_SQChunk065f3
-- name    : SQChunk065f3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:07:39.194691+00:00
-- url     : https://prove2.me/theorems/04076ee6-69bc-52ae-bf4d-8c9940572944
-- title:
--   SQChunk065f3
-- statement:
--   SQChunk065f3 is a chunk in the square_exponent development, following the published SQChunk065f2 chunk. It continues the Sphere Surface Ledger argument, importing only that published predecessor chunk.

import Definitions.hex_ac.hex_f8.Def_SQChunk065f2

set_option autoImplicit false

/-! # Incidence, stationary positions, and selection of the next mover -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Function
open scoped Classical
variable {F T V E X : Type} {r t P g H U : ℕ}

def Cell.positions (c : Cell F r t T E X) := c.stations.map Station.pos ++ c.ports.map Prod.snd

namespace Stage

variable (s : Stage F r t T V E X)

def ports (v : V) := (s.scene.cell v).ports

/-- A static, loopless seam incidence pattern. -/
structure Layout (src dst : E → V) (g : ℕ) : Prop where
  loopless : ∀ i, src i ≠ dst i
  incident : ∀ v i, i ∈ (s.ports v).map Prod.fst ↔ src i = v ∨ dst i = v
  unique : ∀ v, ((s.ports v).map Prod.fst).Nodup
  degree : ∀ v, (s.ports v).length ≤ g

/-- Dynamic invariants of the motion procedure. -/
structure Valid (U : ℕ) : Prop where
  distinct : ∀ v, (s.scene.cell v).positions.Nodup
  collector : ∀ v, ∃ u ∈ (s.scene.cell v).stations, u.label.role = .collector
  bound : ∀ v u, u ∈ (s.scene.cell v).stations → u.label.role.clock ≤ U
  focus : ∀ v u, u ∈ (s.scene.cell v).stations → u.label.role.clock ≠ 0 →
    ∀ w b, b ∈ (s.scene.cell w).stations → b.label.role.clock ≠ 0 → w = v ∧ b = u

def Stopped : Prop := ∀ v u, u ∈ (s.scene.cell v).stations → ∀ n, u.label.role ≠ .active n

def Room (M N : ℕ) : Prop := ∀ v, (s.scene.cell v).positions.length ≤ M ∧
  (s.scene.cell v).bigA s.scene.level + sumB (s.scene.cell v).stations ≤ N

abbrev Reach [Field F] (P g H U : ℕ) (y : Stage F r t T V E X) :=
  Relation.ReflTransGen (Step P g H U) s y

variable [Field F] {s} {s' : Stage F r t T V E X}

theorem Step.ports_eq (h : Step P g H U s s') : s'.ports = s.ports := by
  funext i
  cases h with
  | perm v ls hs =>
    by_cases hi : i = v <;> simp [ports, put, Scene.put, hi]
  | expire v c u hv =>
    by_cases hi : i = v <;> simp [ports, freeze, put, Scene.put, hi, hv, Cell.insert]
  | merge v c a b n hv =>
    by_cases hi : i = v <;> simp [ports, put, Scene.put, hi, hv, Cell.insert]
  | cross v w j L R u a S k n hv hw ne =>
    by_cases hi : i = w
    · simp [ports, advance, Scene.crossed, hi, hw, Passage.right, Cell.insert, Cell.pull]
    by_cases hi' : i = v
    · simp [ports, advance, Scene.crossed, hi', ne, hv, Passage.left, Cell.insert, Cell.pull]
    simp [ports, advance, Scene.crossed, hi, hi', Cell.pull]

theorem Step.edges_eq (h : Step P g H U s s') : s'.edges = s.edges :=
  congrArg (fun f => fun v => ((f v).map Prod.fst).toFinset) h.ports_eq

theorem Step.layout {src dst : E → V} (h : Step P g H U s s') (a : s.Layout src dst g) :
    s'.Layout src dst g :=
  ⟨a.loopless, h.ports_eq.symm ▸ a.incident, h.ports_eq.symm ▸ a.unique, h.ports_eq.symm ▸ a.degree⟩

end Stage
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-!
# Energy and progress of the motion procedure

Each active mark keeps one reserve; a stationary residue has no reserve.
All energies use units of `1 / (2P)`. In particular the public seam
energy is multiplied by `P`.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
open Finset Function
open scoped Classical

variable {F T E V X : Type} {r t P H g U : ℕ}

def Role.mobile (M : ℕ) : Role → ℕ → ℕ
  | .active _, e => e + M
  | .residue, e => e
  | .collector, _ => 0

def Role.collected : Role → ℕ → ℕ
  | .collector, e => e
  | _, _ => 0

def Role.fuel (U : ℕ) : Role → ℕ
  | .active i => 2 + 2 * (U - i)
  | _ => 1

namespace Stage
variable (s : Stage F r t T V E X)

/-- A local sum over the marks, independent of their order and tables. -/
def tally (P : ℕ) (f : Role → ℕ → ℕ) (v : V) :=
  ((s.scene.cell v).stations.map (fun u => f u.label.role (energyOf P u))).sum

def ledger [Fintype V] (P H : ℕ) : Ledger V E where
  mobile := s.tally P (Role.mobile (2 * P * H))
  collected := s.tally P Role.collected
  seam e := P * s.scene.level e
  hits := s.hits
  clock := ∑ v, s.tally P (fun r _ => r.clock) v
  expired := s.expired

/-- Each remaining hop pays for the new residue and one step of progress. -/
def potential [Fintype V] (U : ℕ) := ∑ v, s.tally 0 (fun r _ => r.fuel U) v

private theorem tally_perm (v : V) (ls : List s.St) (hs : (s.scene.cell v).stations.Perm ls)
    (f : Role → ℕ → ℕ) (w : V) :
    (s.put v ⟨(s.scene.cell v).ports, ls⟩).tally P f w = s.tally P f w := by
  by_cases he : w = v
  · subst w
    simp only [tally, put, Scene.put, update_self]
    exact (hs.symm.map _).sum_eq
  · simp [tally, put, Scene.put, he]

private theorem tally_freeze (v : V) (c : s.Ct) (u : s.St)
    (hv : s.scene.cell v = c.insert u) (f : Role → ℕ → ℕ) (w : V) :
    (s.freeze v c u).tally P f w + (if w = v then f u.label.role (energyOf P u) else 0) =
    s.tally P f w + (if w = v then f .collector (energyOf P u) else 0) := by
  by_cases he : w = v
  · subst w
    simp [tally, freeze, put, Scene.put, hv, Cell.insert, energyOf, add_comm, add_left_comm]
  · simp [tally, freeze, put, Scene.put, he]

private theorem tally_merge (v : V) (c : s.Ct) (a b u : s.St)
    (hv : s.scene.cell v = (c.insert b).insert a) (f : Role → ℕ → ℕ) (w : V) :
    (s.put v (c.insert u)).tally P f w +
      (if w = v then f a.label.role (energyOf P a) + f b.label.role (energyOf P b) else 0) =
    s.tally P f w + (if w = v then f u.label.role (energyOf P u) else 0) := by
  by_cases he : w = v
  · subst w
    simp [tally, put, Scene.put, hv, Cell.insert, add_comm, add_left_comm, add_assoc]
  · simp [tally, put, Scene.put, he]

variable [Field F]

private theorem tally_cross (P' : ℕ) (v w : V) (j : E) (L R : s.Sock) (u : s.St) (a : Passage P u)
    (S : Lower F r) (i : a.Branch)
    (hv : s.scene.cell v = (L.plug j a.z).insert u) (hw : s.scene.cell w = R.plug j a.y)
    (ne : v ≠ w) (f : Role → ℕ → ℕ) (z : V) :
    (s.advance a v w j L R S i).tally P' f z +
      (if z = v then f u.label.role (energyOf P' u) else 0) =
    s.tally P' f z +
      (if z = v then f .residue (energyOf P' (a.leaves (Tag.leave s.hidden.length) i)) else 0) +
      (if z = w then f (.active (u.label.role.clock + 1))
        (energyOf P' (a.arrives (u.label.take s.hidden.length) S i)) else 0) := by
  by_cases h : z = w
  · simp [tally, advance, Scene.crossed, h, hw, ne.symm, Passage.right, Cell.insert, Cell.pull, Station.pull,
      Passage.arrives, transfer, Tag.take, energyOf, Function.comp_def, add_comm]
  by_cases h' : z = v
  · simp [tally, advance, Scene.crossed, h', hv, ne, Passage.left, Cell.insert, Cell.pull, Station.pull,
      Passage.leaves, residue, Tag.leave, energyOf, Function.comp_def, add_comm, add_left_comm]
  simp [tally, advance, Scene.crossed, h, h', Cell.pull, Station.pull, energyOf, Function.comp_def]


variable [Fintype V]

omit [Field F] in
theorem potential_perm (v : V) (ls : List s.St) (hs : (s.scene.cell v).stations.Perm ls) :
    (s.put v ⟨(s.scene.cell v).ports, ls⟩).potential U = s.potential U := by
  simp only [potential, s.tally_perm v ls hs]

omit [Field F] in
theorem potential_expire (v : V) (c : s.Ct) (u : s.St)
    (hv : s.scene.cell v = c.insert u) (ha : u.label.role = .active U) :
    (s.freeze v c u).potential U < s.potential U := by
  have h := sum_congr rfl fun z (_ : z ∈ univ) =>
    s.tally_freeze (P := 0) v c u hv (fun r _ => r.fuel U) z
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ha] at h
  change (s.freeze v c u).potential U + (2 + 2 * (U - U)) = s.potential U + 1 at h
  omega

omit [Field F] in
theorem potential_merge (v : V) (c : s.Ct) (a b u : s.St) {n : ℕ}
    (hv : s.scene.cell v = (c.insert b).insert a) (ha : b.label.role = .active n)
    (hj : u.label = a.label.join b.label) :
    (s.put v (c.insert u)).potential U < s.potential U := by
  have h := sum_congr rfl fun z (_ : z ∈ univ) =>
    s.tally_merge (P := 0) v c a b u hv (fun r _ => r.fuel U) z
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h
  change (s.put v (c.insert u)).potential U + (a.label.role.fuel U + b.label.role.fuel U) =
    s.potential U + u.label.role.fuel U at h
  have ht : u.label.role.fuel U < a.label.role.fuel U + b.label.role.fuel U := by
    cases he : a.label.role <;> simp [hj, Tag.join, he, ha, Role.fuel]
  omega

theorem potential_advance (v w : V) (j : E) (L R : s.Sock) (u : s.St) (a : Passage P u)
    (S : Lower F r) (i : a.Branch) {n : ℕ}
    (hv : s.scene.cell v = (L.plug j a.z).insert u) (hw : s.scene.cell w = R.plug j a.y)
    (ne : v ≠ w) (ha : u.label.role = .active n) (hn : n < U) :
    (s.advance a v w j L R S i).potential U < s.potential U := by
  have h := sum_congr rfl fun z (_ : z ∈ univ) =>
    s.tally_cross 0 v w j L R u a S i hv hw ne (fun r _ => r.fuel U) z
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ha] at h
  change (s.advance a v w j L R S i).potential U + (2 + 2 * (U - n)) =
    s.potential U + 1 + (2 + 2 * (U - (n + 1))) at h
  omega

omit [Field F] in
theorem potential_le (U : ℕ) :
    s.potential U ≤ (2 + 2 * U) * ∑ v, (s.scene.cell v).stations.length := by
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  unfold tally
  generalize (s.scene.cell v).stations = us
  induction us with
  | nil => simp
  | cons a as ih =>
    have h : a.label.role.fuel U ≤ 2 + 2 * U := by cases a.label.role <;> simp [Role.fuel] <;> omega
    simpa [mul_add, add_comm] using Nat.add_le_add h ih

variable [Fintype E] {s} {s' : Stage F r t T V E X}

omit [Fintype V] [Fintype E] in
/-- At a continued fusion the total mobile energy does not grow.
Only terminal fusion is allowed a positive Laurent order. -/
private theorem merge_bounds (a b : s.St) {n k l : ℕ} {j : ℤ} {q : ℤ × ℤ}
    (ha : b.label.role = .active n) (hq : q ∈ merges P a b k l j)
    (bound : j ≤ if a.label.role = .collector then (g * (energyOf P b + 2 * P * H) : ℕ) else 0) :
    let c := mergeAt a b (a.label.join b.label) q
    let μ := if a.label.role = .collector then energyOf P b + 2 * P * H else 0
    let mob := Role.mobile (2 * P * H)
    mob c.label.role (energyOf P c) + μ ≤
      mob a.label.role (energyOf P a) + mob b.label.role (energyOf P b) ∧
    Role.collected c.label.role (energyOf P c) ≤
      Role.collected a.label.role (energyOf P a) + Role.collected b.label.role (energyOf P b)
        + (1 + 2 * g) * μ ∧
    c.label.role.clock ≤ a.label.role.clock + b.label.role.clock := by
  intro c μ mob
  have hc : c.label = a.label.join b.label := rfl
  have he : (energyOf P c : ℤ) = energyOf P a + energyOf P b + 2 * j :=
    energy_merge P a b _ hq
  cases hr : a.label.role <;>
    simp [hc, Tag.join, ha, hr, mob, Role.mobile, Role.collected, Role.clock, μ, -Nat.cast_add, -Nat.cast_mul] at bound ⊢
  · omega
  · omega
  · have nonneg : (0 : ℤ) ≤ (2 * P * H : ℕ) := by positivity
    rw [← Nat.cast_le (α := ℤ)]
    push_cast at bound nonneg ⊢
    linarith only [he, bound, nonneg]

theorem Step.budget (h : Step P g H U s s') :
    Ledger.Budget s.edges g (2 * P * H) U (s.ledger P H) (s'.ledger P H) := by
  let M := 2 * P * H
  let mob := Role.mobile M
  let col := Role.collected
  let clk := fun (r : Role) (_ : ℕ) => r.clock
  cases h with
  | perm v ls hs =>
    have he : (s.put v ⟨(s.scene.cell v).ports, ls⟩).ledger P H = s.ledger P H := by
      have ht (f) := funext (s.tally_perm (P := P) v ls hs f)
      simp only [ledger, ht]
      rfl
    rw [he]
    exact .refl
  | expire v c u hv ha =>
    let q := s.freeze v c u
    refine Ledger.Budget.collect (fun w => if w = v then energyOf P u else 0) ?_ ?_ rfl rfl ?_
    · intro w
      have h := s.tally_freeze (P := P) v c u hv mob w
      change q.tally P mob w + (if w = v then energyOf P u else 0) ≤ s.tally P mob w
      rw [ha] at h
      change q.tally P mob w + (if w = v then energyOf P u + M else 0) =
        s.tally P mob w + (if w = v then 0 else 0) at h
      split_ifs at h ⊢ <;> omega
    · intro w
      have h := s.tally_freeze (P := P) v c u hv col w
      change q.tally P col w ≤ s.tally P col w + (1 + 2 * g) * (if w = v then energyOf P u else 0)
      rw [ha] at h
      change q.tally P col w + (if w = v then 0 else 0) =
        s.tally P col w + (if w = v then energyOf P u else 0) at h
      have := Nat.le_mul_of_pos_left (energyOf P u) (show 0 < 1 + 2 * g by omega)
      split_ifs at h ⊢ <;> omega
    · have h := sum_congr rfl fun w (_ : w ∈ univ) => s.tally_freeze (P := P) v c u hv clk w
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ha] at h
      change (q.ledger P H).clock + U = (s.ledger P H).clock + 0 at h
      change U * (s.expired + 1) + (q.ledger P H).clock ≤ U * s.expired + (s.ledger P H).clock
      rw [mul_add]
      omega
  | merge v c a b n hv ha _ j q hq bound =>
    let u := mergeAt a b (a.label.join b.label) q
    let y := s.put v (c.insert u)
    let μ := if a.label.role = .collector then energyOf P b + M else 0
    obtain ⟨h₁, h₂, h₃⟩ := merge_bounds a b ha hq bound
    change mob u.label.role (energyOf P u) + μ ≤
      mob a.label.role (energyOf P a) + mob b.label.role (energyOf P b) at h₁
    change col u.label.role (energyOf P u) ≤
      col a.label.role (energyOf P a) + col b.label.role (energyOf P b) + (1 + 2 * g) * μ at h₂
    refine Ledger.Budget.collect (fun w => if w = v then μ else 0) ?_ ?_ rfl rfl ?_
    · intro w
      have h := s.tally_merge (P := P) v c a b u hv mob w
      change (s.put v (c.insert u)).tally P mob w + (if w = v then μ else 0) ≤ s.tally P mob w
      split_ifs at h ⊢ <;> omega
    · intro w
      have h := s.tally_merge (P := P) v c a b u hv col w
      change (s.put v (c.insert u)).tally P col w ≤ s.tally P col w + (1 + 2 * g) * (if w = v then μ else 0)
      split_ifs at h ⊢ <;> omega
    · have h := sum_congr rfl fun w (_ : w ∈ univ) => s.tally_merge (P := P) v c a b u hv clk w
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h
      change (y.ledger P H).clock + (a.label.role.clock + b.label.role.clock) =
        (s.ledger P H).clock + u.label.role.clock at h
      change u.label.role.clock ≤ a.label.role.clock + b.label.role.clock at h₃
      change U * s.expired + (y.ledger P H).clock ≤ U * s.expired + (s.ledger P H).clock
      omega
  | cross v w j L R u a S i n hv hw ne he hh ha =>
    let q := s.advance a v w j L R S i
    let l := energyOf P (a.leaves (Tag.leave s.hidden.length) i)
    let r := energyOf P (a.arrives (u.label.take s.hidden.length) S i)
    have hl := a.energy_step (Tag.leave s.hidden.length) (u.label.take s.hidden.length) S i
    rw [hh] at hl
    change l + r ≤ energyOf P u ∧ P * i.height + (energyOf P u + M) ≤ P * a.e at hl
    have hw' : j ∈ s.edges w := by simp [edges, hw, Socket.plug]
    refine Ledger.Budget.cross v w j hw' (energyOf P u + M) (r + M) (by omega)
      (by omega) ?_ ?_ ?_ ?_ ?_
    · intro z
      have h := s.tally_cross P v w j L R u a S i hv hw ne mob z
      rw [ha] at h
      change q.tally P mob z + (if z = v then energyOf P u + M else 0) =
        s.tally P mob z + (if z = v then l else 0) + (if z = w then r + M else 0) at h
      change q.tally P mob z + (if z = v then r + M else 0) ≤
        s.tally P mob z + (if z = w then r + M else 0)
      split_ifs at h ⊢ <;> omega
    · funext z
      have h := s.tally_cross P v w j L R u a S i hv hw ne col z
      rw [ha] at h
      change q.tally P col z + (if z = v then 0 else 0) =
        s.tally P col z + (if z = v then 0 else 0) + (if z = w then 0 else 0) at h
      change q.tally P col z = s.tally P col z
      simpa only [ite_self, add_zero] using h
    · intro k
      by_cases hk : k = j
      · simpa [ledger, advance, Scene.crossed, hk, he] using hl.2
      · simp [ledger, advance, Scene.crossed, hk]
    · intro k
      by_cases hk : k = j <;> simp [ledger, advance, hk]
    · have h := sum_congr rfl fun z (_ : z ∈ univ) => s.tally_cross P v w j L R u a S i hv hw ne clk z
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ha] at h
      change (q.ledger P H).clock + n = (s.ledger P H).clock + 0 + (n + 1) at h
      change U * s.expired + (q.ledger P H).clock ≤ U * s.expired + (s.ledger P H).clock + 1
      omega

omit [Fintype V] [Fintype E] in
theorem Step.stations_le (h : Step P g H U s s') (z : V) :
    (s'.scene.cell z).stations.length + (∑ e ∈ s.edges z, s.hits e) ≤
      (s.scene.cell z).stations.length + ∑ e ∈ s.edges z, s'.hits e := by
  cases h with
  | perm v ls hs =>
    by_cases h : z = v <;> simp [put, Scene.put, h, hs.length_eq]
  | expire v c u hv =>
    by_cases h : z = v <;> simp [freeze, put, Scene.put, h, hv, Cell.insert]
  | merge v c a b n hv =>
    by_cases h : z = v <;> simp [put, Scene.put, h, hv, Cell.insert]
  | cross v w j L R u a S i n hv hw ne =>
    have hu e : (s.advance a v w j L R S i).hits e = s.hits e + if e = j then 1 else 0 := by
      by_cases h : e = j <;> simp [advance, h]
    simp_rw [hu, sum_add_distrib, sum_ite_eq']
    by_cases hz : z = w
    · have hj : j ∈ s.edges w := by simp [edges, hw, Socket.plug]
      simp [hz, hj, advance, Scene.crossed, hw, Passage.right, Cell.insert, Cell.pull]
      omega
    by_cases hz' : z = v
    · simp [hz', ne, advance, Scene.crossed, hv, Passage.left, Cell.insert, Cell.pull]
    simp [hz, hz', advance, Scene.crossed, Cell.pull]

def collectors (s : Stage F r t T V E X) := ∑ v, s.tally 0 (fun r _ => r.collected 1) v

omit [Fintype E] in
theorem Step.collectors (h : Step P g H U s s') :
    s'.collectors + s.expired = s.collectors + s'.expired := by
  let f := fun (r : Role) (_ : ℕ) => r.collected 1
  cases h with
  | perm v ls hs =>
    simp only [Stage.collectors, s.tally_perm v ls hs]
    rfl
  | expire v c u hv ha =>
    have h := sum_congr rfl fun z (_ : z ∈ univ) => s.tally_freeze (P := 0) v c u hv f z
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ha] at h
    change (s.freeze v c u).collectors + 0 = s.collectors + 1 at h
    change _ = s.collectors + (s.expired + 1)
    omega
  | merge v c a b n hv ha _ j q =>
    let u := mergeAt a b (a.label.join b.label) q
    have h := sum_congr rfl fun z (_ : z ∈ univ) => s.tally_merge (P := 0) v c a b u hv f z
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ha] at h
    change (s.put v (c.insert u)).collectors + (a.label.role.collected 1 + 0) =
      s.collectors + (a.label.join b.label).role.collected 1 at h
    have he : (a.label.join b.label).role.collected 1 = a.label.role.collected 1 := by
      cases hz : a.label.role <;> simp [Tag.join, hz, ha, Role.collected]
    rw [he] at h
    change (s.put v (c.insert u)).collectors + s.expired = s.collectors + s.expired
    omega
  | cross v w j L R u a S i n hv hw ne he hh ha =>
    have h := sum_congr rfl fun z (_ : z ∈ univ) => s.tally_cross 0 v w j L R u a S i hv hw ne f z
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ha] at h
    change (s.advance a v w j L R S i).collectors + 0 = s.collectors + 0 + 0 at h
    exact congrArg (· + s.expired) (by simpa using h)

omit [Fintype V] [Fintype E] in
theorem Reach.ports_eq (h : s.Reach P g H U s') : s'.ports = s.ports := by
  induction h with
  | refl => rfl
  | tail _ q ih => exact q.ports_eq.trans ih

omit [Fintype V] [Fintype E] in
theorem Reach.edges_eq (h : s.Reach P g H U s') : s'.edges = s.edges :=
  congrArg (fun f => fun v => ((f v).map Prod.fst).toFinset) h.ports_eq

theorem Reach.budget (h : s.Reach P g H U s') :
    Ledger.Budget s.edges g (2 * P * H) U (s.ledger P H) (s'.ledger P H) := by
  induction h with
  | refl => exact .refl
  | tail v q ih => exact ih.trans ((Reach.edges_eq v) ▸ q.budget)

omit [Fintype V] [Fintype E] in
theorem Reach.stations_le (h : s.Reach P g H U s') (v : V) :
    (s'.scene.cell v).stations.length + (∑ e ∈ s.edges v, s.hits e) ≤
      (s.scene.cell v).stations.length + ∑ e ∈ s.edges v, s'.hits e := by
  induction h with
  | refl => rfl
  | tail w q ih =>
    have hz := q.stations_le v
    rw [Reach.edges_eq w] at hz
    omega

omit [Fintype E] in
theorem Reach.collectors (h : s.Reach P g H U s') :
    s'.collectors + s.expired = s.collectors + s'.expired := by
  induction h with
  | refl => rfl
  | tail _ q ih => have := q.collectors; omega
end Stage
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Sphere.Footprint.Load -/

/-!
# Connectivity of the ordinary information carried by moving stations

Selectors are indexed by their cell, and the fresh wire created by a
crossing is indexed by the current stack length. Carrying information
to the neighboring cell extends each footprint along a seam.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
open Relation
open scoped Classical
variable {V E : Type}

abbrev TraceSet (V : Type) := V → Finset (V ⊕ ℕ)

def available (n : ℕ) : V ⊕ ℕ → Prop
  | .inl _ => True
  | .inr j => j < n

def path (src dst : E → V) (u : TraceSet V) (j : V ⊕ ℕ) :=
  EqvGen (fun a b => j ∈ u a ∧ j ∈ u b ∧ ∃ e, src e = a ∧ dst e = b)

structure Tracks (src dst : E → V) (u : TraceSet V) (n : ℕ) : Prop where
  present : ∀ j, (∃ v, j ∈ u v) ↔ available n j
  connected : ∀ j v w, j ∈ u v → j ∈ u w → path src dst u j v w

def carry (u : TraceSet V) (n : ℕ) (s : Finset (V ⊕ ℕ)) (v w : V) : TraceSet V :=
  fun z => if z = v ∨ z = w then insert (.inr n) (u z ∪ s) else u z

variable {src dst : E → V} {u : TraceSet V} {n : ℕ} {s : Finset (V ⊕ ℕ)} {v w : V}

theorem carry_mono (z : V) : u z ⊆ carry u n s v w z := by
  unfold carry
  split_ifs
  · exact fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  · exact Finset.Subset.refl _

theorem tracks_init : Tracks src dst (fun v => {Sum.inl v}) 0 := by
  constructor
  · rintro (v|j)
    · exact ⟨fun _ => trivial, fun _ => ⟨v, by simp⟩⟩
    · simp [available]
  · intro j v w hv hw
    have : v = w := Sum.inl_injective ((Finset.mem_singleton.mp hv).symm.trans
      (Finset.mem_singleton.mp hw))
    subst w
    exact .refl _

theorem Tracks.carry (h : Tracks src dst u n) (hs : s ⊆ u v) (e : E)
    (adj : (src e = v ∧ dst e = w) ∨ (src e = w ∧ dst e = v)) :
    Tracks src dst (carry u n s v w) (n + 1) := by
  let u' := Surface.carry u n s v w
  have entered (j : V ⊕ ℕ) (z : V) (hz : j ∈ u' z) :
      j ∈ u z ∨ (z = v ∨ z = w) ∧ (j = .inr n ∨ j ∈ s) := by
    unfold u' Surface.carry at hz
    split_ifs at hz with ht
    · simp only [Finset.mem_insert, Finset.mem_union] at hz
      tauto
    · exact Or.inl hz
  have both (j : V ⊕ ℕ) (hj : j = .inr n ∨ j ∈ s) : j ∈ u' v ∧ j ∈ u' w := by
    simp only [u', Surface.carry, true_or, or_true, ↓reduceIte, Finset.mem_insert, Finset.mem_union]
    tauto
  have along (j : V ⊕ ℕ) (hj : j = .inr n ∨ j ∈ s) (z : V) (hz : z = v ∨ z = w) :
      path src dst u' j z v := by
    rcases hz with rfl|rfl
    · exact .refl _
    · obtain ⟨hv, hw⟩ := both j hj
      rcases adj with f|f
      · exact .symm _ _ (.rel _ _ ⟨hv, hw, e, f⟩)
      · exact .rel _ _ ⟨hw, hv, e, f⟩
  have earlier (j : V ⊕ ℕ) (x y : V) (hx : j ∈ u x) (hy : j ∈ u y) :
      path src dst u' j x y :=
    EqvGen.mono (fun a b h => ⟨carry_mono _ h.1, carry_mono _ h.2.1, h.2.2⟩) _ _
      (h.connected j x y hx hy)
  have fresh (z : V) : Sum.inr n ∉ u z := fun hj =>
    Nat.lt_irrefl n ((h.present _).mp ⟨z, hj⟩)
  constructor
  · intro j
    have hc : available (n + 1) j ↔ available n j ∨ j = .inr n := by
      cases j <;> simp [available]; omega
    rw [hc, ← h.present]
    constructor
    · rintro ⟨z, hz⟩
      rcases entered j z hz with hh|⟨_, hh|hh⟩
      · exact .inl ⟨z, hh⟩
      · exact .inr hh
      · exact .inl ⟨v, hs hh⟩
    · rintro (⟨z, hz⟩|hj)
      · exact ⟨z, carry_mono z hz⟩
      · exact ⟨v, (both _ (.inl hj)).1⟩
  · intro j x y hx hy
    by_cases hj : j = .inr n ∨ j ∈ s
    · have toSource (z : V) (hz : j ∈ u' z) : path src dst u' j z v := by
        rcases entered j z hz with hh|⟨hh, _⟩
        · rcases hj with rfl|hj
          · exact (fresh z hh).elim
          · exact earlier _ _ _ hh (hs hj)
        · exact along _ hj _ hh
      exact .trans _ _ _ (toSource x hx) (.symm _ _ (toSource y hy))
    · exact earlier _ _ _ ((entered _ _ hx).resolve_right (fun h => hj h.2))
        ((entered _ _ hy).resolve_right (fun h => hj h.2))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end


