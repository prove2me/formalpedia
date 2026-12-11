-- Prove2me | Definitions.hex_c4.hex_e9.Def_SQChunk045
-- name    : SQChunk045
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:04:30.856326+00:00
-- url     : https://prove2.me/theorems/c4e95911-f642-580d-bee6-72212617abc2
-- title:
--   SQChunk045
-- statement:
--   SQChunk045 following staged handoff handoffs/squareexp/chunk_45.lean. Imports include Definitions.Def_SQChunk044 (predecessor chunk 44) plus Def_SQChunk014/015/041; metadata STAGED-READY-DO-NOT-SUBMIT-BY-LANE, sandbox lake build Definitions.Def_SQChunk045 OK wall 36.7s; depends_on_chunks [14,15,41,44].
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_45.lean (gate run133).

import Definitions.hex_da.hex_47.Def_SQChunk014
import Definitions.hex_a4.hex_b5.Def_SQChunk015
import Definitions.hex_ea.hex_04.Def_SQChunk041
import Definitions.hex_dc.hex_08.Def_SQChunk044
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Processor.Capacity -/
/-!
# A fixed template for one copy of the original stations

The label bits select which of the possible labels belong to a worker.
The remaining bits are one pair of blocks per packet, and the exterior
bits of the copies. This format exposes no table values to the controls.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Processor
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h : ℕ} (L : Layout G n r h)

abbrev Tape := Label n r ⊕ (Position n r L.d h × Bool) ⊕ slots a ⊕ slots b
abbrev Gate := G.normalized.V ⊕ Position n r L.d h

def which : L.Tape → Label n r
  | .inl z => z
  | .inr (.inl (p, s)) => Expansion.endpoint p s
  | .inr (.inr (.inl i)) => L.color (.inr (.inl i))
  | .inr (.inr (.inr j)) => L.color (.inr (.inr (.inl j)))

def whereAt : L.Gate → Label n r
  | .inl v => L.color v
  | .inr p => Expansion.endpoint p false

def op : L.Gate → Table F
  | .inl v => G.normalized.table v
  | .inr p => ⟨.bit, .unit, fun x _ => if x = false ∨ ∃ e, L.assign e = p then 1 else 0⟩

private def fromPort (s : Bool) (e : G.End) : L.Tape := .inr (.inl (L.assign e, s))

def arg : (g : L.Gate) → PortsOf (L.op g) → L.Tape
  | .inl (.inl v), i => L.fromPort false (G.portEquiv ⟨v, i⟩)
  | .inl (.inr (.inl i)), .inl _ => .inr (.inr (.inl i))
  | .inl (.inr (.inl i)), .inr _ => L.fromPort true (.inl (.inl i))
  | .inl (.inr (.inr (.inl j))), .inl _ => L.fromPort true (.inr (.inl j))
  | .inl (.inr (.inr (.inl j))), .inr _ => .inr (.inr (.inr j))
  | .inl (.inr (.inr (.inr e))), .inl _ => L.fromPort true (.inr (.inr e))
  | .inl (.inr (.inr (.inr e))), .inr _ => L.fromPort true (.inl (.inr e))
  | .inr p, _ => .inr (.inl (p, false))

private theorem which_station (e : G.End) :
    L.which (L.fromPort false e) = L.color (.inl (G.station e)) :=
  congrArg Prod.fst (L.follows e)

private theorem which_joint (e : G.End) :
    L.which (L.fromPort true e) = L.color (.inr (G.junction e)) :=
  congrArg Prod.snd (L.follows e)

theorem arg_local (v : L.Gate) (i : PortsOf (L.op v)) : L.which (L.arg v i) = L.whereAt v := by
  rcases v with (v | p | q | e) | p
  · exact (L.which_station _).trans (congrArg (fun j => L.color (.inl j)) (G.station_port _))
  · cases i
    · rfl
    · exact L.which_joint _
  · cases i
    · exact L.which_joint _
    · rfl
  · cases i <;> exact L.which_joint _
  · rfl

abbrev LocalTape (i : Fin n) (g : Fin r) := {p : L.Tape // L.which p i = g}
abbrev LocalGate (i : Fin n) (g : Fin r) := {p : L.Gate // L.whereAt p i = g}

def route (i : Fin n) (g : Fin r) (v : L.LocalGate i g) :
    Unit ⊕ PortsOf (L.op v.1) → L.LocalTape i g
  | .inl _ => ⟨.inl (L.whereAt v.1), v.2⟩
  | .inr p => ⟨L.arg v.1 p, by rw [L.arg_local]; exact v.2⟩

def enabled (T : Table F) (x : Unit ⊕ PortsOf T → Bool) :=
  if x (.inl ()) then weight T (x ∘ Sum.inr) else 1

def kernel (i : Fin n) (g : Fin r) (x : L.LocalTape i g → Bool) : F :=
  ∏ v : L.LocalGate i g, enabled (L.op v.1) (x ∘ L.route i g v)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

section
/-!
# Input and gate bounds for a worker template

Count all candidate gates in one label coordinate, before the
report specifies which ones to enable. The original stations are
charged by incident ends. Junctions are binary and padding pins unary.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
open Finset
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r d h M : ℕ} (L : Layout G n r h)

private theorem sum_at {X : Type} [Fintype X] (f : X → Fin r) (g : Fin r) (k : X → ℕ) :
    (∑ p : {v // f v = g}, k p.val) = ∑ v, if f v = g then k v else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) _).symm

private theorem sum_count {X : Type} [Fintype X] (f : X → Fin r) (g : Fin r) (k : ℕ) :
    (∑ v, if f v = g then k else 0) = multiplicity f g * k := by
  rw [← sum_at f g (fun _ => k)]
  simp [multiplicity]

private theorem both_endpoints (i : Fin n) (g : Fin r) :
    multiplicity (fun x : Position n r d h × Bool => Expansion.endpoint x.1 x.2 i) g * r =
      2 * Fintype.card (Position n r d h) := by
  let f (x : Position n r d h × Bool) := Expansion.endpoint x.1 x.2 i
  have he := sum_count f g 1
  rw [mul_one, Fintype.sum_prod_type, sum_comm] at he
  change multiplicity f g * r = _
  rw [← he, sum_mul]
  have e (s : Bool) : (∑ p, if f (p, s) = g then 1 else 0) * r =
      Fintype.card (Position n r d h) := by
    rw [sum_count (fun p => f (p, s)), mul_one]
    exact endpoint_uniform s i g
  simp only [e, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_id]

variable (hv : ∀ z, multiplicity L.color z * r ^ n ≤ 16 * M)
  (hp : Fintype.card (Position n r L.d h) ≤ 13 * M)

include hv hp in
theorem tape_bound (hl : r ^ n ≤ M) (i : Fin n) (g : Fin r) :
    Fintype.card (L.LocalTape i g) * r ≤ 100 * M := by
  let f := fun v => L.color v i
  let ext : slots a ⊕ slots b → G.normalized.V := Sum.elim
    (fun p => .inr (.inl p)) (fun p => .inr (.inr (.inl p)))
  have hi : Function.Injective ext := by rintro (x|x) (y|y) <;> simp [ext]
  have hE : multiplicity (f ∘ ext) g ≤ multiplicity f g := by
    let lift : {v // (f ∘ ext) v = g} → {v // f v = g} := fun v => ⟨ext v.1, v.2⟩
    exact Fintype.card_le_of_injective lift (fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)))
  have hE' := (Nat.mul_le_mul_right r hE).trans (L.vertex_bound hv i g)
  have he : (fun p : slots a ⊕ slots b => L.which (.inr (.inr p)) i) = f ∘ ext := by
    funext p; cases p <;> rfl
  change multiplicity (fun v => L.which v i) g * r ≤ _
  rw [multiplicity_sum, multiplicity_sum]
  change (multiplicity (fun z : Label n r => z i) g +
    (multiplicity (fun x : Position n r L.d h × Bool => Expansion.endpoint x.1 x.2 i) g +
     multiplicity (fun p : slots a ⊕ slots b => L.which (.inr (.inr p)) i) g)) * r ≤ _
  rw [add_mul, add_mul, he, label_uniform, both_endpoints]
  omega

omit [Field F] in
private theorem station_cost (f : G.V → Fin r) (g : Fin r) :
    (∑ v, if f v = g then 1 + G.arity v else 0) =
      multiplicity f g + multiplicity (f ∘ G.station) g := by
  have count {X : Type} [Fintype X] (k : X → Fin r) :
      multiplicity k g = ∑ v, if k v = g then 1 else 0 := by
    rw [sum_count, mul_one]
  rw [count f, count (f ∘ G.station), ← G.portEquiv.sum_comp, Fintype.sum_sigma,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  simp only [Function.comp_apply, G.station_port]
  by_cases he : f v = g <;> simp [he, Diagram.Port, Diagram.arity]

include hv hp in
theorem gate_bound (i : Fin n) (g : Fin r) :
    (∑ v : L.LocalGate i g, (1 + Processor.arity (L.op v.val))) * r ≤ 100 * M := by
  let f := fun v => L.color v i
  let fs := f ∘ Sum.inl
  let fj := f ∘ Sum.inr
  let fp := fun p : Position n r L.d h => Expansion.endpoint p false i
  have h₁ : (multiplicity fs g + multiplicity fj g) * r ≤ 16 * M := by
    rw [← multiplicity_sum f]
    exact L.vertex_bound hv i g
  have h₂ : multiplicity (fs ∘ G.station) g * r ≤ 26 * M :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (L.end_bound hp i g)
  have h₃ : multiplicity fp g * r ≤ 13 * M := (endpoint_uniform false i g).le.trans hp
  rw [sum_at (fun v => L.whereAt v i) g (fun v => 1 + Processor.arity (L.op v)),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  change ((∑ v, if fs v = g then 1 + G.arity v else 0) +
    (∑ v, if fj v = g then 3 else 0) + (∑ v, if fp v = g then 2 else 0)) * r ≤ 100 * M
  rw [station_cost fs g, sum_count fj, sum_count fp]
  nlinarith only [h₁, h₂, h₃, Nat.zero_le (multiplicity fs g * r)]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

/-! # Feeding a station template from one batch of physical assignments -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Processor
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h)

def batches (B : ℕ) : Fin B × Position n r L.d h ≃ Position n r (B * L.d) h where
  toFun t := ((t.2.1.1, finProdFinEquiv (t.1, t.2.1.2)), t.2.2)
  invFun t := ((finProdFinEquiv.symm t.1.2).1, (t.1.1, (finProdFinEquiv.symm t.1.2).2), t.2)
  left_inv _ := by simp only [Equiv.symm_apply_apply]
  right_inv _ := by simp only [Prod.mk.eta, Equiv.apply_symm_apply]

theorem pos_batches (t : Fin B) (e : G.End) : L.pos t e = L.batches B (t, L.assign e) := rfl

def values (mask : Label n r → Bool) (x : Fin B → Val a) (y : Fin B → Val b)
    (s : Bool → L.Slots B) (j : Fin B) : L.Tape → Bool
  | .inl z => mask z
  | .inr (.inl (p, u)) => (s u) (L.batches B (j, p)).1 (L.batches B (j, p)).2
  | .inr (.inr (.inl i)) => bits a (x j) i
  | .inr (.inr (.inr i)) => bits b (y j) i

variable (mask : Label n r → Bool) (x : Fin B → Val a) (y : Fin B → Val b)
    (s : Bool → L.Slots B) (j : Fin B)

theorem weight_vertex (v : G.normalized.V) :
    weight (L.op (.inl v)) (L.values mask x y s j ∘ L.arg (.inl v)) =
      G.normalized.vertex (x j) (y j) (L.read (s v.isRight) j) v := by
  rcases v with v | i | p | e <;> rfl

theorem weight_pin (p : Position n r L.d h) :
    weight (L.op (.inr p)) (L.values mask x y s j ∘ L.arg (.inr p)) =
      L.pin (s false) (L.batches B (j, p)) := by
  have he : (∃ (k : Fin B) (e : G.End), L.pos k e = L.batches B (j, p)) ↔ ∃ e, L.assign e = p := by
    simp only [pos_batches, (L.batches B).injective.eq_iff, Prod.mk.injEq]
    simp
  unfold pin
  simp only [he]
  rfl

/-- Restrict to the potentially active gates before taking their product. -/
theorem kernel_values (i : Fin n) (g : Fin r) (hm : ∀ z, mask z = true → z i = g) :
    L.kernel i g (fun t => L.values mask x y s j t.1) =
      ∏ v : L.Gate, if mask (L.whereAt v) then
        weight (L.op v) (L.values mask x y s j ∘ L.arg v) else 1 := by
  let f (v : L.Gate) := if mask (L.whereAt v) then
    weight (L.op v) (L.values mask x y s j ∘ L.arg v) else 1
  change (∏ v : L.LocalGate i g, f v.1) = ∏ v, f v
  rw [← Finset.prod_subtype (Finset.univ.filter (fun v => L.whereAt v i = g))
    (p := fun v => L.whereAt v i = g) (by simp) f]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro v _ hv
  exact if_neg (fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hm _ h⟩))

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

/-! # Cost of one worker's station template -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Processor Install
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h : ℕ} (L : Layout G n r h) {K q D : ℕ}

omit [Field F] in
private theorem card_ports (T : Table F) : Fintype.card (PortsOf T) = arity T := by
  simp [PortsOf, arity]

private theorem enabled_net (hG : G.Admits D (Cheap F K q)) (v : L.Gate) :
    Weight F (enabled (L.op v))
      ((1 + arity (L.op v)) * (1000 * (rate K q (D + 2) + 1))) := by
  have hd : arity (L.op v) ≤ D + 2 ∧ (arity (L.op v) ≤ 3 ∨ L.op v ∈ Cheap F K q) := by
    rcases v with (v|v)|v
    · exact ⟨(hG v).1.trans (Nat.le_add_right _ _), (hG v).2⟩
    · change 2 ≤ D + 2 ∧ (2 ≤ 3 ∨ _)
      exact ⟨by omega, .inl (by decide)⟩
    · change 1 ≤ D + 2 ∧ (1 ≤ 3 ∨ _)
      exact ⟨by omega, .inl (by decide)⟩
  apply (weight_cheap hd.1 hd.2).branch.mono
  rw [card_ports]
  exact le_of_eq (by ring)

def instructions (i : Fin n) (g : Fin r) :=
  ∑ v : L.LocalGate i g, (1 + arity (L.op v.val))

def bill (i : Fin n) (g : Fin r) (K q D : ℕ) :=
  Fintype.card (L.LocalTape i g) + L.instructions i g * (1002 + 1000 * rate K q (D + 2))

theorem kernel_net (hG : G.Admits D (Cheap F K q)) (i : Fin n) (g : Fin r) :
    Weight F (L.kernel i g) (L.bill i g K q D) := by
  let I (v : L.LocalGate i g) := Unit ⊕ PortsOf (L.op v.val)
  have hp := Weight.sigma_prod (I := I) (fun v => enabled (L.op v.val))
    (fun v => L.enabled_net hG v.val)
  have hp' := hp.pull (fun p : Σ v, I v => L.route i g p.1 p.2)
  refine hp'.mono ?_
  have hsize : Fintype.card (Σ v, I v) = L.instructions i g := by
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro v _
    change Fintype.card (Unit ⊕ PortsOf (L.op v.val)) = _
    rw [Fintype.card_sum, Fintype.card_unit, card_ports]
  rw [hsize, ← Finset.sum_mul]
  change Fintype.card (L.LocalTape i g) + 2 * L.instructions i g +
    L.instructions i g * (1000 * (rate K q (D + 2) + 1)) ≤ L.bill i g K q D
  unfold bill
  exact le_of_eq (by ring)

/-- The same binary script works on arbitrary input data for every
repetition, including arbitrary label activation flags. -/
theorem kernel_script [Fintype F] (hG : G.Admits D (Cheap F K q)) (i : Fin n) (g : Fin r)
    {w : ℕ} (hw : 2 * L.bill i g K q D ≤ 2 ^ w) (idx : L.LocalTape i g → Fin (2 ^ w)) :
    ∃ code, ∀ x, template F w (Sum.elim x code) = L.kernel i g (x ∘ idx) :=
  weight_program (L.kernel_net hG i g) hw idx

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

/-!
# A fixed bank of programmable network templates

Rows can have different template sizes and repetition counts. A single
script is supplied for each row and is reused on all its inputs.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Install Classical

structure Bank (I : Type) where
  width : I → ℕ
  repetitions : I → ℕ

namespace Bank
variable {I : Type} [Fintype I] (b : Bank I) (F : Type) [Field F] [Fintype F]

abbrev Data := Σ i, Fin (2 ^ b.repetitions i) × Fin (2 ^ b.width i)
abbrev Bits := Σ i, Script F (b.width i + 1)

def result (s : b.Data ⊕ b.Bits F → Bool) : F :=
  ∏ i, repeated F (b.width i) (b.repetitions i)
    (Sum.elim (fun p => s (.inl ⟨i, p⟩)) (fun j => s (.inr ⟨i, j⟩)))

def budget : ℕ := ∑ i, templateCost F * 2 ^ (b.repetitions i) * 2 ^ (b.width i) * (b.width i + 2) ^ 3

theorem net : Weight F (b.result F) (b.budget F) := by
  have t := Weight.sigma_prod (fun i => repeated F (b.width i) (b.repetitions i))
    (fun i => repeated_net F (b.width i) (b.repetitions i))
  let e := Equiv.sigmaSumDistrib (fun i => Fin (2 ^ b.repetitions i) × Fin (2 ^ b.width i))
    (fun i => Script F (b.width i + 1))
  unfold budget
  convert t.rename e using 1
  funext s
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (repeated F _ _)
  funext j
  cases j <;> rfl

/-- The choice of the functions and their wiring affects only the scripts. -/
theorem programs {X : I → Type} [∀ i, Fintype (X i)] (f : (i : I) → (X i → Bool) → F)
    (m : I → ℕ) (hf : ∀ i, Weight F (f i) (m i)) (hm : ∀ i, 2 * m i ≤ 2 ^ b.width i)
    (src : ∀ i, X i → Fin (2 ^ b.width i)) :
    ∃ c : b.Bits F → Bool, ∀ s : b.Data → Bool, b.result F (Sum.elim s c) =
      ∏ i, ∏ j : Fin (2 ^ b.repetitions i), f i (fun k => s ⟨i, j, src i k⟩) := by
  choose code hcode using fun i => weight_program (hf i) (hm i) (src i)
  refine ⟨fun z => code z.1 z.2, fun s => ?_⟩
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  exact hcode i (fun k => s ⟨i, j, k⟩)

end Bank
end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-!
# Literal bits for a bank of templates

The zero string marks padding. A program starts with a set bit, then
one bit per worker identifying the active worker, then the script.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Bank

variable {n : ℕ} (b : Bank (Fin n)) (F : Type) [Fintype F] (l r : ℕ)
  (hl : 1 + 3 * r + Fintype.card (b.Bits F) ≤ l)

abbrev LiteralSlot := Unit ⊕ Fin (3 * r) ⊕ b.Bits F

def literalPort : b.LiteralSlot F r ↪ Fin l := by
  let row := ((Equiv.refl (Fin (3 * r))).sumCongr (Fintype.equivFin (b.Bits F))).trans finSumFinEquiv
  let head := ((Equiv.ofUnique Unit (Fin 1)).sumCongr row).trans finSumFinEquiv
  exact head.toEmbedding.trans (Fin.castLEEmb (by omega))

@[simp] theorem literalPort_zero : (b.literalPort F l r hl (.inl ())).val = 0 := rfl

abbrev Literal := Option (Fin (3 * r) × (b.Bits F → Bool))

private def fields : b.Literal F r → b.LiteralSlot F r → Bool
  | none, _ => false
  | some _, .inl _ => true
  | some p, .inr (.inl j) => decide (p.1 = j)
  | some p, .inr (.inr j) => p.2 j

omit [Fintype F] in
private theorem fields_inj : Function.Injective (b.fields F r) := by
  rintro (_|p) (_|q) he
  · rfl
  · exact (Bool.false_ne_true (congrFun he (.inl ()))).elim
  · exact (Bool.false_ne_true (congrFun he (.inl ())).symm).elim
  · apply congrArg some
    apply Prod.ext
    · simpa [fields] using congrFun he (.inr (.inl q.1))
    · exact funext fun j => congrFun he (.inr (.inr j))

def literalCode : b.Literal F r ↪ (Fin l → Bool) := by
  let e := b.literalPort F l r hl
  refine ⟨fun p => Function.extend e (b.fields F r p) (fun _ => false), ?_⟩
  intro p q he
  apply b.fields_inj F r
  funext i
  exact ((e.injective.extend_apply _ _ i).symm.trans (congrFun he (e i))).trans
    (e.injective.extend_apply _ _ i)

private theorem literalCode_at (p : b.Literal F r) (i : b.LiteralSlot F r) :
    b.literalCode F l r hl p (b.literalPort F l r hl i) = b.fields F r p i :=
  (b.literalPort F l r hl).injective.extend_apply (b.fields F r p) (fun _ => false) i

theorem literalCode_pad (p : b.Literal F r) (i : Fin l)
    (hi : i ∉ Set.range (b.literalPort F l r hl)) :
    b.literalCode F l r hl p i = false :=
  Function.extend_apply' (b.fields F r p) (fun _ => false) i hi

@[simp] theorem literalCode_none (i : Fin l) : b.literalCode F l r hl none i = false := by
  by_cases hi : i ∈ Set.range (b.literalPort F l r hl)
  · obtain ⟨j, rfl⟩ := hi
    exact b.literalCode_at F l r hl none j
  · exact b.literalCode_pad F l r hl none i hi

variable (p : Fin (3 * r) × (b.Bits F → Bool))

@[simp] theorem literalCode_flag :
    b.literalCode F l r hl (some p) (b.literalPort F l r hl (.inl ())) = true :=
  b.literalCode_at F l r hl (some p) (.inl ())

@[simp] theorem literalCode_worker (j : Fin (3 * r)) :
    b.literalCode F l r hl (some p) (b.literalPort F l r hl (.inr (.inl j))) = decide (p.1 = j) :=
  b.literalCode_at F l r hl (some p) (.inr (.inl j))

@[simp] theorem literalCode_script (j : b.Bits F) :
    b.literalCode F l r hl (some p) (b.literalPort F l r hl (.inr (.inr j))) = p.2 j :=
  b.literalCode_at F l r hl (some p) (.inr (.inr j))

end OAI.LinearAlgebra.MatrixExponent.Processor.Bank
end

/-! # Reusing one station script in all copies at a site -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Processor
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h) (A : Expansion F n h)
  {hn : 2 ≤ n} {N : ℕ} {R : A.Report r (B * L.d)}

def siteMask (u : Worker r) (z : Label n r) : Bool := decide (A.owner hn N R z = u)

theorem base_kernel (u : Worker r) (i : Fin n) (g : Fin r)
    (ho : ∀ z, A.owner hn N R z = u → z i = g)
    (x : Fin B → Val a) (y : Fin B → Val b) (s : A.Assignment hn N R) :
    L.base A x y s u = ∏ j, L.kernel i g
      (fun t => L.values (siteMask L A (hn := hn) (N := N) (R := R) u) x y (A.rows s) j t.1) := by
  let f := siteMask L A (hn := hn) (N := N) (R := R) u
  have hf : ∀ z, f z = true → z i = g := fun z h => ho _ (of_decide_eq_true h)
  let v (j : Fin B) (q : G.normalized.V) :=
    if A.owner hn N R (L.color q) = u then
      G.normalized.vertex (x j) (y j) (L.read (A.rows s q.isRight) j) q else 1
  let p (t : Position n r (B * L.d) h) :=
    if A.owner hn N R (Expansion.endpoint t false) = u then L.pin (A.rows s false) t else 1
  have hw (j : Fin B) : L.kernel i g (fun t => L.values f x y (A.rows s) j t.1) =
      (∏ q, v j q) * (∏ t, p (L.batches B (j, t))) := by
    rw [kernel_values _ _ _ _ _ _ _ _ hf, Fintype.prod_sum_type]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro q _
      rw [L.weight_vertex f x y (A.rows s) j q]
      simp only [f, siteMask, decide_eq_true_eq, whereAt, v]
    · apply Finset.prod_congr rfl
      intro t _
      rw [L.weight_pin f x y (A.rows s) j t]
      simp only [f, siteMask, decide_eq_true_eq, whereAt]
      rfl
  change L.base A x y s u = ∏ j, L.kernel i g (fun t => L.values f x y (A.rows s) j t.1)
  simp_rw [hw]
  rw [Finset.prod_mul_distrib, base, Fintype.prod_sum_type, Fintype.prod_prod_type]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    rintro (q|q) _ <;> rfl
  · change (∏ t, p t) = _
    rw [← (L.batches B).prod_comp p, Fintype.prod_prod_type]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

/-! # Selecting a worker's active labels and batch copies -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Processor Finset
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h)

/-- Inactive data can be replaced by zero instead of being read remotely. -/
def active (mask : Label n r → Bool) (y : L.Tape → Bool) (t : L.Tape) : Bool :=
  if mask (L.which t) then y t else false

theorem kernel_zero (i : Fin n) (g : Fin r) : L.kernel i g (fun _ => false) = 1 := by
  unfold kernel
  apply prod_eq_one
  intro v _
  rfl

private theorem kernel_active (i : Fin n) (g : Fin r) (mask : Label n r → Bool)
    (x : Fin B → Val a) (y : Fin B → Val b) (s : Bool → L.Slots B) (j : Fin B) :
    L.kernel i g (fun t => L.active mask (L.values mask x y s j) t.val) =
      L.kernel i g (fun t => L.values mask x y s j t.val) := by
  unfold kernel
  apply prod_congr rfl
  intro v _
  by_cases hv : mask (L.whereAt v.val) = true
  · apply congrArg (enabled (L.op v.val))
    funext q
    cases q with
    | inl k => exact if_pos hv
    | inr k => exact if_pos ((congrArg mask (L.arg_local v.val k)).trans hv)
  · have he : mask (L.whereAt v.val) = false := Bool.eq_false_of_not_eq_true hv
    simp [enabled, route, active, which, values, he]

variable (A : Expansion F n h) {hn : 2 ≤ n} {N : ℕ} {R : A.Report r (B * L.d)}

def symbol : Worker r → Fin r
  | .home g | .station g | .packet g => g

def axis (hn : 2 ≤ n) (i : Fin n) : Worker r → Fin n
  | .home _ | .packet _ => i
  | .station _ => other hn i

private theorem owner_here (u : Worker r) (z : Label n r)
    (he : A.owner hn N R z = u) : z (axis hn R.1 u) = symbol u := by
  subst u
  unfold Expansion.owner
  split <;> rfl

/-- Contents of a named bit in one row of the worker's data. -/
def entry (u : Worker r) (x : Fin B → Val a) (y : Fin B → Val b)
    (s : A.Assignment hn N R) (i : Fin n) (j : ℕ) (t : L.LocalTape i (symbol u)) : Bool :=
  if hj : j < B ∧ i = axis hn R.1 u then
    let mask := L.siteMask A (hn := hn) (N := N) (R := R) u
    L.active mask (L.values mask x y (A.rows s) ⟨j, hj.1⟩) t.1
  else false

theorem base_entries (u : Worker r) (x : Fin B → Val a) (y : Fin B → Val b)
    (s : A.Assignment hn N R) (len : Fin n → ℕ) (hl : ∀ i, B ≤ len i) :
    L.base A x y s u =
      ∏ i, ∏ j : Fin (len i), L.kernel i (symbol u) (L.entry A u x y s i j.val) := by
  let i := axis hn R.1 u
  rw [Fintype.prod_eq_single i]
  · rw [L.base_kernel A u i (symbol u) (L.owner_here A u) x y s]
    symm
    rw [prod_padded (Fin.castLEEmb (hl i))]
    · refine prod_congr rfl (fun t _ => ?_)
      have he : (Fin.castLEEmb (hl i) t).val < B ∧ i = axis hn R.1 u := ⟨t.2, rfl⟩
      unfold entry
      simp only [dif_pos he]
      exact L.kernel_active _ _ _ _ _ _ _
    · intro j hj
      have he : ¬ (j.val < B ∧ i = axis hn R.1 u) := fun h => hj ⟨⟨j, h.1⟩, rfl⟩
      unfold entry
      simp only [dif_neg he, kernel_zero]
  · intro k hk
    apply prod_eq_one
    intro j _
    have he : ¬ (j.val < B ∧ k = axis hn R.1 u) := fun h => hk h.2
    unfold entry
    simp only [dif_neg he, kernel_zero]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

/-! # One set of scripts for all reports and all copies -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Processor
variable {F : Type} [Field F] [Fintype F] {a b : Wire} {G : Diagram F a b}
  {n r h B K q D : ℕ} (L : Layout G n r h)
  (M : Bank (Fin n)) (u : Worker r)

/-- The choice of addresses is part of the script. It need not preserve
order, and can be chosen to match the controller's data layout. -/
abbrev Index := (i : Fin n) → L.LocalTape i (symbol u) → Fin (2 ^ M.width i)

theorem station_scripts (hG : G.Admits D (Cheap F K q))
    (hw : ∀ i, 2 * L.bill i (symbol u) K q D ≤ 2 ^ M.width i)
    (hl : ∀ i, B ≤ 2 ^ M.repetitions i) (idx : L.Index M u) :
    ∃ c : M.Bits F → Bool, ∀ (A : Expansion F n h) (hn : 2 ≤ n) (N : ℕ)
      (R : A.Report r (B * L.d)) (x : Fin B → Val a) (y : Fin B → Val b)
      (s : A.Assignment hn N R) (z : M.Data → Bool),
      (∀ i j v, z ⟨i, j, idx i v⟩ = L.entry A u x y s i j.val v) →
      M.result F (Sum.elim z c) = L.base A x y s u := by
  obtain ⟨c, hc⟩ := M.programs F (fun i => L.kernel i (symbol u)) _
    (fun i => L.kernel_net hG i (symbol u)) hw idx
  refine ⟨c, fun A hn N R x y s z hz => ?_⟩
  rw [hc, L.base_entries A u x y s _ hl]
  simp only [hz]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

/-!
# Public data independent of the replacement graph

A processor needs to know the exterior coloring and the number of
packets. The assignment to interior vertices and their tables is
entirely encoded by its station script.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Classical
variable {F : Type} [Field F] {N l d B n r h : ℕ}

abbrev Tape (N l d n r h t : ℕ) :=
  Label n r ⊕ (Position n r t h × Bool) ⊕ slots (copies (Machine.tape N l l) d) ⊕ slots (copies .unit d)

structure Format (N l d n r h : ℕ) where
  count : ℕ
  colors : Machine.Ports N l l → Label n r
  which : Tape N l d n r h count → Label n r

namespace Format

def ofScheme {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
    (S : Scheme A hn G r B) : Format N l d n r h :=
  ⟨S.layout.d, S.colors, S.layout.which⟩

def prescribed (d h t : ℕ) (fa : Machine.Ports N l l → Label n r) : Format N l d n r h where
  count := t
  colors := fa
  which
    | .inl z => z
    | .inr (.inl (p, s)) => Expansion.endpoint p s
    | .inr (.inr (.inl i)) => fa (Machine.address N l l (port (Machine.tape N l l) d i).2)
    | .inr (.inr (.inr i)) => (port .unit d i).2.elim

theorem ofScheme_eq {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
    (S : Scheme A hn G r B) {fa : Machine.Ports N l l → Label n r} {t : ℕ}
    (hf : S.colors = fa) (ht : S.layout.d = t) : ofScheme S = prescribed d h t fa := by
  subst fa t
  unfold ofScheme prescribed
  congr 1
  funext u
  rcases u with z | ⟨p, s⟩ | i | i
  · rfl
  · rfl
  · exact S.exterior i
  · exact (port .unit d i).2.elim

variable (P : Format N l d n r h) (M : Bank (Fin n))

abbrev LocalTape (i : Fin n) (g : Fin r) := {u : Tape N l d n r h P.count // P.which u i = g}
abbrev Index := (i : Fin n) → (g : Fin r) → P.LocalTape i g ↪ Fin (2 ^ M.width i)

variable (A : Expansion F n h) (hn : 2 ≤ n) (B : ℕ)

abbrev Reports := A.Accepted (r := r) (d := B * P.count) hn (A.budget hn N)

def route (R : P.Reports A hn B) := A.owner hn N R.val ∘ P.colors

abbrev Serial (R : P.Reports A hn B) := A.ExtraSerial hn N R.val (Worker.index r)
  (Pin.src (P.route A hn B R)) (Pin.dst (P.route A hn B R))

variable (R : P.Reports A hn B) (s : A.Assignment hn N R.val)
  (x : Fin B → Val (copies (Machine.tape N l l) d)) (u : Worker r)

def raw (j : Fin B) : Tape N l d n r h P.count → Bool
  | .inl z => decide (A.owner hn N R.val z = u)
  | .inr (.inl (p, v)) => A.rows s v (p.1.1, finProdFinEquiv (j, p.1.2)) p.2
  | .inr (.inr (.inl i)) => bits (copies (Machine.tape N l l) d) (x j) i
  | .inr (.inr (.inr i)) => bits (copies .unit d) (unitCopies d) i

def fill (idx : P.Index M) (z : M.Data) : Bool :=
  if hv : z.2.1.val < B ∧ z.1 = Layout.axis hn R.val.1 u then
    Function.extend (idx z.1 (Layout.symbol u)) (fun t =>
      if A.owner hn N R.val (P.which t.1) = u then P.raw A hn B R s x u ⟨z.2.1.val, hv.1⟩ t.1
      else false) (fun _ => false) z.2.2
  else false

end Format
end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! # Reading a site-independent address format at a program site -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Format

open Classical Diagonal
variable {F : Type} [Field F] {N l d B n r h : ℕ}
  {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
  (S : Scheme A hn G r B) (M : Bank (Fin n)) (idx : (ofScheme S).Index M)
  (R : S.Report) (s : A.Assignment hn N R.val)
  (x : Fin B → Val (copies (Machine.tape N l l) d)) (u : Worker r)

private theorem raw_eq (j : Fin B) (p : S.layout.Tape) :
    (ofScheme S).raw A hn B R s x u j p = S.layout.values
      (S.layout.siteMask A (hn := hn) (N := N) (R := R.val) u) x (fun _ => unitCopies d) (A.rows s) j p := by
  rcases p with z|⟨p, b⟩|i|j <;> rfl

theorem fill_entry (i : Fin n) (j : Fin (2 ^ M.repetitions i))
    (p : S.layout.LocalTape i (Layout.symbol u)) :
    (ofScheme S).fill M A hn B R s x u idx ⟨i, j, idx i (Layout.symbol u) p⟩ =
      S.layout.entry A u x (fun _ => unitCopies d) s i j.val p := by
  unfold fill Layout.entry
  by_cases hv : j.val < B ∧ i = Layout.axis hn R.val.1 u
  · simp only [dif_pos hv]
    let g (t : (ofScheme S).LocalTape i (Layout.symbol u)) :=
      if A.owner hn N R.val ((ofScheme S).which t.1) = u then (ofScheme S).raw A hn B R s x u ⟨j.val, hv.1⟩ t.1 else false
    refine ((idx i (Layout.symbol u)).injective.extend_apply g (fun _ => false) p).trans ?_
    unfold Layout.active Layout.siteMask
    simp only [decide_eq_true_eq]
    exact congrArg (fun t => if A.owner hn N R.val (S.layout.which p.1) = u then t else false)
      (raw_eq S R s x u _ p.1)
  · simp only [dif_neg hv]

end OAI.LinearAlgebra.MatrixExponent.Processor.Format
end

/-!
# An interpreter independent of the interior of the graph

The only graph-specific input is the literal, consisting of a processor
number and one bank of scripts. Wire numbering may depend on the public
report. The bit lengths are fixed before any compressed diagram is given.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Diagonal Classical Machine
variable {F : Type} [Field F] [Fintype F] {N l d B n r h : ℕ}

structure Controller (P : Format N l d n r h) (A : Expansion F n h)
    (hn : 2 ≤ n) (M : Bank (Fin n)) (B : ℕ) where
  index : P.Index M
  number : (R : P.Reports A hn B) → P.Serial A hn B R
  links : 64 * (3 * r) ^ 2 ≤ N
  packets : ∀ s : Packet n r (B * P.count) → A.I, A.budget hn N (A.report hn s)
  pins : ∀ (R : A.Report r (B * P.count)) (u : Worker r),
    let f := A.owner hn N R ∘ P.colors
    128 * Fintype.card {e : Pin N l l r // Pin.src f e ≠ Pin.dst f e ∧
      (Pin.src f e = u ∨ Pin.dst f e = u)} ≤ N
  fits : Nat.clog 2 n + r ^ 3 * Fintype.card A.I * Nat.clog 2 (Fintype.card (Packet n r (B * P.count)) + 1)
    + 1 ≤ l
  literal : 1 + 3 * r + Fintype.card (M.Bits F) ≤ l

namespace Controller

variable {P : Format N l d n r h} {A : Expansion F n h} {hn : 2 ≤ n} {M : Bank (Fin n)}
  (C : Controller P A hn M B)

abbrev code := M.literalCode F l r C.literal

def pad : Val (tape N l l) := feed (C.code none) (fun _ => false) (fun _ => false)

/-- The private assignment supplies both the old exterior values and
the packet slots required by the original stations. -/
def joint (R : P.Reports A hn B) (c : M.Bits F → Bool) (ξ : Fin l → Bool) (u : Worker r)
    (y : Pin N l l r → Bool) (s : A.Assignment hn N R.1) : F :=
  let x := P.fill M A hn B R s (Pin.input C.pad y) u C.index
  Pin.mask F u ξ y * (M.result F (Sum.elim x c) * A.factor s u)

def site (i : Fin (3 * r)) (c : M.Bits F → Bool) (R : P.Reports A hn B) (y : Fin (N / 4) → Bool) :=
  A.extraProcessor hn N R.1 (Worker.index r) R.2.2 C.links
    (Pin.src (P.route A hn B R)) (Pin.dst (P.route A hn B R)) (C.pins R.1)
    (C.joint R c (C.code (some (i, c)))) (C.number R) i y

/-- The contents of an interpreter table at a valid script literal. -/
def run (i : Fin (3 * r)) (c : M.Bits F → Bool) (z : Fin l → Bool) (y : Fin (N / 4) → Bool) :=
  branch (A.encodeReport hn N r (B * P.count) l C.fits) (C.site i c) z y

def Agrees (U : Val (tape N l l) → Val .unit → F) : Prop :=
  U C.pad () = 1 ∧ ∀ i c z y, U (feed (C.code (some (i, c))) z y) () = C.run i c z y

end Controller
end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! # Programming a replacement with its local station scripts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal Machine

variable {F : Type} [Field F] [Fintype F] {N l d B n r h K q D : ℕ}
  {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
  {P : Format N l d n r h} {M : Bank (Fin n)} (C : Controller P A hn M B)
  (S : Scheme A hn G r B) (hP : Format.ofScheme S = P)
  (hG : G.Admits D (Cheap F K q))
  (hw : ∀ i g, 2 * S.layout.bill i g K q D ≤ 2 ^ M.width i)
  (hl : ∀ i, B ≤ 2 ^ M.repetitions i)

include hP hG hw hl in
/-- The graph-specific script is short and fixed before any report,
input assignment or physical-link value is known. -/
theorem programs (hf : S.fits) (U : Val (tape N l l) → Val .unit → F) (hu : C.Agrees U) :
    S.Programs C.pad U (S.encodeReport hf) := by
  subst P
  refine ⟨C.number, fun u => ?_⟩
  let v := (Worker.index r).symm u
  obtain ⟨c, hc⟩ := S.layout.station_scripts M v hG (fun i => hw i _) hl
    (fun i => C.index i (Layout.symbol v))
  let ξ := C.code (some (u, c))
  refine ⟨ξ, fun z y => ?_⟩
  have he (R : S.Report) : C.joint R c ξ v = S.joint C.pad R ξ v := by
    funext p a
    unfold joint Scheme.joint Layout.localWeight
    refine congrArg (fun x => Pin.mask F v ξ p * (x * A.factor a v)) ?_
    apply hc A hn N R.1 (Pin.input C.pad p) (fun _ => unitCopies d) a
    exact Format.fill_entry S M C.index R a _ v
  have ht : C.site u c = fun R => S.simulate C.pad R (C.number R) u ξ := by
    funext R
    exact A.extraProcessor_congr hn N R.1 (Worker.index r) R.2.2 C.links _ _ (C.pins R.1)
      (C.number R) u (he R)
  rw [hu.2 u c z y, run, ht]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! # Script and data capacity at a fixed scale -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Classical Diagonal
variable {F : Type} [Field F] [Fintype F] {N l d B n r h K q D C : ℕ}
  {G : MachineDiagram F N l l d} {A : Expansion F n h} {hn : 2 ≤ n}
  (S : Scheme A hn G r B) (M : Bank (Fin n))

omit [Fintype F] in
theorem bill_bound (hc : S.compact C) (hd : D ^ 2 ≤ N) (hr : 0 < r) (hm : r ^ n ≤ C * N * d)
    (hw : ∀ i, 1000000 * C * N * d * rate K q (N + 2) ≤ 2 ^ (M.width i) * r) (i : Fin n) (g : Fin r) :
    2 * S.layout.bill i g K q D ≤ 2 ^ (M.width i) := by
  let t := C * N * d
  have hp : Fintype.card (Position n r S.layout.d h) ≤ 13 * t := by simpa [t, mul_assoc] using hc.1
  have hv : ∀ z, multiplicity S.layout.color z * r ^ n ≤ 16 * t := by simpa [t, mul_assoc] using hc.2
  have hT := S.layout.tape_bound hv hp hm i g
  have hG : S.layout.instructions i g * r ≤ 100 * t := S.layout.gate_bound hv hp i g
  have hD : D ≤ N := (Nat.le_pow (by decide : 0 < 2)).trans hd
  let R := rate K q (N + 2)
  have hr' : 2 ≤ R := Nat.le_add_right _ _
  have hh : rate K q (D + 2) ≤ R := by unfold R rate; gcongr
  apply (Nat.mul_le_mul_right_iff hr).1
  refine le_trans ?_ (hw i)
  calc
    _ = 2 * (Fintype.card (S.layout.LocalTape i g) * r +
          (S.layout.instructions i g * r) * (1002 + 1000 * rate K q (D + 2))) := by unfold Layout.bill; ring
    _ ≤ 2 * (100 * t + 100 * t * (1002 + 1000 * R)) := by gcongr
    _ = t * (200 + 200 * (1002 + 1000 * R)) := by ring
    _ ≤ t * (1000000 * R) := by gcongr; omega
    _ = _ := by unfold t R; ring

theorem controller_exists (hf : S.fits) (hl : 1 + 3 * r + Fintype.card (M.Bits F) ≤ l)
    (hw : ∀ i g, 2 * S.layout.bill i g K q D ≤ 2 ^ M.width i) :
    Nonempty (Controller (Format.ofScheme S) A hn M B) := by
  have h (i : Fin n) (g : Fin r) :
      Nonempty (S.layout.LocalTape i g ↪ Fin (2 ^ M.width i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    have := hw i g
    unfold Layout.bill at this
    omega
  exact ⟨⟨fun i g => (h i g).some, fun _ _ _ => (Fintype.equivFin _).symm,
    S.links, S.packets, S.pins, hf, hl⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Processor.DispatchSize -/
/-!
# Reading encoded symbols at a worker

Nonloop bits have no private assignments. For each such bit invert
the numbering of its unordered endpoint pair. Read the leg starting
at the worker, unless the worker is the relay, in which case the
other endpoint supplies the unique leg.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

variable {R n : ℕ} {M : Type} [Fintype M] (src dst : M → Fin R)
  (serial : Numbering src dst)

def token (e : M) (he : src e ≠ dst e) : Virtual (count src dst) :=
  if h : src e < dst e then
    ⟨⟨(src e, dst e), h⟩, (serial _ _).symm ⟨e, .inl ⟨rfl, rfl⟩⟩⟩
  else
    ⟨⟨(dst e, src e), lt_of_le_of_ne (le_of_not_gt h) he.symm⟩,
      (serial _ _).symm ⟨e, .inr ⟨rfl, rfl⟩⟩⟩

private theorem port_token (e : M) (he : src e ≠ dst e) :
    ports src dst serial (.inl (token src dst serial e he)) = e := by
  change edge src dst serial (.inl (token src dst serial e he)) = _
  unfold token
  split <;> simp [edge]

theorem sees_token (e : M) (he : src e ≠ dst e) (u : Fin R) (hu : src e = u ∨ dst e = u) :
    sees u (token src dst serial e he).1 := by
  unfold token
  split <;> simp only [sees] <;> grind

variable {q : Fin R → Fin R → ℕ}

def endpointLeg (b : Virtual q) (u : Fin R) (h : sees u b.1) : Leg q :=
  if hv : u ≠ via b then ⟨b, u, h, hv⟩
  else if hu : u = b.1.val.1 then ⟨b, b.1.val.2, .inr rfl, by grind [sees]⟩
  else ⟨b, b.1.val.1, .inl rfl, by grind⟩

private theorem at_endpoint_eq (b : Virtual q) (u : Fin R) (h : sees u b.1) :
    (at_endpoint b u h).choose = endpointLeg b u h := by
  have aux (l : Leg q) (hl : l.1 = b) (hi : sees u (link l)) :
      l = endpointLeg b u h := by
    have hi' := (incident l u).mp hi
    rcases l with ⟨c, v, hv, hne⟩
    change c = b at hl
    subst c
    change u = v ∨ u = via b at hi'
    unfold endpointLeg
    split_ifs <;> congr 2 <;> grind [sees]
  exact aux _ (at_endpoint b u h).choose_spec.1 (at_endpoint b u h).choose_spec.2

variable (hq : ∀ u, ∑ v, count src dst u v ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)

def location (u : Fin R) (e : M) (he : src e ≠ dst e) (hu : src e = u ∨ dst e = u) : Fin (n / 4) :=
  address (slot (count_symm src dst) hq hn
    (endpointLeg (token src dst serial e he) u (sees_token src dst serial e he u hu)))

theorem read_location (u : Fin R) (t : Fin (n / 4) → Bool) (x : ∀ v, Private src dst v → Bool)
    (e : M) (he : src e ≠ dst e) (hu : src e = u ∨ dst e = u) :
    assignments src dst serial (receive (count_symm src dst) hq hn u t, x) e =
      t (location src dst serial hq hn u e he hu) := by
  have hp := (ports src dst serial).symm_apply_eq.mpr (port_token src dst serial e he).symm
  unfold assignments
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, hp]
  change receive (count_symm src dst) hq hn u t (token src dst serial e he) = _
  rw [receive, dif_pos (sees_token src dst serial e he u hu), at_endpoint_eq]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Encoded
open Classical
variable {R n : ℕ} {M : Type} [Fintype M] (src dst : M → Fin R)
  (alph : M → Type) (w : M → ℕ) (code : ∀ e, alph e ↪ (Fin (w e) → Bool))

local notation "S" => left src dst w
local notation "D" => right src dst w

theorem private_empty (u : Fin R) : IsEmpty (Links.Private S D u) := by
  have : IsEmpty (Links.Between S D u u) := by
    refine ⟨fun ⟨b, h⟩ => b.1.2 ?_⟩
    rcases h with h | h <;> exact h.1.trans h.2.symm
  rw [Links.Private, Links.count, Fintype.card_eq_zero]
  infer_instance

variable (hd : ∀ u, ∑ e ∈ Finset.univ.filter
  (fun e => src e ≠ dst e ∧ (src e = u ∨ dst e = u)), w e ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)
  (serial : Links.Numbering (left src dst w) (right src dst w))

include hd in
theorem count_bound (u : Fin R) : ∑ v, Links.count S D u v ≤ n / 64 :=
  (Links.count_le S D u).trans ((load src dst w u).le.trans (hd u))

def location (u : Fin R) (b : Bits src dst w) (hu : S b = u ∨ D b = u) : Fin (n / 4) := by
  have he : S b ≠ D b := b.1.property
  exact Links.location S D serial (count_bound src dst w hd) hn u b he hu

/-- Compare every bit of a shared symbol with its physical input address. -/
def receives (u : Fin R) (t : Fin (n / 4) → Bool) (z : Local src dst alph u) : Prop :=
  ∀ (e : Shared src dst) (he : src e.val = u ∨ dst e.val = u) (j : Fin (w e.val)),
    code e.val (z ⟨e.val, he⟩) j =
      t (location src dst w hd hn serial u ⟨e, j⟩ he)

variable [DecidableEq M] [∀ e, Fintype (alph e)] {F : Type} [Field F]

/-- Once relay equality and unused-wire pins have been checked,
only the local symbols remain to be summed. -/
theorem worker_eq (g : Fin R → (∀ e, alph e) → F) (u : Fin R) (t : Fin (n / 4) → Bool) :
    worker src dst alph w code hd hn g serial u t =
      if Links.valid (Links.count_symm S D) (count_bound src dst w hd) hn u t then
        ∑ z : Local src dst alph u,
          if receives src dst alph w code hd hn serial u t z then localize src dst alph g u z else 0
      else 0 := by
  have := private_empty src dst w u
  have he (x : ∀ v, Links.Private S D v → Bool) (z : Local src dst alph u) :
      agrees src dst alph w code u
        (Links.assignments S D serial
          (Links.receive (Links.count_symm S D) (count_bound src dst w hd) hn u t, x)) z ↔
        receives src dst alph w code hd hn serial u t z := by
    unfold agrees receives location
    apply forall_congr'
    intro e
    apply forall_congr'
    intro h
    apply forall_congr'
    intro j
    rw [Links.read_location S D serial _ hn u t x (⟨e, j⟩ : Bits src dst w) e.property h]
  unfold worker Links.worker Links.site Links.tally
  rw [Fintype.sum_unique]
  simp only [bitSite, he]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Encoded
end

/-!
# Realizing the public report checks

A class total needs two inequalities and comparing against each
candidate cut needs one. The offsets resolve ties by the first index.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Classical Processor Finset
variable {F : Type} [Field F] {n h r d v : ℕ} (A : Expansion F n h) (hn : 2 ≤ n)

private theorem first_iff (s : Fin n → ℕ) (i : Fin n) :
    i = first hn s ↔ ∀ j, s i < s j + if i ≤ j then 1 else 0 := by
  constructor
  · rintro rfl j
    have := first_spec hn s j
    split_ifs <;> omega
  · intro h
    have h₁ := h (first hn s)
    have h₂ := first_spec hn s i
    split_ifs at h₁ <;> omega

abbrev Tests (n r : ℕ) := Fin n ⊕ Class r × Bool

private def limit (d : ℕ) (i : Fin n) (c : Class r) :=
  Fintype.card {p : Packet n r d // packetClass hn i p = c}

private def sides (d : ℕ) (i : Fin n) (side : Bool) :
    Tests n r → Form (Class r × A.I)
  | .inl j =>
    if side then ⟨fun z => A.cross z.2 j, if i ≤ j then 1 else 0⟩
    else ⟨fun z => A.cross z.2 i, 0⟩
  | .inr (c, t) =>
    if t = side then ⟨fun z => if z.1 = c then 1 else 0, side.toNat⟩
    else ⟨fun _ => 0, limit hn d i c + side.toNat⟩

private theorem class_total (x : A.CountBit r d → Bool) (c : Class r) :
    linear (fun z => if z.1 = c then 1 else 0) x = ∑ j, A.cnt x (c, j) := by
  unfold linear
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, cnt]

private theorem guard_tests (i : Fin n) (x : A.CountBit r d → Bool) :
    A.guard hn i x ↔ ∀ u : Tests n r,
      (A.sides hn d i false u).value x < (A.sides hn d i true u).value x := by
  let s (i : Fin n) := ∑ z, A.cnt x z * A.cross z.2 i
  let t (c : Class r) := ∑ z, A.cnt x (c, z)
  let test (u : Tests n r) := (A.sides hn d i false u).value x < (A.sides hn d i true u).value x
  have h₀ : linear (fun _ => 0) x = 0 := by simp [linear]
  have h₁ (j : Fin n) : test (.inl j) ↔ s i < s j + if i ≤ j then 1 else 0 := Iff.rfl
  have h₂ (c : Class r) : test (.inr (c, false)) ↔ t c ≤ limit hn d i c := by
    simp [test, sides, Form.value, class_total, h₀, t]
  have h₃ (c : Class r) : test (.inr (c, true)) ↔ limit hn d i c ≤ t c := by
    simp [test, sides, Form.value, class_total, h₀, t]
  change (∀ c, t c = limit hn d i c) ∧ i = first hn s ↔ ∀ u, test u
  rw [first_iff]
  constructor
  · rintro ⟨ht, hs⟩ (j|⟨c, _|_⟩)
    · exact (h₁ j).2 (hs j)
    · exact (h₂ c).2 (ht c).le
    · exact (h₃ c).2 (ht c).ge
  · intro h
    exact ⟨fun c => le_antisymm ((h₂ c).mp (h _)) ((h₃ c).mp (h _)), fun j => (h₁ j).mp (h _)⟩

abbrev registerWidth (n r d : ℕ) := Nat.clog 2 (Fintype.card (Packet n r d) + 1)

private theorem sides_lt {M : ℕ} (hM : 1 ≤ M) (hc : ∀ s j, A.cross s j ≤ M)
    (hv : Fintype.card (Class r × A.I) * (2 ^ registerWidth n r d * M) +
      Fintype.card (Packet n r d) + 1 < 2 ^ v)
    (i : Fin n) (b : Bool) (u : Tests n r) (x : A.CountBit r d → Bool) :
    (A.sides hn d i b u).value x < 2 ^ v := by
  have hh : ∀ j, (A.sides hn d i b u).factors j ≤ M := by
    intro j
    rcases u with k|⟨t, y⟩
    · cases b <;> exact hc _ _
    · by_cases hy : y = b <;> by_cases ht : j.1 = t <;> simp [sides, hy, ht, hM]
  have ho : (A.sides hn d i b u).offset ≤ Fintype.card (Packet n r d) + 1 := by
    rcases u with k|⟨t, y⟩
    · cases b <;> by_cases hi : i ≤ k <;> simp [sides, hi]
    · have : limit hn d i t ≤ Fintype.card (Packet n r d) := Fintype.card_subtype_le _
      have : b.toNat ≤ 1 := by cases b <;> decide
      by_cases hy : y = b <;> simp only [sides, hy, ite_true, ite_false] <;> omega
  exact lt_of_le_of_lt (Nat.add_le_add (linear_le hh x) ho) (by rw [add_assoc] at hv; exact hv)

def guardCost (r d v : ℕ) :=
  100000 * (1 + Fintype.card (Tests n r)) *
    (1 + Fintype.card (Class r × A.I) * registerWidth n r d) * (1 + v)

theorem guard_net {M : ℕ} (hM : 1 ≤ M) (hc : ∀ s j, A.cross s j ≤ M)
    (hv : Fintype.card (Class r × A.I) * (2 ^ registerWidth n r d * M) +
      Fintype.card (Packet n r d) + 1 < 2 ^ v) (i : Fin n) :
    Install.Weight F (fun x : A.CountBit r d → Bool => if A.guard hn i x then 1 else 0)
      (A.guardCost r d v) := by
  simp only [guard_tests]
  exact checks_net F (A.sides hn d i false) (A.sides hn d i true) v _
    (A.sides_lt hn hM hc hv i false) (A.sides_lt hn hM hc hv i true)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

section
/-! # Register and circuit size bounds for the report checks -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
open Classical
variable {F : Type} [Field F] {n r d h : ℕ} (A : Expansion F n h)

private theorem class_card (r : ℕ) : Fintype.card (Class r) = r ^ 3 := by simp [Class]; ring

theorem guard_size (hn : 2 ≤ n) (w : ℕ)
    (hw : 100000000 ≤ w) (hnw : n ≤ w) (hI : Fintype.card A.I ≤ w)
    (hc : ∀ s i, A.cross s i ≤ w) (hr : 0 < r) (hrw : r ^ 6 ≤ 2 ^ w)
    (hpc : Fintype.card (Packet n r d) < (2 ^ w) ^ 8) (i : Fin n) :
    Install.Weight F (fun x : A.CountBit r d → Bool => if A.guard hn i x then 1 else 0)
      (2 ^ w * w ^ 5) := by
  let N := 2 ^ w
  have hwN : w < N := Nat.lt_two_pow_self
  have hN : 2 ≤ N := by omega
  have hw' : 1 ≤ w := by omega
  have hword : registerWidth n r d ≤ w * 8 := by
    apply Nat.clog_le_of_le_pow
    rwa [pow_mul]
  have hr' : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ hr
  have hrN : r ^ 3 ≤ N := (Nat.pow_le_pow_right hr (by decide : 3 ≤ 6)).trans hrw
  have hrows : Fintype.card (Class r × A.I) ≤ r ^ 3 * w := by
    rw [Fintype.card_prod, class_card]
    gcongr
  have htests : Fintype.card (Tests n r) ≤ n + 2 * r ^ 3 := by
    simp only [Tests, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    exact le_of_eq (by ring)
  have hupper : Fintype.card (Class r × A.I) * (2 ^ registerWidth n r d * w) +
      Fintype.card (Packet n r d) + 1 < 2 ^ (w * 13) := by
    calc
      _ ≤ (r ^ 3 * w) * (2 ^ (w * 8) * w) + N ^ 8 := by
        rw [add_assoc]
        exact Nat.add_le_add (Nat.mul_le_mul hrows (by gcongr; omega)) hpc
      _ ≤ (N * N) * (N ^ 8 * N) + N ^ 8 := by rw [pow_mul]; gcongr
      _ = N ^ 11 + N ^ 8 := by ring
      _ ≤ 2 * N ^ 11 := by rw [two_mul]; gcongr <;> omega
      _ < N ^ 2 * N ^ 11 := by gcongr; nlinarith
      _ = 2 ^ (w * 13) := by unfold N; rw [← pow_add, pow_mul]
  apply (A.guard_net hn hw' hc hupper i).mono
  unfold guardCost
  have h₁ : 1 + Fintype.card (Tests n r) ≤ 4 * r ^ 3 * w := by
    nlinarith only [htests, hnw, hr', hw', Nat.le_mul_of_pos_left w hr',
      Nat.le_mul_of_pos_right (r ^ 3) hw']
  have h₂ : 1 + Fintype.card (Class r × A.I) * registerWidth n r d ≤ 9 * r ^ 3 * w ^ 2 := by
    have ht := Nat.mul_le_mul hrows hword
    have : 0 < r ^ 3 * w ^ 2 := by positivity
    nlinarith only [ht, this]
  calc
    _ ≤ 100000 * (4 * r ^ 3 * w) * (9 * r ^ 3 * w ^ 2) * (14 * w) := by gcongr; omega
    _ = r ^ 6 * 50400000 * w ^ 4 := by ring
    _ ≤ 2 ^ w * w * w ^ 4 := by gcongr; omega
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

section
/-!
# A bank fixed before the diagram is known

Use one template per cube coordinate. A small power of the processor
length covers every polylogarithmic factor in the individual scripts.
The same scripts can be reused in many copies.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Filter

theorem poly_bound (q k : ℕ) (hk : 0 < k) :
    ∀ᶠ w : ℕ in atTop, w ^ q ≤ 2 ^ (w / k) := by
  have ht : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := isLittleO_pow_exp_pos_mul_atTop q (by positivity : 0 < Real.log 2 / (2 * k))
  filter_upwards [eventually_ge_atTop k, ht.eventually hp.eventuallyLE] with w hw he
  have hw' : w ≤ (2 * k) * (w / k) := by
    have := Nat.mod_add_div w k
    have := Nat.mod_lt w hk
    have := Nat.le_mul_of_pos_right k (Nat.div_pos hw hk)
    rw [mul_assoc]
    omega
  have hj : (w : ℝ) / (2 * k) ≤ (w / k : ℕ) := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast hw'
  have h : (w : ℝ) ^ q ≤ (2 : ℝ) ^ (w / k) := by
    calc
      _ ≤ Real.exp (Real.log 2 / (2 * k) * w) := by
        simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (w : ℝ) ^ q),
          Real.norm_of_nonneg (Real.exp_nonneg _)] using he
      _ = (2 : ℝ) ^ ((w : ℝ) / (2 * k)) := by rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
      _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj
  exact_mod_cast h

private theorem log_rate (C K q w : ℕ) (hw : 2 ≤ w) (hc : C * (2 + K * 2 ^ q) ≤ w) :
    C * (2 + K * (1 + Nat.clog 2 (2 ^ w + 3)) ^ q) ≤ w ^ (q + 1) := by
  have hg : Nat.clog 2 (2 ^ w + 3) ≤ w + 1 := by
    apply Nat.clog_le_of_le_pow
    have h : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    rw [pow_succ]
    omega
  calc
    _ ≤ C * (2 * w ^ q + K * (2 * w) ^ q) := by
      gcongr
      · exact Nat.le_mul_of_pos_right _ (by positivity)
      · omega
    _ = C * (2 + K * 2 ^ q) * w ^ q := by rw [mul_pow]; ring
    _ ≤ w * w ^ q := Nat.mul_le_mul_right _ hc
    _ = _ := (pow_succ' _ _).symm

private theorem card_bits (F : Type) [Fintype F] {n : ℕ} (b : Bank (Fin n)) :
    Fintype.card (b.Bits F) =
      ∑ i, 2 ^ (b.width i + 1) * (4 * (b.width i + 1) + 16 * Fintype.card F) := by
  simp only [Bank.Bits, Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun i _ => card_script F (b.width i + 1))

theorem scales (F : Type) [Field F] [Fintype F] (n C K q : ℕ) (hn : 2 ≤ n) :
    ∀ᶠ w : ℕ in atTop,
      let N := 2 ^ w
      let r := 2 ^ (w / (16 * n))
      let d := 2 ^ (w / (32 * n))
      ∃ b : Bank (Fin n), b.budget F ≤ N * w ^ (q + 8) ∧
        Fintype.card (b.Bits F) ≤ N / 2048 / 2 ∧
        ∀ i : Fin n, C * N * d * (2 + K * (1 + Nat.clog 2 (N + 3)) ^ q) ≤ 2 ^ (b.width i) * r ∧
          4 * r ≤ d * 2 ^ (b.repetitions i) := by
  let T := 2 + C * (2 + K * 2 ^ q) + 64 * n * templateCost F + 8192 * n * (8 + 16 * Fintype.card F)
  filter_upwards [eventually_ge_atTop T, poly_bound (q + 4) (32 * n) (by omega)] with w hT he
  intro N r d
  have hw : 2 ≤ w := by omega
  let j := w / (32 * n)
  have hj : j ≤ w := Nat.div_le_self _ _
  have hr : w / (16 * n) / 2 = j := by
    rw [Nat.div_div_eq_div_mul, show 16 * n * 2 = 32 * n by ring]
  have hr₀ : d * d ≤ r := by
    change 2 ^ j * 2 ^ j ≤ 2 ^ (w / (16 * n))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr₁ : r ≤ d * d * 2 := by
    change 2 ^ (w / (16 * n)) ≤ 2 ^ j * 2 ^ j * 2
    rw [← pow_add, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let L := Nat.log 2 (w ^ (q + 1)) + 1
  have hlo : w ^ (q + 1) ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hhi : 2 ^ L ≤ w ^ (q + 2) := by
    dsimp only [L]
    rw [pow_succ, show q + 2 = (q + 1) + 1 by omega, pow_succ w (q + 1)]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by positivity)) hw
  have hL : L ≤ j := by
    have h := hhi.trans ((Nat.pow_le_pow_right (by omega : 0 < w) (by omega : q + 2 ≤ q + 4)).trans he)
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp h
  let u := w - j + L
  have hu : u ≤ w := by omega
  have hd : 2 ^ (w - j) * d = N := by change 2 ^ (w - j) * 2 ^ j = 2 ^ w; rw [← pow_add, Nat.sub_add_cancel hj]
  have hu' : 2 ^ u = 2 ^ (w - j) * 2 ^ L := pow_add _ _ _
  have hd' : 2 ^ (j + 3) = 8 * d := by rw [pow_add, mul_comm]; rfl
  let b : Bank (Fin n) := ⟨fun _ => u, fun _ => j + 3⟩
  refine ⟨b, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · simp only [Bank.budget, b, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id, hd', hu']
    calc
      _ = n * templateCost F * 8 * N * 2 ^ L * (u + 2) ^ 3 := by rw [← hd]; ring
      _ ≤ n * templateCost F * 8 * N * w ^ (q + 2) * (2 * w) ^ 3 := by gcongr; omega
      _ = N * (64 * n * templateCost F) * w ^ (q + 5) := by rw [show q + 5 = (q + 2) + 3 by omega, pow_add w (q + 2)]; ring
      _ ≤ N * w * w ^ (q + 5) := by gcongr; omega
      _ ≤ _ := by
        rw [mul_assoc, ← pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    rw [card_bits]
    simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    have ht : 4 * (u + 1) + 16 * Fintype.card F ≤ (8 + 16 * Fintype.card F) * w := by
      have := Nat.le_mul_of_pos_right (Fintype.card F) (by omega : 0 < w)
      nlinarith
    calc
      _ ≤ n * (2 ^ (u + 1) * ((8 + 16 * Fintype.card F) * w)) * 2 * 2048 := by gcongr
      _ = 2 ^ (w - j) * (8192 * n * (8 + 16 * Fintype.card F) * 2 ^ L * w) := by rw [pow_succ, hu']; ring
      _ ≤ 2 ^ (w - j) * (w * w ^ (q + 2) * w) := by gcongr; omega
      _ = 2 ^ (w - j) * w ^ (q + 4) := by rw [← pow_succ', ← pow_succ]
      _ ≤ N := by rw [← hd]; exact Nat.mul_le_mul_left _ he
  · have h := (log_rate C K q w hw (by omega)).trans hlo
    calc
      _ = N * d * (C * (2 + K * (1 + Nat.clog 2 (N + 3)) ^ q)) := by ring
      _ ≤ N * d * 2 ^ L := Nat.mul_le_mul_left _ h
      _ = 2 ^ u * (d * d) := by rw [hu', ← hd]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hr₀
  · change 4 * r ≤ d * 2 ^ (j + 3)
    rw [hd']
    nlinarith only [hr₁]

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-!
# Which broadcast strings can contribute

An ordinary branch requires a feasible report. An infeasible count
table has an empty symbol space, hence zero weight at every site.
The extra branch uses the all-zero broadcast.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

variable {F : Type} [Field F] {n h : ℕ} (A : Expansion F n h) (hn : 2 ≤ n)
  (N r d b : ℕ) (hb : Nat.clog 2 n + r ^ 3 * Fintype.card A.I *
    Nat.clog 2 (Fintype.card (Packet n r d) + 1) + 1 ≤ b)

def stamp (i : Fin n) (z : Fin b → Bool) : Prop :=
  z (A.reportPort r d b hb (.inl ())) = true ∧
    (∀ j, z (A.reportPort r d b hb (.inr (.inl j))) = i.val.testBit j.val) ∧
    ∀ k ∉ Set.range (A.reportPort r d b hb), z k = false

def readCounts (z : Fin b → Bool) (p : A.CountBit r d) : Bool :=
  z (A.reportPort r d b hb (.inr (.inr p)))

@[simp] theorem readCounts_encodeReport (R : A.Accepted (r := r) (d := d) hn (A.budget hn N)) :
    A.readCounts r d b hb (A.encodeReport hn N r d b hb (some R)) = A.countBits R.val :=
  funext (A.encodeReport_count hn N r d b hb R)

theorem guard_broadcast (hbudget : ∀ s : Packet n r d → A.I, A.budget hn N (A.report hn s))
    (i : Fin n) (z : Fin b → Bool) :
    A.stamp r d b hb i z ∧ A.guard hn i (A.readCounts r d b hb z) ↔
      ∃ R : A.Accepted (r := r) (d := d) hn (A.budget hn N),
        A.feasible hn R.val ∧ R.val.1 = i ∧ A.encodeReport hn N r d b hb (some R) = z := by
  rw [A.guard_iff hn N hbudget]
  constructor
  · rintro ⟨⟨hflag, hcut, hpad⟩, R, hf, hi, hcount⟩
    refine ⟨R, hf, hi, funext fun j => ?_⟩
    by_cases hj : j ∈ Set.range (A.reportPort r d b hb)
    · obtain ⟨_|k|p, rfl⟩ := hj
      · exact (A.encodeReport_flag hn N r d b hb R).trans hflag.symm
      · rw [encodeReport_cut, hi, hcut]
      · rw [encodeReport_count, hcount]
        rfl
    · exact (A.encodeReport_pad hn N r d b hb (some R) j hj).trans (hpad j hj).symm
  · rintro ⟨R, hf, rfl, rfl⟩
    exact ⟨⟨A.encodeReport_flag hn N r d b hb R, A.encodeReport_cut hn N r d b hb R,
      A.encodeReport_pad hn N r d b hb (some R)⟩, R, hf, rfl,
      (A.readCounts_encodeReport hn N r d b hb R).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal
variable {F : Type} [Field F] [Fintype F] {N l d B n r h : ℕ}
  {P : Format N l d n r h} {A : Expansion F n h} {hn : 2 ≤ n} {M : Bank (Fin n)}
  (C : Controller P A hn M B) (i : Fin (3 * r)) (c : M.Bits F → Bool)

theorem site_infeasible (R : P.Reports A hn B) (y : Fin (N / 4) → Bool)
    (hf : ¬ A.feasible hn R.val) : C.site i c R y = 0 := by
  classical
  have he := mt (A.feasible_symbols hn R.val N (T := Pin N l l r)).mpr hf
  unfold site Expansion.extraProcessor
  rw [Encoded.worker_eq]
  simp only [Encoded.localize, he, dite_false, ite_self, Finset.sum_const_zero]

theorem run_invalid (z : Fin l → Bool) (y : Fin (N / 4) → Bool) (hz : z ≠ fun _ => false)
    (hr : ∀ R : P.Reports A hn B, A.feasible hn R.val →
      A.encodeReport hn N r (B * P.count) l C.fits (some R) ≠ z) :
    C.run i c z y = 0 := by
  classical
  let e := A.encodeReport hn N r (B * P.count) l C.fits
  by_cases h : z ∈ Set.range e
  · obtain ⟨_|R, rfl⟩ := h
    · exact (hz (funext (A.encodeReport_none hn N r (B * P.count) l C.fits))).elim
    · unfold run Machine.branch
      rw [e.injective.extend_apply]
      exact C.site_infeasible i c R y (fun hf => hr R hf rfl)
  · unfold run Machine.branch
    exact Function.extend_apply' _ _ _ h

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-!
# Dispatching the processor by its broadcast header

One control bit and the cut select a fixed-cut implementation. The
remaining checks impose the class counts and pin the unused bits.
A separate all-zero case realizes the unit branch.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal Classical Install
variable {F : Type} [Field F]

private theorem pin_net {I J : Type} [Fintype I] [Fintype J] (a : J → I) :
    Weight F (fun x => if ∀ j, x (a j) = false then 1 else 0)
      (Fintype.card I + 4 * Fintype.card J + 17) := by
  have h := ((BNet.any F J).pull a).weight
    (Weight.dense F Unit (fun x => if x () then 0 else 1))
  convert h using 1
  · funext x
    simp only [Function.comp_apply, decide_eq_true_eq, ← Bool.not_eq_true, ← not_exists, ite_not]
  · simp; omega

variable [Fintype F] {N l d B n r h g m : ℕ}
  {P : Format N l d n r h} {A : Expansion F n h} {hn : 2 ≤ n} {M : Bank (Fin n)}
  (C : Controller P A hn M B)

private abbrev Input (N l : ℕ) := Machine.Ports N l l → Bool
private abbrev Header (n : ℕ) := Unit ⊕ Fin (Nat.clog 2 n)
private abbrev port := A.reportPort r (B * P.count) l C.fits
private abbrev reportCode := A.encodeReport hn N r (B * P.count) l C.fits

/-- Correctness on the literals and reports used by the diagonal contraction. -/
def Handles (k : Fin n) (f : (Machine.Ports N l l → Bool) → F) : Prop :=
  ∀ i c (R : P.Reports A hn B) y, R.val.1 = k → A.feasible hn R.val →
    f (Sum.elim (C.code (some (i, c))) (Sum.elim (C.reportCode (some R)) y)) = C.site i c R y

private def head : Header n → Fin l
  | .inl _ => C.port (.inl ())
  | .inr j => C.port (.inr (.inl j))

private def parse (x : Header n → Bool) : Option (Fin n) :=
  if h : x (.inl ()) = true ∧ Processor.number (x ∘ Sum.inr) < n then
    some ⟨Processor.number (x ∘ Sum.inr), h.2⟩ else none

private theorem parse_report (R : P.Reports A hn B) :
    parse (C.reportCode (some R) ∘ C.head) = some R.val.1 := by
  have ht : Processor.number ((C.reportCode (some R) ∘ C.head) ∘ Sum.inr) = R.val.1.val := by
    simp only [Function.comp_def, head, reportCode, port, Expansion.encodeReport_cut]
    exact number_test _ (R.val.1.isLt.trans_le (Nat.le_pow_clog (by decide) _))
  unfold parse
  simp only [ht, Function.comp_apply, head, port, reportCode, Expansion.encodeReport_flag,
    R.val.1.isLt, and_self, dif_pos]

private abbrev Pad := {i : Fin l // i ∉ Set.range C.port}

private def good (k : Fin n) (z : Fin l → Bool) : Prop :=
  (∀ j : C.Pad, z j.val = false) ∧ A.guard hn k (A.readCounts r (B * P.count) l C.fits z)

private theorem good_iff (z : Fin l → Bool) (k : Fin n) (hk : parse (z ∘ C.head) = some k) :
    C.good k z ↔ ∃ R : P.Reports A hn B,
      A.feasible hn R.val ∧ R.val.1 = k ∧ C.reportCode (some R) = z := by
  rw [← A.guard_broadcast hn N r (B * P.count) l C.fits C.packets k z]
  unfold good
  apply and_congr_left'
  unfold parse at hk
  split at hk
  · rename_i h
    have he : Processor.number ((z ∘ C.head) ∘ Sum.inr) = k.val := congrArg Fin.val (Option.some.inj hk)
    have ht (j : Fin (Nat.clog 2 n)) : z (C.port (.inr (.inl j))) = k.val.testBit j.val := by
      rw [← he, test_number]
      rfl
    exact ⟨fun hb => ⟨h.1, ht, fun j hj => hb ⟨j, hj⟩⟩, fun hb j => hb.2.2 j.val j.property⟩
  · contradiction

private def broadcast (x : Input N l) : Fin l → Bool := fun j => x (.inr (.inl j))

private def step (f : Fin n → Input N l → F) : Option (Fin n) → Input N l → F
  | none, x => if ∀ j, x (.inr j) = false then 1 else 0
  | some k, x => if C.good k (broadcast x) then f k x else 0

private def runAt (f : Fin n → Input N l → F) (x : Input N l) : F :=
  C.step f (parse (broadcast x ∘ C.head)) x

private theorem runAt_zero (f : Fin n → Input N l → F) (ξ : Fin l → Bool) (y : Fin (N / 4) → Bool) :
    C.runAt f (Sum.elim ξ (Sum.elim (fun _ => false) y)) =
      if y = (fun _ => false) then 1 else 0 := by
  simp [runAt, broadcast, parse, step, funext_iff]

private theorem runAt_eq (f : Fin n → Input N l → F) (hf : ∀ k, C.Handles k (f k))
    (i : Fin (3 * r)) (c : M.Bits F → Bool) (z : Fin l → Bool) (y : Fin (N / 4) → Bool) :
    C.runAt f (Sum.elim (C.code (some (i, c))) (Sum.elim z y)) = C.run i c z y := by
  by_cases hz : z = fun _ => false
  · have he : C.reportCode none = z := (funext (A.encodeReport_none hn N r _ l C.fits)).trans hz.symm
    rw [hz, runAt_zero, ← hz, ← he, run, Machine.branch, C.reportCode.injective.extend_apply]
    rfl
  change C.step f (parse (z ∘ C.head)) _ = _
  by_cases hvalid : ∃ R : P.Reports A hn B, A.feasible hn R.val ∧ C.reportCode (some R) = z
  · obtain ⟨R, hR, rfl⟩ := hvalid
    have hp := C.parse_report R
    have hg := (C.good_iff _ _ hp).mpr ⟨R, hR, rfl, rfl⟩
    rw [hp, run, Machine.branch, C.reportCode.injective.extend_apply]
    change (if C.good R.val.1 (C.reportCode (some R)) then _ else _) = C.site i c R y
    rw [if_pos hg]
    exact hf _ i c R y rfl hR
  · rw [C.run_invalid i c z y hz (fun R h he => hvalid ⟨R, h, he⟩)]
    cases hp : parse (z ∘ C.head) with
    | none =>
      unfold step
      exact if_neg (fun h => hz (funext (fun j => h (.inl j))))
    | some k =>
      have hh : ¬ C.good k z := by
        rintro h
        obtain ⟨R, hR, _, he⟩ := (C.good_iff z k hp).mp h
        exact hvalid ⟨R, hR, he⟩
      exact if_neg hh

private theorem step_net (f : Fin n → Input N l → F)
    (hg : ∀ k, Weight F (fun x : A.CountBit r (B * P.count) → Bool => if A.guard hn k x then 1 else 0) g)
    (hf : ∀ k, Weight F (f k) m) (s : Option (Fin n)) :
    Weight F (C.step f s) (g + m + 50 * (l + l + N / 4 + 1)) := by
  let I := Machine.Ports N l l
  have hI : Fintype.card I = l + l + N / 4 := by simp [I, Machine.Ports, Nat.add_assoc]
  cases s with
  | none =>
    have h := pin_net (F := F) (Sum.inr : Fin l ⊕ Fin (N / 4) → I)
    apply h.mono
    rw [hI, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  | some k =>
    let pads : C.Pad → I := fun j => .inr (.inl j.val)
    let counts : A.CountBit r (B * P.count) → I := fun j => .inr (.inl (C.port (.inr (.inr j))))
    have hp : Fintype.card C.Pad ≤ l := by
      exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin l)
    have hc : Fintype.card (A.CountBit r (B * P.count)) ≤ Fintype.card I := by
      apply Fintype.card_le_of_injective counts
      intro i j he
      exact Sum.inr.inj (Sum.inr.inj (C.port.injective (Sum.inl.inj (Sum.inr.inj he))))
    have hw := (pin_net (F := F) pads).mul (((hg k).pull counts).mul (hf k))
    convert hw.mono (n := g + m + 50 * (l + l + N / 4 + 1)) (by rw [hI] at hc ⊢; omega) using 1
    funext x
    simp only [step, good, ite_mul, one_mul, zero_mul, broadcast, pads]
    by_cases hpad : ∀ j : C.Pad, x (.inr (.inl j.val)) = false
    · simp only [hpad, implies_true, true_and, ite_true]; rfl
    · simp only [hpad, false_and, ite_false]

def dispatchCost (n : ℕ) := 100 * (1 + Weight.switchCost (1 + Nat.clog 2 n))

/-- Only the fixed-cut site computations and the count guard need their
own cost estimates. The other control and pin tests are linear. -/
theorem dispatch
    (hg : ∀ k, Weight F (fun x : A.CountBit r (B * P.count) → Bool => if A.guard hn k x then 1 else 0) g)
    (hf : ∀ k, ∃ f, Weight F f m ∧ C.Handles k f) :
    ∃ U v, C.Agrees U ∧ Net F (Machine.tape N l l) .unit U v ∧
      v ≤ dispatchCost n * (g + m + (l + l + N / 4) + 1) := by
  choose f hm hsite using hf
  let I := Machine.Ports N l l
  let addr : Header n ⊕ I → I := Sum.elim (fun i => .inr (.inl (C.head i))) id
  have hs := Weight.switch (fun s => C.step f (parse s)) (fun s => C.step_net f hg hm (parse s))
  have hrun : Weight F (C.runAt f) (dispatchCost n * (g + m + (l + l + N / 4) + 1)) := by
    apply (hs.pull addr).mono
    have hi : Fintype.card I = l + l + N / 4 := by simp [I, Machine.Ports, Nat.add_assoc]
    have hh : 1 + Nat.clog 2 n ≤ l := by have := C.fits; omega
    simp only [Header, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    unfold dispatchCost
    ring_nf
    omega
  obtain ⟨v, hv, net⟩ := hrun (Machine.tape N l l) (Machine.address N l l).symm
  refine ⟨_, v, ?_, net, hv⟩
  have he (ξ z : Fin l → Bool) (y : Fin (N / 4) → Bool) :
      bits (Machine.tape N l l) (Machine.feed ξ z y) ∘ (Machine.address N l l).symm =
        Sum.elim ξ (Sum.elim z y) := by
    funext j
    rw [Function.comp_apply, Machine.bits_feed, Equiv.apply_symm_apply]
  constructor
  · simp only [pad, he, runAt_zero, ite_true]
  · intro i c z y
    simpa only [he] using C.runAt_eq f hsite i c z y

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

section
/-!
# Separating the controller estimate from the network being simulated

After fixing the input length the controller has no diagram, network
or vertex tables as parameters. This file reduces implementation of
the diagonal processor to a size estimate for that controller.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Diagonal Machine Filter

variable {F : Type} [Field F] [Fintype F]

/-- The controller carries out the report and wiring operations around
a fixed-size bank of template interpreters. -/
def ControlBound (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ n h C Q : ℕ, ∀ hn : 2 ≤ n, 0 < h → 4 ≤ C → ∀ A : Expansion F n h,
    ∃ k : ℕ, ∀ᶠ w : ℕ in atTop,
      let N := 2 ^ w
      let r := 2 ^ (w / (16 * n))
      let d := 2 ^ (w / (32 * n))
      let l := N / 2048
      let B := (3 * r + d - 1) / d
      ∀ fa : Machine.Ports N l l → Label n r,
        (∀ z, multiplicity fa z * r ^ n ≤ 4 * N) →
        (∀ i g, multiplicity (fun t : Fin l => fa (.inl t) i) g * r ≤ 2 * l) →
        let P := Format.prescribed d h (rounds n r h (12 * (C * N * d))) fa
        ∀ M : Bank (Fin n), M.budget F ≤ N * w ^ Q → r ^ n ≤ C * N * d →
          (∀ i, 100 * C * N * d ≤ 2 ^ M.width i * r) →
          Nonempty (Controller P A hn M B) →
          ∃ (S : Controller P A hn M B) (U : Val (tape N l l) → Val .unit → F) (v : ℕ),
            S.Agrees U ∧ Net F (tape N l l) .unit U v ∧ v ≤ N * w ^ k

theorem programmable_of_control (hctrl : ControlBound F) (K q : ℕ) :
    Programmable F (Cheap F K q) := by
  intro C hC n h hn hh A
  obtain ⟨k, hk⟩ := hctrl n h C (q + 8) hn hh hC A
  obtain ⟨δ, _, hs⟩ := Diagonal.scales C n h (Fintype.card A.I) hC hn
  refine ⟨k, ?_⟩
  filter_upwards [hk, hs, scales F n (1000000 * C) K q hn, eventually_ge_atTop (64 * n)] with w ctrl sc hb hw
  let N := 2 ^ w
  let r := 2 ^ (w / (16 * n))
  let d := 2 ^ (w / (32 * n))
  let l := N / 2048
  let B := (3 * r + d - 1) / d
  have ⟨hd, hd', _⟩ := batch_floor w n
  have s : Diagonal.Scales C n h (Fintype.card A.I) N r l l d 0 B :=
    sc.2 d 0 hd hd' (by simp)
  have hr : 16 ≤ r := by
    have ht : 4 ≤ w / (16 * n) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact Nat.pow_le_pow_right (n := 2) (by decide) ht
  obtain ⟨M, hm, hbit, hspec⟩ := hb
  have hl : 1 + 3 * r + Fintype.card (M.Bits F) ≤ l := by
    have hsq : r ^ 2 ≤ l := (Nat.pow_le_pow_right (by omega) hn).trans s.labels
    have hlin : 2 * (1 + 3 * r) ≤ l := by nlinarith
    change Fintype.card (M.Bits F) ≤ l / 2 at hbit
    omega
  have hsize : r ^ n ≤ C * N * d :=
    s.labels.trans ((by omega : l ≤ N).trans
      ((Nat.le_mul_of_pos_left N (by omega : 0 < C)).trans (Nat.le_mul_of_pos_right _ hd)))
  have hwidth : ∀ i, 1000000 * C * N * d * rate K q (N + 2) ≤ 2 ^ M.width i * r := by
    intro i
    rw [rate, show 1 + (N + 2) = N + 3 by omega]
    exact (hspec i).1
  have hrepeat (i : Fin n) : B ≤ 2 ^ M.repetitions i :=
    (Nat.mul_le_mul_right_iff hd).mp (s.copies.trans (by rw [mul_comm _ d]; exact (hspec i).2))
  intro fa hf hf'
  let P := Format.prescribed d h (rounds n r h (12 * (C * N * d))) fa
  by_cases hex : Nonempty (Controller P A hn M B)
  · have hroom (i : Fin n) : 100 * C * N * d ≤ 2 ^ M.width i * r := by
      calc
        _ ≤ 1000000 * C * N * d := by gcongr; decide
        _ ≤ 1000000 * C * N * d * rate K q (N + 2) := Nat.le_mul_of_pos_right _ (by unfold rate; omega)
        _ ≤ _ := hwidth i
    obtain ⟨S, U, v, hu, hnet, hv⟩ := ctrl fa hf hf' M hm hsize hroom hex
    refine ⟨U, S.pad, v, hu.1, hnet, hv, ?_⟩
    intro _ D hD G _ had T hcol ht hc hcode
    exact S.programs T (Format.ofScheme_eq T hcol ht) had
      (bill_bound T M hc hD s.pos hsize hwidth) hrepeat hcode U hu
  · obtain ⟨v, hv, hnet⟩ := DNet.discard F (tape N l l)
    let pad := (bits (tape N l l)).symm (fun _ => false)
    refine ⟨fun _ _ => 1, pad, v, rfl, hnet, ?_, ?_⟩
    · rw [wd_word] at hv
      exact (hv.trans s.tape).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < w) _))
    · intro _ D hD G _ _ T hcol ht hc hcode
      have he := controller_exists T M hcode hl (bill_bound T M hc hD s.pos hsize hwidth)
      rw [Format.ofScheme_eq T hcol ht] at he
      exact (hex he).elim

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-!
# Bounding the overhead of dispatch at the diagonal scale

Only feasible broadcasts at one fixed cut have to be supplied by
the site implementation. The dispatcher checks all public conditions
and handles malformed broadcasts and the separate unit branch.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Filter
variable {F : Type} [Field F] [Fintype F] {n h : ℕ}

private theorem packet_count (w n C h : ℕ) (hn : 2 ≤ n) (hw : 12 * C + 8 ≤ w) :
    let N := 2 ^ w
    let r := 2 ^ (w / (16 * n))
    let d := 2 ^ (w / (32 * n))
    let B := (3 * r + d - 1) / d
    r ^ 6 ≤ N ∧ Fintype.card (Packet n r (B * rounds n r h (12 * (C * N * d)))) < N ^ 8 := by
  intro N r d B
  have hw' : w < N := Nat.lt_two_pow_self
  have hr : 0 < r := by unfold r; positivity
  have ht (j : ℕ) (hj : j ≤ 16 * n) : r ^ j ≤ N := by
    unfold r N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ hj).trans (Nat.div_mul_le_self w _))
  have hrN : r ≤ N := by simpa using ht 1 (by omega)
  have hdN : d ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self w _)
  have hb : B ≤ N ^ 2 := by
    have hb' : B ≤ 3 * r + d := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    nlinarith
  have hg : rounds n r h (12 * (C * N * d)) ≤ N ^ 3 := by
    unfold rounds
    calc
      _ ≤ (12 * C) * N * d + 1 := by rw [← mul_assoc, ← mul_assoc]; exact Nat.add_le_add_right (Nat.div_le_self _ _) 1
      _ ≤ (12 * C) * N * N + N * N := by gcongr; nlinarith
      _ = (12 * C + 1) * N * N := by ring
      _ ≤ N ^ 3 := by rw [pow_succ, pow_two]; gcongr; omega
  refine ⟨ht 6 (by omega), ?_⟩
  simp only [Packet, Template, Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ N * N * (N ^ 2 * N ^ 3) := by have := ht n (by omega); gcongr
    _ = N ^ 7 := by ring
    _ < N ^ 8 := Nat.pow_lt_pow_right (by omega) (by decide)

theorem dispatch_scale (A : Expansion F n h) (hn : 2 ≤ n) (C k : ℕ) :
    ∀ᶠ w : ℕ in atTop,
      let N := 2 ^ w
      let r := 2 ^ (w / (16 * n))
      let d := 2 ^ (w / (32 * n))
      let l := N / 2048
      let B := (3 * r + d - 1) / d
      ∀ (fa : Machine.Ports N l l → Label n r) (M : Bank (Fin n)),
        let P := Format.prescribed d h (rounds n r h (12 * (C * N * d))) fa
        ∀ S : Controller P A hn M B,
          (∀ i, ∃ f, Install.Weight F f (N * w ^ k) ∧ S.Handles i f) →
          ∃ (U : Val (Machine.tape N l l) → Val .unit → F) (v : ℕ),
            S.Agrees U ∧ Net F (Machine.tape N l l) .unit U v ∧ v ≤ N * w ^ (max k 5 + 1) := by
  classical
  let c := Controller.dispatchCost n
  let t := ∑ s, ∑ i, A.cross s i
  filter_upwards [eventually_ge_atTop (100000000 + n + 12 * C + 8 + Fintype.card A.I + t + 6 * c)] with w hw
  intro N r d l B fa M P S hsite
  have hc (s) (i) : A.cross s i ≤ w := by
    have he : A.cross s i ≤ t := le_trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun s => ∑ i, A.cross s i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    omega
  have ⟨hr, hcount⟩ := packet_count w n C h hn (by omega)
  obtain ⟨U, v, hu, hnet, hv⟩ := S.dispatch
    (A.guard_size hn w (by omega) (by omega) (by omega) hc (by positivity) hr hcount) hsite
  refine ⟨U, v, hu, hnet, hv.trans ?_⟩
  have hw' : 0 < w := by omega
  let m := N * w ^ (max k 5)
  have hb (i : ℕ) (hi : i ≤ max k 5) : N * w ^ i ≤ m :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw' hi)
  have h₁ := hb 5 (le_max_right k 5)
  have h₂ := hb k (le_max_left k 5)
  have h₃ : N ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
  have : 0 < N := by unfold N; positivity
  calc
    _ ≤ c * (6 * m) := by apply Nat.mul_le_mul_left; change N * w ^ 5 + _ + _ + _ ≤ _; omega
    _ = (6 * c) * m := by ring
    _ ≤ w * m := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold m; rw [pow_succ]; ring

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Processor.PacketNet -/
section
/-!
# Reading a compact sequence at the marked slots

The prefix counter and the indirect reader use the same address
width. Doubling the array avoids truncating the extra counter bit.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.PackCode

open Install Control
abbrev Index (w : ℕ) := Fin (2 ^ w)

def scatter (w : ℕ) (x : Index w ⊕ Index w → Bool) (i : Index w) : Bool :=
  x (.inr (Fin.ofNat (2 ^ w) (histogram (x ∘ Sum.inl) true (some i))))

private def low (w : ℕ) (i : Index (w + 1)) : Index w := Fin.ofNat (2 ^ w) i.val

private def high (w : ℕ) (i : Index w) : Index (w + 1) :=
  i.castLE (by rw [pow_succ]; omega)

@[simp] private theorem low_high (w : ℕ) (i : Index w) : low w (high w i) = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private theorem decode_bits (w u : ℕ) (hu : u < 2 ^ w) :
    decode w (bits (word w) (Lookup.bits w u)) = ⟨u, hu⟩ :=
  (decode w).apply_symm_apply ⟨u, hu⟩

theorem scatter_net (F : Type) [Field F] (w : ℕ) :
    BNet F (scatter w) (200000 * 2 ^ w * (w + 1) ^ 3) := by
  let A := Option (Index w) × slots (word (w + 1))
  have counts := (prefix_bnet F w).parallel (BNet.id F (Index w))
  let addr : Index (w + 1) ⊕ Index (w + 1) × slots (word (w + 1)) → A ⊕ Index w
    | .inl i => .inr (low w i)
    | .inr (i, j) => .inl (some (low w i), j)
  have h := (counts.comp ((read_net F (w + 1)).pull addr)).comp
    ((BNet.id F (Index w)).pull (high w))
  convert h.mono (n := 200000 * 2 ^ w * (w + 1) ^ 3) (by
    simp only [A, Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option, card_slots, wd_word, Fintype.card_unit, slots]
    have hp : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
    have := Nat.le_mul_of_pos_right w hp
    ring_nf
    omega) using 1
  funext x i
  have hu : histogram (x ∘ Sum.inl) true (some i) < 2 ^ (w + 1) := by
    have := histogram_le (x ∘ Sum.inl) true (some i)
    have := Nat.one_le_pow w 2 (by decide)
    rw [pow_succ]
    omega
  change scatter w x i = x (.inr (low w (decode (w + 1)
    (bits (word (w + 1)) (Lookup.bits (w + 1) (histogram (x ∘ Sum.inl) true (some (low w (high w i)))))))))
  rw [low_high, decode_bits _ _ hu]
  rfl

def Matches (w : ℕ) (v marks data : Index w → Bool) : Prop :=
  ∀ i, marks i = true → v i = scatter w (Sum.elim marks data) i

open Classical in
theorem matches_net (F : Type) [Field F] (w : ℕ) :
    Weight F (fun x : Index w ⊕ Index w ⊕ Index w → Bool =>
      if Matches w (x ∘ Sum.inl) (fun j => x (.inr (.inl j))) (fun j => x (.inr (.inr j)))
      then 1 else 0) (210000 * 2 ^ w * (w + 1) ^ 3) := by
  let I := Index w ⊕ Index w ⊕ Index w
  have gather := (BNet.id F I).pair ((scatter_net F w).pull (Sum.inr : Index w ⊕ Index w → I))
  let row (x : Fin 3 → Bool) : F := if x 0 = true → x 1 = x 2 then 1 else 0
  let addr (p : Index w × Fin 3) : I ⊕ Index w :=
    if p.2 = 0 then .inl (.inr (.inl p.1)) else if p.2 = 1 then .inl (.inl p.1) else .inr p.1
  have h := gather.weight (((Weight.dense F (Fin 3) row).prod w).pull addr)
  convert h.mono (n := 210000 * 2 ^ w * (w + 1) ^ 3) (by
    simp only [I, Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring_nf
    omega) using 1
  funext x
  have he : Sum.elim (fun j => x (.inr (.inl j))) (fun j => x (.inr (.inr j))) =
      x ∘ Sum.inr := by funext j; cases j <;> rfl
  simp only [Matches, he]
  change _ = ∏ i, if x (.inr (.inl i)) = true → x (.inl i) = scatter w (x ∘ Sum.inr) i
    then 1 else 0
  simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const, Finset.prod_const_one, Function.comp_apply]

end OAI.LinearAlgebra.MatrixExponent.Processor.PackCode
end

section
/-! # Relating marked positions to ordered block concatenation -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.PackCode

open Finset Diagonal.Expansion
variable {w l : ℕ} {marks values data : Index w → Bool}

/-- The rank at a marked position is its index in the list of marks. -/
theorem rank_image {f : Fin l → Index w} (hf : StrictMono f)
    (hm : ∀ i, marks i = true ↔ ∃ j, f j = i) (j : Fin l) :
    Control.histogram marks true (some (f j)) = j.val := by
  rw [Control.histogram_some]
  have h : (univ.filter fun i => marks i = true ∧ i < f j) = (Iio j).image f := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_Iio, hm]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      exact ⟨k, hf.lt_iff_lt.mp hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, hf hk⟩
  rw [h, card_image_of_injective _ hf.injective, Fin.card_Iio]

theorem matches_image {f : Fin l → Index w} (hf : StrictMono f)
    (hm : ∀ i, marks i = true ↔ ∃ j, f j = i) (hl : l ≤ 2 ^ w) :
    Matches w values marks data ↔ ∀ j, values (f j) = data (Fin.castLE hl j) := by
  have h (j : Fin l) : scatter w (Sum.elim marks data) (f j) = data (Fin.castLE hl j) := by
    change data (Fin.ofNat _ (Control.histogram marks true (some (f j)))) = _
    rw [rank_image hf hm]
    exact congrArg data (Fin.ext (Nat.mod_eq_of_lt (j.isLt.trans_le hl)))
  constructor
  · exact fun hs j => (hs _ ((hm _).mpr ⟨j, rfl⟩)).trans (h j)
  · intro hs i hi
    obtain ⟨j, rfl⟩ := (hm i).mp hi
    exact (hs j).trans (h j).symm

/-- Any order-preserving placement of the active cells works. Slots
between them, and compact-array positions past the last cell, are ignored. -/
theorem matches_pack {P : Type} [LinearOrder P] [Fintype P] (f : P → ℕ)
    (x : (p : P) → Fin (f p) → Bool) (hl : ∑ p, f p = l) (hw : l ≤ 2 ^ w)
    (addr : Lex (Σ p, Fin (f p)) → Index w) (ha : StrictMono addr)
    (hm : ∀ i, marks i = true ↔ ∃ z, addr z = i)
    (hx : ∀ z, values (addr z) = x z.1 z.2) :
    Matches w values marks data ↔ pack f hl.le x = data ∘ Fin.castLE hw := by
  subst l
  let e := packOrder f
  have h : ∀ i, marks i = true ↔ ∃ j, (addr ∘ e) j = i := by
    intro i
    rw [hm]
    exact ⟨fun ⟨z, hz⟩ => ⟨e.symm z, by simpa using hz⟩, fun ⟨j, hj⟩ => ⟨e j, hj⟩⟩
  rw [matches_image (ha.comp e.strictMono) h hw, funext_iff]
  apply forall_congr'
  intro j
  have he := pack_at f le_rfl x (e j)
  change pack f le_rfl x (e.symm (e j)) = _ at he
  rw [e.symm_apply_apply] at he
  simp only [Function.comp_apply, hx, he]

variable {P : Type} [LinearOrder P] [Fintype P] {s : ℕ}

/-- Absolute positions in the uncompressed array. Its first `s`
bits are reserved for the fixed-length selector prefix. -/
noncomputable def grid (cap : P → ℕ) (hc : s + ∑ p, cap p ≤ 2 ^ w) (p : P) (j : Fin (cap p)) :
    Index w :=
  Fin.castLE hc (Fin.natAdd s ((packOrder cap).symm ⟨p, j⟩))

private theorem grid_mono {f cap : P → ℕ} (hf : ∀ p, f p ≤ cap p)
    (hc : s + ∑ p, cap p ≤ 2 ^ w) :
    StrictMono (fun z : Lex (Σ p, Fin (f p)) => grid cap hc z.1 (Fin.castLE (hf _) z.2)) := by
  intro x y h
  change s + _ < s + _
  apply Nat.add_lt_add_left
  apply (packOrder cap).symm.strictMono
  rcases Sigma.Lex.lt_def.mp h with h | ⟨he, h⟩
  · exact Sigma.Lex.lt_def.mpr (.inl h)
  · obtain ⟨p, i⟩ := x
    obtain ⟨q, j⟩ := y
    change p = q at he
    subst q
    exact Sigma.Lex.lt_def.mpr (.inr ⟨rfl, h⟩)

private theorem mono_append {m : ℕ} (hs : s ≤ 2 ^ w)
    (g : Fin m → Index w) (hg : StrictMono g) (hstart : ∀ i, s ≤ (g i).val) :
    StrictMono (Fin.append (Fin.castLE hs) g) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [Fin.append_left, Fin.append_right]
  · exact h
  · exact (Fin.isLt (n := s) _).trans_le (hstart _)
  · simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at h
    omega
  · apply hg
    simpa only [Fin.lt_def, Fin.val_natAdd, add_lt_add_iff_left] using h

/-- Mark the entire fixed prefix and the initial `f p` slots of each
reserved block. The comparison checks the prefix and packed blocks. -/
theorem matches_grid {f cap : P → ℕ} (hf : ∀ p, f p ≤ cap p)
    (hl : ∑ p, f p = l) (hc : s + ∑ p, cap p ≤ 2 ^ w) (hw : s + l ≤ 2 ^ w)
    (head : Fin s → Bool) (x : (p : P) → Fin (f p) → Bool)
    (hm : ∀ i, marks i = true ↔ i.val < s ∨
      ∃ (p : P) (j : Fin (cap p)), j.val < f p ∧ grid cap hc p j = i)
    (hhead : ∀ (i : Fin s), values (Fin.castLE (by omega) i) = head i)
    (htail : ∀ (p : P) (j : Fin (f p)), values (grid cap hc p (j.castLE (hf p))) = x p j) :
    Matches w values marks data ↔ Fin.append head (pack f hl.le x) = data ∘ Fin.castLE hw := by
  subst l
  have hs : s ≤ 2 ^ w := by omega
  let addr (z : Lex (Σ p, Fin (f p))) := grid cap hc z.1 (Fin.castLE (hf _) z.2)
  let e := packOrder f
  let loc := Fin.append (Fin.castLE hs) (addr ∘ e)
  have hmono : StrictMono loc := mono_append hs _ ((grid_mono hf hc).comp e.strictMono)
    (fun i => Nat.le_add_right _ _)
  have hmark (i) : marks i = true ↔ ∃ j, loc j = i := by
    rw [hm]
    constructor
    · rintro (hi | ⟨p, j, hj, rfl⟩)
      · exact ⟨Fin.castAdd _ ⟨i, hi⟩, by dsimp only [loc]; rw [Fin.append_left]; rfl⟩
      · refine ⟨Fin.natAdd s (e.symm (toLex ⟨p, ⟨j, hj⟩⟩)), ?_⟩
        dsimp only [loc]; rw [Fin.append_right, Function.comp_apply, e.apply_symm_apply]
        rfl
    · rintro ⟨j, rfl⟩
      induction j using Fin.addCases with
      | left i => dsimp only [loc]; rw [Fin.append_left]; exact .inl i.isLt
      | right i =>
        dsimp only [loc]; rw [Fin.append_right]
        exact .inr ⟨(e i).1, Fin.castLE (hf _) (e i).2, (e i).2.isLt, rfl⟩
  rw [matches_image hmono hmark hw, funext_iff]
  apply forall_congr'
  intro i
  induction i using Fin.addCases with
  | left j => simp only [loc, Fin.append_left, Function.comp_apply, hhead]
  | right j =>
    have he := pack_at f le_rfl x (e j)
    change pack f le_rfl x (e.symm (e j)) = _ at he
    rw [e.symm_apply_apply] at he
    simp only [loc, Fin.append_right, Function.comp_apply, he, addr, htail]

end OAI.LinearAlgebra.MatrixExponent.Processor.PackCode

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Processor.PackCode
attribute [local instance] memberOrder

variable {F : Type} [Field F] {n r d h N w : ℕ} (A : Expansion F n h)
  {hn : 2 ≤ n} {R : A.Report r d} {c : Class r} {marks values data : Index w → Bool}

abbrev crossLen (z : A.Alphabet hn N R c) (p : A.Members hn R c) :=
  A.width (z.1.val p) R.1 (A.shared N R c)

/-- A shared class uses all the bits charged by its report. A single
prefix-count check therefore verifies its entire symbol. -/
theorem matches_alphabet (z : A.Alphabet hn N R c) (hsh : A.shared N R c = true)
    (cap : A.Members hn R c → ℕ) (hf : ∀ p, A.crossLen z p ≤ cap p)
    (hc : A.selectorWidth hn R c + ∑ p, cap p ≤ 2 ^ w) (hw : A.classWidth R c ≤ 2 ^ w)
    (hm : ∀ i, marks i = true ↔ i.val < A.selectorWidth hn R c ∨
      ∃ (p : A.Members hn R c) (j : Fin (cap p)),
        j.val < A.crossLen z p ∧ grid cap hc p j = i)
    (hhead : ∀ i : Fin (A.selectorWidth hn R c),
      values (Fin.castLE (by omega) i) = A.selectorPrefix z.1 i)
    (htail : ∀ (p : A.Members hn R c) (j : Fin (A.crossLen z p)),
      values (grid cap hc p (j.castLE (hf p))) = z.2 p j) :
    Matches w values marks data ↔ A.alphabetCode hn N R c z = data ∘ Fin.castLE hw := by
  have hlen : A.classWidth R c = A.selectorWidth hn R c + ∑ p, A.crossLen z p := by
    simpa only [crossLen, width, hsh, ite_true] using A.classWidth_split z.1
  have hl : ∑ p, A.crossLen z p = A.classWidth R c - A.selectorWidth hn R c := by omega
  have hw' : A.selectorWidth hn R c + (A.classWidth R c - A.selectorWidth hn R c) ≤ 2 ^ w := by omega
  rw [matches_grid hf hl hc hw' (A.selectorPrefix z.1) z.2 hm hhead htail]
  constructor
  · intro h
    funext j
    exact congrFun h (A.codeSplit z.1 j)
  · intro h
    funext j
    exact congrFun h ((A.codeSplit z.1).symm j)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

/-!
# Fixed-width private packet records

The selector and its crossing bits fit in one record of constant size
for a fixed cube identity. Out-of-range selector codes and nonzero
padding bits carry zero weight.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Diagonal Finset Classical
variable {F : Type} [Field F] {n h p w t : ℕ} (A : Expansion F n h)

inductive Mode where
  | joint
  | both
  | side (b : Bool)
  deriving Fintype, DecidableEq

def Mode.cut : Mode → Bool
  | .joint => false
  | _ => true

def Mode.share : Mode → Bool
  | .side _ => true
  | _ => false

abbrev prefixSize := Nat.clog 2 (Fintype.card A.I)
def reserve := ∑ s, ∑ i, A.cross s i

theorem width_le (s : A.I) (i : Fin n) (b : Bool) : A.width s i b ≤ reserve A := by
  cases b
  · exact Nat.zero_le _
  · exact (single_le_sum (f := A.cross s) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (single_le_sum (f := fun z => ∑ j, A.cross z j) (fun _ _ => Nat.zero_le _) (mem_univ s))

abbrev Code := Fin (prefixSize A) ⊕ Fin (reserve A)
abbrev Row := (Bool × Spectral.Cube n × Fin h) ⊕ Code A
abbrev Inputs (p w t : ℕ) := (Fin p × Row A) ⊕ (A.I × Fin w) ⊕ PackCode.Index t

private theorem inhabited : Nonempty A.I := by
  by_contra hempty
  have : IsEmpty A.I := not_nonempty_iff.mp hempty
  have := A.full (fun _ => false) (fun _ => false)
  simp at this

def selector (z : Code A → Bool) : A.I :=
  letI := inhabited A
  Function.invFun A.selectorCode (z ∘ Sum.inl)

def used (i : Fin n) (b : Bool) (z : Code A → Bool) := A.width (selector A z) i b

def crossing (i : Fin n) (b : Bool) (z : Code A → Bool) (j : Fin (used A i b z)) :=
  z (.inr (j.castLE (width_le A _ _ _)))

def encode (i : Fin n) (b : Bool) (s : A.I) (v : Fin (A.width s i b) → Bool) : Code A → Bool :=
  Sum.elim (A.selectorCode s) (fun j => if hj : j.val < A.width s i b then v ⟨j, hj⟩ else false)

@[simp] theorem selector_encode (i : Fin n) (b : Bool) (s : A.I) (v : Fin (A.width s i b) → Bool) :
    selector A (encode A i b s v) = s := by
  have := inhabited A
  exact Function.leftInverse_invFun A.selectorCode.injective s

def ok (i : Fin n) (b : Bool) (z : Code A → Bool) : Prop :=
  encode A i b (selector A z) (crossing A i b z) = z

private theorem apply_encode {X : Type} (i : Fin n) (b : Bool)
    (s : A.I) (v : Fin (A.width s i b) → Bool)
    (g : (t : A.I) → (Fin (A.width t i b) → Bool) → X) :
    g (selector A (encode A i b s v)) (crossing A i b (encode A i b s v)) = g s v := by
  let k (t : A.I) (j : Fin (A.width t i b)) := encode A i b s v (.inr (j.castLE (width_le A t i b)))
  change g _ (k _) = _
  rw [selector_encode]
  apply congrArg (g s)
  funext j
  simp [k, encode, j.isLt]

@[simp] theorem ok_encode (i : Fin n) (b : Bool) (s : A.I) (v : Fin (A.width s i b) → Bool) :
    ok A i b (encode A i b s v) :=
  apply_encode A i b s v (encode A i b)

def modeValue (mode : Mode) (s : A.I) (i : Fin n) (x y : Block n h) :
    (cut : Bool) → (Fin (A.width s i cut) → Bool) → F
  | false, _ => A.weight s x y
  | true, z => match mode with
    | .side b => A.side s i b x y z
    | _ => A.value s i x y true z

def entry (i : Fin n) (mode : Mode) (u : Row A → Bool) : F :=
  let z := u ∘ Sum.inr
  if ok A i mode.cut z then
    modeValue A mode (selector A z) i (fun j => u (.inl (false, j))) (fun j => u (.inl (true, j)))
      mode.cut (crossing A i mode.cut z)
  else 0

theorem entry_encode (i : Fin n) (mode : Mode) (b : Bool) (hb : mode.cut = b)
    (s : A.I) (v : Fin (A.width s i b) → Bool) (u : Row A → Bool)
    (hu : u ∘ Sum.inr = encode A i b s v) :
    entry A i mode u =
      modeValue A mode s i (fun j => u (.inl (false, j))) (fun j => u (.inl (true, j))) b v := by
  unfold entry
  dsimp only
  rw [hu, hb, if_pos (ok_encode A i b s v)]
  exact apply_encode A i b s v (fun t v =>
    modeValue A mode t i (fun j => u (.inl (false, j))) (fun j => u (.inl (true, j))) b v)

def row (x : Inputs A p w t → Bool) (j : Fin p) (u : Row A) := x (.inl (j, u))
def raw (x : Inputs A p w t → Bool) (j : Fin p) := row A x j ∘ Sum.inr
def expected (x : Inputs A p w t → Bool) (s : A.I) := number (fun j => x (.inr (.inl (s, j))))
def compact (x : Inputs A p w t → Bool) (j : PackCode.Index t) := x (.inr (.inr j))

def tally (x : Inputs A p w t → Bool) (s : A.I) := multiplicity (selector A ∘ raw A x) s

/-- Uncompressed addresses reserve the full selector prefix and a
fixed crossing capacity for every packet in order. -/
def address (p : ℕ) : Fin p × Code A ≃ Fin (p * prefixSize A + p * reserve A) :=
  (Equiv.prodSumDistrib _ _ _).trans ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)

def position (p : ℕ) (z : Fin p × Code A) := (address A p z).val

theorem position_inj (p : ℕ) : Function.Injective (position A p) :=
  Fin.val_injective.comp (address A p).injective

def valueAt (x : Inputs A p w t → Bool) (k : PackCode.Index t) : Bool :=
  Function.extend (position A p) (fun z => raw A x z.1 z.2) (fun _ => false) k.val

def markAt (i : Fin n) (mode : Mode) (x : Inputs A p w t → Bool) (k : PackCode.Index t) : Bool :=
  Function.extend (position A p) (fun z => Sum.elim (fun _ => true)
    (fun j => decide (j.val < used A i mode.cut (raw A x z.1))) z.2) (fun _ => false) k.val

def kernel (i : Fin n) (mode : Mode) (x : Inputs A p w t → Bool) : F :=
  if (∀ s, tally A x s = expected A x s) ∧
      (mode.share = true → PackCode.Matches t (valueAt A x) (markAt A i mode x) (compact A x)) then
    ∏ j, entry A i mode (row A x j)
  else 0

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

/-! # An exact count check on fixed-width packet records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
open Install Classical Diagonal Finset
variable {F : Type} [Field F] {n h p w t v : ℕ} (A : Expansion F n h)

private theorem register_eq {I : Type} [Fintype I] {f g : (I → Bool) → ℕ} {a b : ℕ}
    (hf : Register F v f a) (hg : Register F v g b)
    (h₁ : ∀ x, f x < 2 ^ v) (h₂ : ∀ x, g x < 2 ^ v) :
    Weight F (fun x => if f x = g x then 1 else 0)
      (15 * Fintype.card I + 2 * a + 2 * b + 2100 * (1 + v)) := by
  have h := (hf.less hg h₁ h₂).pair (hg.less hf h₂ h₁)
  have k := h.weight (Weight.dense F (Unit ⊕ Unit)
    (fun x => if x (.inl ()) = false ∧ x (.inr ()) = false then 1 else 0))
  convert k.mono (n := 15 * Fintype.card I + 2 * a + 2 * b + 2100 * (1 + v)) (by simp; omega) using 1
  funext x
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, decide_eq_false_iff_not, not_lt,
    ← le_antisymm_iff]
  simp only [eq_comm]

theorem raw_support (j : Fin p) :
    ∃ S : Finset (Inputs A p w t), S.card ≤ Fintype.card (Code A) ∧
      ∀ x y, (∀ u ∈ S, x u = y u) → raw A x j = raw A y j := by
  let k : Code A → Inputs A p w t := fun u => .inl (j, .inr u)
  exact ⟨univ.image k, card_image_le,
    fun x y he => funext (fun i => he _ (mem_image_of_mem k (mem_univ i)))⟩

private theorem tally_net (s : A.I) (v : ℕ) :
    Register F v (fun x : Inputs A p w t → Bool => tally A x s)
      (Fintype.card (Inputs A p w t) + localCost (Fintype.card (Code A)) * p +
        20000 * (1 + p) * (1 + v)) := by
  let f (x : Inputs A p w t → Bool) (j : Fin p) := decide (selector A (raw A x j) = s)
  have dep : Depends f (Fintype.card (Code A)) := by
    intro j
    obtain ⟨S, hS, h⟩ := raw_support A (w := w) (t := t) j
    exact ⟨S, hS, fun x y he => by simp only [f, h x y he]⟩
  have hh := (dep.bnet F).comp (Register.weighted F v (fun _ : Fin p => 1))
  rw [Fintype.card_fin] at hh
  unfold Register
  convert hh using 1
  funext x
  congr 1
  simp [f, tally, Diagonal.multiplicity, Fintype.card_subtype]

private theorem expected_net (s : A.I) (v : ℕ) :
    Register F v (fun x : Inputs A p w t → Bool => expected A x s)
      (Fintype.card (Inputs A p w t) + 2 * w + 20000 * (1 + w) * (1 + v)) := by
  have h := BNet.pull (Register.weighted F v (fun j : Fin w => 2 ^ j.val))
    (fun j => (.inr (.inl (s, j)) : Inputs A p w t))
  rw [Fintype.card_fin] at h
  exact h

def countCost (p w t : ℕ) :=
  30 * Fintype.card (Inputs A p w t) + 2 * localCost (Fintype.card (Code A)) * p +
    100000 * (1 + p + w) * (2 + t + w)

theorem checked_counts (hp : p ≤ 2 ^ t) :
    Weight F (fun x : Inputs A p w t → Bool => if ∀ s, tally A x s = expected A x s then 1 else 0)
      ((1 + Fintype.card A.I) * countCost A p w t) := by
  let v := 1 + t + w
  let I := Inputs A p w t
  let test (s : A.I) (x : I → Bool) := if tally A x s = expected A x s then (1 : F) else 0
  have hh (s : A.I) : Weight F (test s) (countCost A p w t - 5 * Fintype.card I) := by
    have ht (x : I → Bool) : tally A x s < 2 ^ v := calc
      tally A x s ≤ Fintype.card (Fin p) := Fintype.card_subtype_le (fun j => selector A (raw A x j) = s)
      _ ≤ 2 ^ t := by simpa using hp
      _ < 2 ^ v := Nat.pow_lt_pow_right (by decide) (by omega)
    have he (x : I → Bool) : expected A x s < 2 ^ v :=
      (number_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    apply (register_eq (tally_net A s v) (expected_net A s v) ht he).mono
    unfold countCost I v
    ring_nf
    omega
  have net := Weight.finite_product test hh
  simp only [test, prod_ite_zero, mem_univ, forall_const, prod_const_one] at net
  apply net.mono
  have ht : 5 * Fintype.card I ≤ countCost A p w t := by unfold countCost I; omega
  rw [Nat.add_sub_of_le ht, add_mul, one_mul]
  omega

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

/-!
# A trivalent network for one packet class

Prepare marks and values with bounded input dependence. The remaining
work is one batched read, histogram comparisons, and independent
constant-arity weights.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Install Classical Diagonal Finset PackCode
variable {F : Type} [Field F] {n h p w t : ℕ} (A : Expansion F n h) (i : Fin n) (mode : Mode)

private def requests (x : Inputs A p w t → Bool) : Index t ⊕ Index t ⊕ Index t → Bool :=
  Sum.elim (valueAt A x) (Sum.elim (fun j => mode.share && markAt A i mode x j) (compact A x))

private theorem request_dep :
    Depends (requests (p := p) (w := w) (t := t) A i mode) (1 + Fintype.card (Code A)) := by
  have both (j : Index t) :
      ∃ S : Finset (Inputs A p w t), S.card ≤ 1 + Fintype.card (Code A) ∧
        ∀ x y, (∀ u ∈ S, x u = y u) →
          valueAt A x j = valueAt A y j ∧ markAt A i mode x j = markAt A i mode y j := by
    by_cases hj : ∃ k, position A p k = j.val
    · obtain ⟨⟨u, k⟩, he⟩ := hj
      obtain ⟨S, hS, hs⟩ := raw_support A (w := w) (t := t) u
      refine ⟨S, by omega, fun x y h => ?_⟩
      simp only [valueAt, markAt, ← he, (position_inj A p).extend_apply, hs x y h, and_self]
    · refine ⟨∅, by simp, fun x y _ => ?_⟩
      simp only [valueAt, markAt, Function.extend_apply' _ _ _ hj, and_self]
  rintro (j|j|j)
  · obtain ⟨S, hS, he⟩ := both j
    exact ⟨S, hS, fun x y h => (he x y h).1⟩
  · obtain ⟨S, hS, he⟩ := both j
    exact ⟨S, hS, fun x y h => congrArg (mode.share && ·) (he x y h).2⟩
  · exact ⟨{.inr (.inr j)}, by simp, fun x y h => h _ (mem_singleton_self _)⟩

private theorem checked_stream :
    Weight F (fun x : Inputs A p w t → Bool =>
      if mode.share = true → Matches t (valueAt A x) (markAt A i mode x) (compact A x) then 1 else 0)
      (Fintype.card (Inputs A p w t) + localCost (1 + Fintype.card (Code A)) * (3 * 2 ^ t) +
        210000 * 2 ^ t * (t + 1) ^ 3) := by
  have hr := (request_dep (p := p) (w := w) (t := t) A i mode).bnet F
  have hs := hr.weight (matches_net F t)
  convert hs using 1
  · funext x
    cases he : mode.share <;> simp [requests, Matches, he]
  · simp only [Fintype.card_sum, Fintype.card_fin, Index]
    ring

private theorem entries_net :
    Weight F (fun x : Inputs A p w t → Bool => ∏ j, entry A i mode (row A x j))
      (Fintype.card (Inputs A p w t) + 2 * (p * Fintype.card (Row A)) +
        p * (8 * 2 ^ Fintype.card (Row A))) := by
  have h := Weight.sigma_prod (fun _ : Fin p => entry A i mode)
    (fun _ => Weight.dense F (Row A) (entry A i mode))
  let addr (z : Σ _ : Fin p, Row A) : Inputs A p w t := .inl (z.1, z.2)
  convert h.pull addr using 1 <;> try rfl
  simp only [Fintype.card_sigma, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin]

private def rawCost (p w t : ℕ) :=
  12 * Fintype.card (Inputs A p w t) + (1 + Fintype.card A.I) * countCost A p w t +
    localCost (1 + Fintype.card (Code A)) * (3 * 2 ^ t) + 210000 * 2 ^ t * (t + 1) ^ 3 +
    2 * (p * Fintype.card (Row A)) + p * (8 * 2 ^ Fintype.card (Row A))

private theorem raw_net (hp : p ≤ 2 ^ t) :
    Weight F (kernel (p := p) (w := w) (t := t) A i mode) (rawCost A p w t) := by
  have h := (checked_counts (w := w) A hp).mul ((checked_stream A i mode).mul (entries_net A i mode))
  convert h using 1
  · funext x
    simp only [kernel, ite_and, ite_mul, one_mul, zero_mul]
  · unfold rawCost
    ring

def cost :=
  let M := 1 + Fintype.card (Row A) + Fintype.card A.I
  12 * M + (1 + Fintype.card A.I) * (30 * M + 2 * localCost (Fintype.card (Code A)) + 400000) +
    3 * localCost (1 + Fintype.card (Code A)) + 210000 +
    2 * Fintype.card (Row A) + 8 * 2 ^ Fintype.card (Row A)

theorem kernel_net (hp : p ≤ 2 ^ t) :
    Weight F (kernel (p := p) (w := w) (t := t) A i mode) (cost A * 2 ^ t * (1 + w + t) ^ 3) := by
  apply (raw_net A i mode hp).mono
  let M := 1 + Fintype.card (Row A) + Fintype.card A.I
  let v := 1 + w + t
  let U := 2 ^ t * v ^ 3
  have hB : 0 < 2 ^ t := by positivity
  have hv : 0 < v := by omega
  have ht : 2 ^ t ≤ U := Nat.le_mul_of_pos_right _ (by positivity)
  have hp' := hp.trans ht
  have hv' : v ≤ U := (Nat.le_pow (by decide : 0 < 3)).trans (Nat.le_mul_of_pos_left _ hB)
  have hi : Fintype.card (Inputs A p w t) ≤ M * U := by
    rw [Fintype.card_sum, Fintype.card_sum (α := A.I × Fin w),
      Fintype.card_prod (Fin p) (Row A), Fintype.card_prod A.I (Fin w),
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    calc
      _ ≤ U * Fintype.card (Row A) + (Fintype.card A.I * U + U) := by gcongr; omega
      _ = _ := by unfold M; ring
  have hw : (1 + p + w) * (2 + t + w) ≤ 4 * U := by
    calc
      _ ≤ (2 ^ t + v) * (2 * v) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (2 ^ t * v + 2 ^ t * v) * (2 * v) := by
        gcongr
        · exact Nat.le_mul_of_pos_right _ hv
        · exact Nat.le_mul_of_pos_left _ hB
      _ = 4 * 2 ^ t * v ^ 2 := by ring
      _ ≤ _ := by unfold U; rw [← mul_assoc]; gcongr; decide
  have hh : countCost A p w t ≤ (30 * M + 2 * localCost (Fintype.card (Code A)) + 400000) * U := by
    unfold countCost
    rw [mul_assoc 100000]
    calc
      _ ≤ 30 * (M * U) + 2 * localCost (Fintype.card (Code A)) * U + 100000 * (4 * U) := by gcongr
      _ = _ := by ring
  have hh' : 210000 * 2 ^ t * (t + 1) ^ 3 ≤ 210000 * U := by unfold U; rw [← mul_assoc]; gcongr; omega
  unfold rawCost
  calc
    _ ≤ 12 * (M * U) + (1 + Fintype.card A.I) * ((30 * M + 2 * localCost (Fintype.card (Code A)) + 400000) * U) +
        localCost (1 + Fintype.card (Code A)) * (3 * U) + 210000 * U +
        2 * (U * Fintype.card (Row A)) + U * (8 * 2 ^ Fintype.card (Row A)) := by gcongr
    _ = cost A * U := by unfold cost; dsimp only [M]; ring
    _ = _ := by rw [mul_assoc]

def rowSize := prefixSize A + reserve A + 1
def height (p : ℕ) := Nat.clog 2 ((p + 1) * rowSize A)

theorem height_bounds (p : ℕ) :
    (p + 1) * rowSize A ≤ 2 ^ height A p ∧ 2 ^ height A p ≤ 2 * ((p + 1) * rowSize A) := by
  let k := (p + 1) * rowSize A
  have hk : 0 < k := by unfold k rowSize; positivity
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  have hu : height A p ≤ Nat.log 2 k + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  calc
    _ ≤ 2 ^ (Nat.log 2 k + 1) := Nat.pow_le_pow_right (by decide) hu
    _ ≤ 2 * k := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hk.ne')

theorem capacity (p : ℕ) : p * (prefixSize A + reserve A) ≤ 2 ^ height A p :=
  (Nat.mul_le_mul (Nat.le_succ p) (Nat.le_succ _)).trans (height_bounds A p).1

def rate :=
  Weight.switchCost 2 * (Fintype.card (Row A) + Fintype.card A.I + 2 * rowSize A +
    cost A * (2 * rowSize A) * (2 + Nat.clog 2 (rowSize A)) ^ 3 + 1)

/-- A two-bit mode can vary with the report. The cost per member is
polynomial in the width of the count fields and independent of the cut. -/
theorem switched_net (pick : (Fin 2 → Bool) → Mode) (hp : p < 2 ^ w) :
    Weight F (fun x : Fin 2 ⊕ Inputs A p w (height A p) → Bool =>
      kernel A i (pick (x ∘ Sum.inl)) (x ∘ Sum.inr)) (rate A * (1 + p) * (1 + w) ^ 3) := by
  let t := height A p
  have hs : 0 < rowSize A := by unfold rowSize; omega
  obtain ⟨hlo, hhi⟩ := height_bounds A p
  have hpt : p ≤ 2 ^ t := ((Nat.le_succ p).trans (Nat.le_mul_of_pos_right _ hs)).trans hlo
  have ht : t ≤ w + Nat.clog 2 (rowSize A) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul hp (Nat.le_pow_clog (by decide) _)
  let v := 2 + Nat.clog 2 (rowSize A)
  have hlen : 1 + w + t ≤ v * (1 + w) := by unfold v; ring_nf; omega
  have hc : Fintype.card (Inputs A p w t) ≤
      p * Fintype.card (Row A) + Fintype.card A.I * w + 2 * ((p + 1) * rowSize A) := by
    rw [Fintype.card_sum, Fintype.card_sum (α := A.I × Fin w),
      Fintype.card_prod (Fin p) (Row A), Fintype.card_prod A.I (Fin w),
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← add_assoc]
    exact Nat.add_le_add_left hhi _
  apply (Weight.switch _ (fun z => kernel_net A i (pick z) (w := w) hpt)).mono
  rw [Fintype.card_fin, rate, mul_assoc _ (1 + p), mul_assoc (Weight.switchCost 2)]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ p * Fintype.card (Row A) + Fintype.card A.I * w + 2 * ((p + 1) * rowSize A) +
        cost A * (2 * ((p + 1) * rowSize A)) * (v * (1 + w)) ^ 3 + 1 := by gcongr
    _ ≤ _ := by rw [show 2 + Nat.clog 2 (rowSize A) = v from rfl]; ring_nf; omega

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

/-! # Private assignments for a fixed class and public report -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Classical Diagonal
variable {F : Type} [Field F] {n h p w t r N d : ℕ} (A : Expansion F n h)
  {hn : 2 ≤ n} {R : A.Report r d} {c : Class r}

attribute [local instance] Expansion.memberOrder

scoped instance memberLE : LE (A.Members hn R c) := (A.memberOrder hn R c).toLE
scoped instance memberLT : LT (A.Members hn R c) := (A.memberOrder hn R c).toLT

abbrev MemberOrder (hn : 2 ≤ n) (R : A.Report r d) (c : Class r) (p : ℕ) :=
  @OrderIso (Fin p) (A.Members hn R c) _ (A.memberOrder hn R c).toLE

def enumerate (hp : Fintype.card (A.Members hn R c) = p) : MemberOrder A hn R c p :=
  Fintype.orderIsoFinOfCardEq _ hp

def symbol (e : MemberOrder A hn R c p) (z : A.Alphabet hn N R c) (j : Fin p) : Code A → Bool :=
  encode A R.1 (A.shared N R c) (z.1.val (e j)) (z.2 (e j))

theorem symbol_injective (e : MemberOrder A hn R c p) :
    Function.Injective (symbol A (N := N) e) := by
  rintro ⟨s, x⟩ ⟨s', y⟩ he
  have hs : s = s' := by
    apply Subtype.ext
    funext j
    obtain ⟨k, rfl⟩ := e.surjective j
    simpa only [symbol, selector_encode] using congrArg (selector A) (congrFun he k)
  subst s'
  congr 1
  funext j k
  obtain ⟨l, rfl⟩ := e.surjective j
  have h' := congrFun (congrFun he l) (.inr (k.castLE (width_le A _ _ _)))
  simpa [symbol, encode, k.isLt] using h'

private theorem multiplicity_equiv {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq Z]
    (e : I ≃ J) (f : J → Z) (z : Z) : multiplicity (f ∘ e) z = multiplicity f z :=
  Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem symbol_iff (e : MemberOrder A hn R c p) (x : Inputs A p w t → Bool) :
    (∀ j, ok A R.1 (A.shared N R c) (raw A x j)) ∧
      (∀ s, tally A x s = (R.2 (c, s)).val) ↔ ∃ z : A.Alphabet hn N R c, symbol A e z = raw A x := by
  constructor
  · rintro ⟨hraw, ht⟩
    let f := selector A ∘ raw A x
    let s : A.Selectors hn R c :=
      ⟨f ∘ e.symm, fun k => (multiplicity_equiv e.symm.toEquiv f k).trans (ht k)⟩
    let z : A.Alphabet hn N R c :=
      ⟨s, fun j => crossing A R.1 (A.shared N R c) (raw A x (e.symm j))⟩
    refine ⟨z, funext fun j => ?_⟩
    exact (hraw (e.symm (e j))).trans (by rw [e.symm_apply_apply])
  · rintro ⟨z, hz⟩
    constructor
    · rw [← hz]
      exact fun j => ok_encode A _ _ _ _
    · intro s
      have hf : selector A ∘ raw A x = z.1.val ∘ e := by
        funext j
        rw [← hz]
        exact selector_encode A _ _ _ _
      rw [tally, hf]
      exact (multiplicity_equiv e.toEquiv _ _).trans (z.1.2 s)

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

/-! # Checking a packed shared symbol in a fixed rectangular layout -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Finset Diagonal Diagonal.Expansion PackCode
variable {F : Type} [Field F] {n h p w t r N d : ℕ} (A : Expansion F n h)
  {hn : 2 ≤ n} {R : A.Report r d} {c : Class r}

attribute [local instance] memberOrder

private theorem fixed_rank {P : Type} [LinearOrder P] [Fintype P] (e : Fin p ≃o P)
    (D : ℕ) (j : Fin p) (k : Fin D) :
    ((packOrder (fun _ : P => D)).symm (toLex ⟨e j, k⟩)).val = (finProdFinEquiv (j, k)).val := by
  rw [packOrder, serial_rank]
  change start (fun _ => D) (e j) + k.val = k.val + D * j.val
  rw [start, sum_filter, ← e.toEquiv.sum_comp]
  change (∑ i, if e i < e j then D else 0) + k.val = _
  simp only [e.lt_iff_lt, ← sum_filter]
  rw [show univ.filter (fun i => i < j) = Iio j by ext; simp]
  simp [Fin.card_Iio, mul_comm, add_comm]

theorem symbol_width (e : MemberOrder A hn R c p) (z : A.Alphabet hn N R c) :
    A.classWidth R c ≤ p * (prefixSize A + reserve A) := by
  have hp : Fintype.card (A.Members hn R c) = p := (Fintype.card_congr e.symm.toEquiv).trans (Fintype.card_fin _)
  rw [A.classWidth_spec z.1]
  calc
    _ ≤ ∑ _ : A.Members hn R c, (prefixSize A + reserve A) := by
      apply sum_le_sum
      intro j _
      rw [add_comm]
      exact Nat.add_le_add_left (width_le A _ _ true) _
    _ = _ := by simp only [sum_const, card_univ, hp, nsmul_eq_mul, Nat.cast_id]

private theorem value_at (x : Inputs A p w t → Bool) (j : Fin p) (k : Code A)
    (i : Index t) (hi : position A p (j, k) = i.val) :
    valueAt A x i = raw A x j k := by
  unfold valueAt
  rw [← hi, (position_inj A p).extend_apply]

private theorem mark_at (i : Fin n) (mode : Mode) (x : Inputs A p w t → Bool) (j : Fin p)
    (k : Code A) (u : Index t) (hu : position A p (j, k) = u.val) :
    markAt A i mode x u = Sum.elim (fun _ => true)
      (fun b => decide (b.val < used A i mode.cut (raw A x j))) k := by
  unfold markAt
  rw [← hu, (position_inj A p).extend_apply]

theorem match_code (e : MemberOrder A hn R c p) (z : A.Alphabet hn N R c) (mode : Mode)
    (x : Inputs A p w t → Bool) (hz : symbol A e z = raw A x)
    (hcut : mode.cut = A.shared N R c) (hsh : A.shared N R c = true)
    (hcap : p * (prefixSize A + reserve A) ≤ 2 ^ t) :
    Matches t (valueAt A x) (markAt A R.1 mode x) (compact A x) ↔
      A.alphabetCode hn N R c z = compact A x ∘ Fin.castLE ((symbol_width A e z).trans hcap) := by
  let P := A.Members hn R c
  let : LT P := (A.memberOrder hn R c).toLT
  let D := fun _ : P => reserve A
  let H := fun _ : P => prefixSize A
  have hp : Fintype.card P = p := (Fintype.card_congr e.symm.toEquiv).trans (Fintype.card_fin _)
  have hs : A.selectorWidth hn R c = p * prefixSize A := by
    change (∑ _j : P, prefixSize A) = _
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, hp]
  have hc : A.selectorWidth hn R c + ∑ j, D j ≤ 2 ^ t := by
    simpa only [D, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, hp, hs, ← mul_add] using hcap
  have hu (j) : used A R.1 mode.cut (raw A x j) = A.crossLen z (e j) := by
    simp only [← hz, used, symbol, selector_encode, hcut, crossLen]
  have hpos (j : Fin p) (k : Fin (reserve A)) :
      position A p (j, .inr k) = (grid D hc (e j) k).val := by
    change p * prefixSize A + (finProdFinEquiv (j, k)).val =
      A.selectorWidth hn R c + ((packOrder D).symm (toLex ⟨e j, k⟩)).val
    rw [hs]
    exact congrArg _ (fixed_rank e (reserve A) j k).symm
  refine A.matches_alphabet z hsh D (fun _ => width_le A _ _ _) hc _ ?_ ?_ ?_
  · intro i
    constructor
    · intro hm
      have hex : ∃ y, position A p y = i.val := by
        by_contra! hh
        unfold markAt at hm
        rw [Function.extend_apply' _ _ _ (not_exists.mpr hh)] at hm
        contradiction
      obtain ⟨⟨j, k|k⟩, he⟩ := hex
      · left
        rw [hs, ← he]
        exact (finProdFinEquiv (j, k)).isLt
      · right
        rw [mark_at A R.1 mode x j (.inr k) i he] at hm
        refine ⟨e j, k, ?_, Fin.ext ((hpos j k).symm.trans he)⟩
        simpa only [Sum.elim_inr, decide_eq_true_eq, hu] using hm
    · rintro (hi | ⟨j, k, hk, rfl⟩)
      · rw [hs] at hi
        obtain ⟨⟨j, k⟩, hh⟩ := finProdFinEquiv.surjective (⟨i.val, hi⟩ : Fin (p * prefixSize A))
        exact mark_at A R.1 mode x j (.inl k) i (congrArg Fin.val hh)
      · obtain ⟨u, rfl⟩ := e.surjective j
        rw [mark_at A R.1 mode x u (.inr k) _ (hpos u k)]
        simp only [Sum.elim_inr, decide_eq_true_eq, hu, hk]
  · intro i
    obtain ⟨⟨j, k⟩, rfl⟩ := (packOrder H).symm.surjective i
    obtain ⟨u, rfl⟩ := e.surjective j
    have hh := pack_at H le_rfl (fun j => A.selectorCode (z.1.val j)) (toLex ⟨e u, k⟩)
    calc
      _ = raw A x u (.inl k) := by
        apply value_at
        exact (fixed_rank e (prefixSize A) u k).symm
      _ = _ := by rw [← hz]; exact hh.symm
  · intro j k
    obtain ⟨u, rfl⟩ := e.surjective j
    rw [value_at A x u (.inr _) _ (hpos u _), ← hz]
    simp [symbol, encode, k.isLt]

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Processor.Vector.Cases -/
section
/-!
# Simultaneous arithmetic on valid inputs

The same circuit handles every setting in the indicated domain.
Registers are interpreted modulo their capacity. Only comparisons and
indirect reads need hypotheses about the sizes of their operands.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector
open Coloring
variable {F S : Type} [Field F] {w : ℕ} {U : Coloring.Format}

abbrev Array (S : Type) (w : ℕ) := S → B w → ℕ

def fits (f : Array S w) := ∀ s i, f s i < 2 ^ w

def packed (F : Type) [Field F] (inp : S → U.obj) (f : Array S w) (c : ℕ) : Prop :=
  ∃ g, Coloring.Cheap F w w U (Perm w) g c ∧ ∀ s i, g (inp s) i = Fin.ofNat (2 ^ w) (f s i)

namespace packed

variable {inp : S → U.obj} {f g : Array S w} {m n : ℕ}

theorem mono (h : packed F inp f m) (le : m ≤ n) : packed F inp f n := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨a, ha.mono le, he⟩

theorem const (F : Type) [Field F] (inp : S → U.obj) (f : B w → ℕ)
    (hw : U.width ≤ 2 ^ w * (100 + w) ^ m) : packed F inp (fun _ => f) (m + 2) := by
  have h₁ : U.width ≤ 2 ^ w * (100 + w) ^ (m + 1) := hw.trans (by gcongr <;> omega)
  have h₂ : (Perm w).width ≤ 2 ^ w * (100 + w) ^ (m + 1) := by
    rw [Format.width_vec, Format.width_addr]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (Nat.le_pow (by omega)))
  exact ⟨_, Cheap.const F h₁ h₂ (fun i => Fin.ofNat (2 ^ w) (f i)), fun _ _ => rfl⟩

theorem width (hf : packed F inp f m) : U.width ≤ 2 ^ w * (100 + w) ^ m := by
  obtain ⟨_, ⟨v, _, hv⟩, _⟩ := hf
  omega

theorem lookup (hf : packed F inp f m) (hg : packed F inp g n) :
    packed F inp (fun s i => f s (Fin.ofNat (2 ^ w) (g s i))) (max m n + 10) := by
  obtain ⟨a, ha, he⟩ := hf
  obtain ⟨b, hb, hi⟩ := hg
  have h := (ha.pair hb).comp (Cheap.lookup F w w (.addr w) le_rfl (by simp))
  exact ⟨_, h.mono (by omega), fun s i => by simp only [Function.comp_apply, hi, he]⟩

/-- A fixed unary table may be evaluated on every register at once. -/
theorem unary (hf : packed F inp f m) (h : fits f) (t : ℕ → ℕ) :
    packed F inp (fun s i => t (f s i)) (m + 12) := by
  have he := ((const F inp (fun i : B w => t i.val) hf.width).lookup hf).mono
    (n := m + 12) (by omega)
  convert he using 1
  funext s i
  exact congrArg t (Nat.mod_eq_of_lt (h s i)).symm

theorem add (hf : packed F inp f m) (hg : packed F inp g n) :
    packed F inp (fun s i => f s i + g s i) (max m n + 7) := by
  obtain ⟨a, ha, he⟩ := hf
  obtain ⟨b, hb, hi⟩ := hg
  have h : Coloring.Cheap F 0 w (.pair (.addr w) (.addr w)) (.addr w) (fun x => x.1 + x.2) 4 :=
    ⟨_, numeric_add F w, by simp only [Format.width_pair, Format.width_addr]; ring_nf; omega⟩
  refine ⟨_, (((ha.pair hb).zip).comp (Coloring.Cheap.map _ (fun _ => h))).mono (by omega), ?_⟩
  intro s i
  change a (inp s) i + b (inp s) i = _
  rw [he, hi]
  exact Fin.ext (Nat.add_mod _ _ _).symm

theorem select {t u : Array S w} {a b : ℕ}
    (hf : packed F inp f m) (hg : packed F inp g n)
    (ht : packed F inp t a) (hu : packed F inp u b) (h : fits f) (k : fits g) :
    packed F inp (fun s i => if f s i < g s i then t s i else u s i)
      (max (max m n) (max a b) + 12) := by
  obtain ⟨x, hx, hx'⟩ := hf
  obtain ⟨y, hy, hy'⟩ := hg
  obtain ⟨z, hz, hz'⟩ := ht
  obtain ⟨v, hv, hv'⟩ := hu
  have cmp : Coloring.Cheap F 0 w (.pair (.addr w) (.addr w)) .bit (fun x => decide (x.1 < x.2)) 3 :=
    ⟨_, numeric_lt F w, by simp only [Format.width_pair, Format.width_addr]; rw [Format.width_bit]; ring_nf; omega⟩
  have bit := ((hx.pair hy).zip).comp (Coloring.Cheap.map _ (fun _ => cmp))
  have step := (((hz.pair hv).zip.pair bit).zip).comp (Coloring.Cheap.map _ (fun _ => cheap_select F w))
  refine ⟨_, step.mono (by omega), ?_⟩
  intro s i
  simp only [Function.comp_apply, hx', hy', hz', hv', decide_eq_true_eq]
  change (if f s i % 2 ^ w < g s i % 2 ^ w then _ else _) = _
  rw [Nat.mod_eq_of_lt (h s i), Nat.mod_eq_of_lt (k s i)]
  split <;> rfl

end packed
end OAI.LinearAlgebra.MatrixExponent.Processor.Vector
end

section
/-! # Routing lanes to one of two computations by a fixed partition -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
open Coloring

variable {F S I J K : Type} [Field F] {w c : ℕ} {U : Coloring.Format} {inp : S → U.obj}

/-- Both stages may use every lane. Empty index sets need no dummy input. -/
theorem casesOn (hw : 1 ≤ w) (f : S → K → I ⊕ J → ℕ) (idx : B w → K) (arg : B w → I ⊕ J)
    (h₁ : ∀ a : B w → I, packed F inp (fun s j => f s (idx j) (.inl (a j))) c)
    (h₂ : ∀ a : B w → J, packed F inp (fun s j => f s (idx j) (.inr (a j))) c) :
    packed F inp (fun s j => f s (idx j) (arg j)) (c + 14) := by
  classical
  rcases isEmpty_or_nonempty I with he|hi
  · let k := Sum.elim (isEmptyElim : I → J) id
    have h (x : I ⊕ J) : Sum.inr (k x) = x := by cases x; exact isEmptyElim ‹I›; rfl
    simpa only [Function.comp_apply, h] using (h₂ (k ∘ arg)).mono (n := c + 14) (by omega)
  rcases isEmpty_or_nonempty J with he|hj
  · let k := Sum.elim id (isEmptyElim : J → I)
    have h (x : I ⊕ J) : Sum.inl (k x) = x := by cases x; rfl; exact isEmptyElim ‹J›
    simpa only [Function.comp_apply, h] using (h₁ (k ∘ arg)).mono (n := c + 14) (by omega)
  let l := Sum.elim id (fun _ : J => hi.some)
  let r := Sum.elim (fun _ : I => hj.some) id
  let mask := Sum.elim (fun _ : I => 0) (fun _ : J => 1)
  have a := h₁ (l ∘ arg)
  have b := h₂ (r ∘ arg)
  have m := const F inp (mask ∘ arg) a.width
  have n := const F inp (fun _ => 1) a.width
  have hp : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
  have hf := m.select n a b (fun _ j => by cases h : arg j <;> simp [mask, h, hp])
    (fun _ _ => hp)
  convert hf.mono (n := c + 14) (by omega) using 1
  funext s j
  cases h : arg j <;> simp [l, r, mask, h]

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section
/-! # Indirect reads through fixed finite lookup tables -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
open Coloring

variable {F S J : Type} [Field F] {w : ℕ} {U : Coloring.Format}
  {inp : S → U.obj} {c d : ℕ}

theorem reduce {f : Array S w} (h : packed F inp f c) :
    packed F inp (fun s i => f s i % 2 ^ w) c := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, ht, fun s i => (he s i).trans (Fin.ext (Nat.mod_mod _ _).symm)⟩

/-- A fixed indexing of the possible requests suffices. It is not
necessary to compute an inverse table from the input data. -/
theorem fetch [Nonempty J] (keys : S → B w → J) (idx : J ↪ B w) (f : S → J → ℕ)
    (hk : packed F inp (fun s i => (idx (keys s i)).val) c)
    (ht : ∀ key : B w → J, packed F inp (fun s i => f s (key i)) d) :
    packed F inp (fun s i => f s (keys s i)) (max d c + 10) := by
  classical
  let j := Function.invFun idx
  have hh := (ht j).lookup hk
  have he (s : S) (i : B w) : Fin.ofNat (2 ^ w) (idx (keys s i)).val = idx (keys s i) :=
    Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
  have hi (k : J) : j (idx k) = k := Function.leftInverse_invFun idx.injective _
  simpa only [he, hi] using hh

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section
/-! # Converting circuits on named bits into packed word arrays -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector
open Install Coloring

abbrev raw (I : Type) [Fintype I] : Coloring.Format := ⟨I → Bool, I, .refl _⟩

variable {F S I J : Type} [Field F] [Fintype I] [Fintype J] {w : ℕ}
  {inp : S → I → Bool} {f : Array S w} {m c : ℕ}

theorem packed.of_net (k : (I → Bool) → B w × slots (word w) → Bool)
    (hk : BNet F k m) (hc : Fintype.card I + 2 ^ w * w + m ≤ 2 ^ w * (100 + w) ^ c)
    (he : ∀ s j b, k (inp s) (j, b) = digits w (f s j) b) :
    packed (U := raw I) F inp f c := by
  refine ⟨(Perm w).code.symm ∘ k, ⟨m, ?_, ?_⟩, ?_⟩
  · simpa only [Circuit, Function.comp_def, Equiv.apply_symm_apply, raw, Equiv.refl_symm, Equiv.refl_apply] using hk
  · simpa [raw, Perm] using hc
  · intro s i
    change Control.decode w (fun t => k (inp s) (i, t)) = _
    simp only [he, digits, Equiv.apply_symm_apply]

theorem packed.reshape (k : (I → Bool) → J × slots (word w) → Bool) (idx : B w → J)
    (hk : BNet F k m) (hc : Fintype.card I + 4 * 2 ^ w * w + Fintype.card J * w + m ≤ 2 ^ w * (100 + w) ^ c)
    (he : ∀ s j b, k (inp s) (idx j, b) = digits w (f s j) b) :
    packed (U := raw I) F inp f c := by
  let e : B w × slots (word w) → J × slots (word w) := Prod.map idx id
  have h := hk.comp ((BNet.id F _).pull e)
  refine packed.of_net _ h ?_ he
  simp only [Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
  nlinarith only [hc]

theorem packed.unpack {U : Coloring.Format} {inp : S → U.obj}
    (h : packed F inp f c) (idx : J → B w) :
    ∃ k : (U.pins → Bool) → (J × slots (word w)) → Bool,
      BNet F k (2 ^ w * (100 + w) ^ c + 3 * Fintype.card J * w) ∧
      ∀ s j b, k (U.code (inp s)) (j, b) = digits w (f s (idx j)) b := by
  obtain ⟨g, ⟨m, hg, hm⟩, he⟩ := h
  let e : J × slots (word w) → B w × slots (word w) := Prod.map idx id
  have t := BNet.comp hg ((BNet.id F _).pull e)
  refine ⟨_, t.mono ?_, fun s j b => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, card_slots, wd_word, Perm, Format.width_vec,
      Format.width_addr] at hm ⊢
    nlinarith only [hm]
  · simp only [Function.comp_apply, id_eq, Equiv.symm_apply_apply]
    change (Control.decode w).symm (g (inp s) (idx j)) b = _
    rw [he]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector
end

section
/-! # Row sums of small square arrays of channel lengths -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector

open Coloring Install
variable {F S : Type} [Field F] {w R : ℕ} [NeZero R]

abbrev Pair (R : ℕ) := Fin R × Fin R

def index (w : ℕ) (p : Pair R) : B w := Fin.ofNat (2 ^ w) (p.1.val * R + p.2.val)

def atPair (R : ℕ) [NeZero R] (i : B w) : Pair R :=
  finProdFinEquiv.symm (Fin.ofNat (R * R) i.val)

theorem pair_index (hw : R ^ 2 ≤ 2 ^ w) (p : Pair R) : atPair R (index w p) = p := by
  apply finProdFinEquiv.injective
  simp only [atPair, Equiv.apply_symm_apply]
  apply Fin.ext
  have he : p.1.val * R + p.2.val = (finProdFinEquiv p).val := by
    change _ = p.2.val + R * p.1.val
    ring
  change (p.1.val * R + p.2.val) % 2 ^ w % (R * R) = _
  rw [he, Nat.mod_eq_of_lt ((finProdFinEquiv p).isLt.trans_le (by rwa [pow_two] at hw)),
    Nat.mod_eq_of_lt (finProdFinEquiv p).isLt]

def matrix (w : ℕ) (f : S → Fin R → Fin R → ℕ) : Array S w :=
  fun s i => f s (atPair R i).1 (atPair R i).2

theorem matrix_index (hw : R ^ 2 ≤ 2 ^ w) (f : S → Fin R → Fin R → ℕ) (s : S) (u v : Fin R) :
    matrix w f s (Fin.ofNat (2 ^ w) (u.val * R + v.val)) = f s u v := by
  change matrix w f s (index w (u, v)) = _
  rw [matrix, pair_index hw]

abbrev Cell (R w : ℕ) := Pair R × slots (word w)

private def decode (x : Cell R w → Bool) (p : Pair R) := (Control.decode w (fun k => x (p, k))).val

omit [NeZero R] in
private theorem decoded (F : Type) [Field F] (p : Pair R) :
    Register F w (fun x => decode (w := w) x p) (Fintype.card (Cell R w) + 3 * w) := by
  have hp := (BNet.id F (slots (word w))).pull (fun i => (p, i))
  unfold Register
  have he (x : Cell R w → Bool) : digits w (decode x p) = fun i => x (p, i) := by
    unfold digits decode
    rw [show Fin.ofNat (2 ^ w) (Control.decode w (fun k => x (p, k))).val =
      Control.decode w (fun k => x (p, k)) from Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))]
    exact (Control.decode w).symm_apply_apply _
  simp only [he]
  exact hp.mono (by unfold Cell; rw [card_slots, wd_word]; omega)

def prefixWords (x : Cell R w → Bool) (p : Pair R) :=
  ∑ j : Fin R, if j < p.2 then decode x (p.1, j) else 0

theorem prefixWords_net :
    BNet F (fun (x : Cell R w → Bool) (q : Cell R w) => digits w (prefixWords x q.1) q.2)
      (100000 * R ^ 5 * (w + 1)) := by
  let T := Fintype.card (Cell R w)
  have hj (p : Pair R) (j : Fin R) :
      Register F w (fun x : Cell R w → Bool => if j < p.2 then decode x (p.1, j) else 0)
        (T + 16 * w) := by
    by_cases h : j < p.2
    · simp only [if_pos h]
      exact (decoded F _).mono (by omega)
    · simp only [if_neg h]
      exact Register.const _
  have hp (p : Pair R) := Register.sum _ (hj p)
  apply (BNet.collect _ hp).mono
  have ht : Fintype.card (Cell R w) = R ^ 2 * w := by simp [Cell, Pair, pow_two]
  have hr : 1 ≤ R := NeZero.pos R
  have hR : R ^ 2 ≤ R ^ 5 := Nat.pow_le_pow_right hr (by decide)
  have h₁ : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ hr
  have hh : w ≤ R ^ 2 * w := Nat.le_mul_of_pos_left _ h₁
  unfold T
  rw [ht, show Fintype.card (Pair R) = R ^ 2 by simp [Pair, pow_two], Fintype.card_fin]
  calc
    _ ≤ R ^ 5 * w + R ^ 2 * (2 * (R ^ 2 * w) + (2 * R) * (40000 * R ^ 2 * (w + 1))) := by
      gcongr
      · omega
      · nlinarith only [hh, h₁]
    _ ≤ _ := by
      have h : R ^ 4 * w ≤ R ^ 5 * w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr (by decide))
      nlinarith only [h, Nat.zero_le (R ^ 5 * w), Nat.zero_le (R ^ 5)]

omit [NeZero R] in
theorem prefixWords_eq (x : Cell R w → Bool) (g : Pair R → ℕ) (p : Pair R)
    (h : ∀ q k, x (q, k) = digits w (g q) k) (hb : ∀ q, g q < 2 ^ w) :
    prefixWords x p = ∑ j ∈ Finset.Iio p.2, g (p.1, j) := by
  unfold prefixWords decode
  simp only [h, digits, Equiv.apply_symm_apply, Fin.val_ofNat, Nat.mod_eq_of_lt (hb _)]
  rw [← Finset.sum_filter, show Finset.univ.filter (fun j : Fin R => j < p.2) = Finset.Iio p.2 by
    ext; simp]

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector
end

section
/-! # Loading bits into word lanes and checking simultaneous assertions -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed

open Install Coloring
variable {F S I : Type} [Field F] [Fintype I] {w c : ℕ}

private theorem slack (w c : ℕ) :
    2 * (2 ^ w * (100 + w) ^ c) + 35 * (2 ^ w * w) + 1 ≤ 2 ^ w * (100 + w) ^ (c + 2) := by
  let T := 2 ^ w * (100 + w) ^ c
  have hh : 2 ^ w ≤ T := Nat.le_mul_of_pos_right _ (by positivity)
  have ht : 0 < T := by unfold T; positivity
  rw [pow_add, ← mul_assoc (2 ^ w)]
  calc
    _ ≤ 2 * T + 35 * (T * w) + T := by gcongr; omega
    _ = T * (3 + 35 * w) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

theorem named (F : Type) [Field F] (inp : S → I → Bool) (idx : B w → I)
    (hi : Fintype.card I ≤ 2 ^ w * (100 + w) ^ c) :
    packed (U := raw I) F inp (fun s i => (inp s (idx i)).toNat) (c + 2) := by
  let k (x : I → Bool) (i : B w × slots (word w)) := digits w (x (idx i.1)).toNat i.2
  have hd : Depends k 1 := by
    intro i
    refine ⟨{idx i.1}, by simp, fun x y h => ?_⟩
    unfold k
    rw [h _ (Finset.mem_singleton_self _)]
  refine of_net k (hd.bnet F) ?_ (fun _ _ _ => rfl)
  simp only [Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
  rw [show localCost 1 = 34 by decide]
  have := slack w c
  omega

open Classical in
private theorem equal (z : I → Bool) :
    BNet F (fun x => fun _ : Unit => decide (x = z)) (10 * Fintype.card I + 1) := by
  let a := word (Fintype.card I)
  let e : I ≃ slots (word (Fintype.card I)) := Fintype.equivOfCardEq (by simp)
  let r := (bits a).trans (e.symm.arrowCongr (.refl Bool))
  apply BNet.of_layout (a := a) (b := .bit) e (.refl Unit)
  have h := Control.equal_net F a (r.symm z)
  change DNet F a .bit (fun x => decide (r x = z)) _
  simpa only [r.eq_symm_apply, a, wd_word] using h

theorem conjunction {inp : S → I → Bool} {f : Array S w} (hw : 1 ≤ w)
    (h : packed (U := raw I) F inp f c) (hfit : fits f) :
    ∃ b : (I → Bool) → Unit → Bool, BNet F b (2 ^ w * (100 + w) ^ (c + 2)) ∧
      ∀ s, b (inp s) () = decide (∀ i, f s i = 1) := by
  classical
  obtain ⟨k, hk, he⟩ := h.unpack id
  let z (i : B w × slots (word w)) := digits w 1 i.2
  have H := hk.comp (equal (F := F) z)
  refine ⟨_, H.mono ?_, fun s => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
    rw [mul_assoc 3]
    have := slack w c
    omega
  · simp only [Function.comp_apply, decide_eq_decide]
    have hm : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
    change k (inp s) = z ↔ _
    have hv (i j) : k (inp s) (i, j) = digits w (f s i) j := he s i j
    constructor
    · intro h i
      have hd : digits w (f s i) = digits w 1 := funext fun j =>
        (hv i j).symm.trans (congrFun h (i, j))
      have := congrArg Fin.val ((Control.decode w).symm.injective hd)
      simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt (hfit s i), Nat.mod_eq_of_lt hm] using this
    · intro h
      funext ⟨i, j⟩
      rw [hv, h]

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section
/-!
# Static tables indexed by two smaller keys

A worker number and a local record number can jointly index a table
even when the record is used many times. The product of the two key
ranges must fit in the shared array.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
open Coloring

variable {F S : Type} [Field F] {w m n : ℕ} {U : Coloring.Format}
  {inp : S → U.obj} {f g : Array S w} {c d : ℕ}

theorem binary (a : ℕ → ℕ → ℕ) (hw : m * n ≤ 2 ^ w)
    (hf : packed F inp f c) (hg : packed F inp g d)
    (hm : ∀ s i, f s i < m) (hn : ∀ s i, g s i < n) :
    packed F inp (fun s i => a (f s i) (g s i)) (max c d + 32) := by
  have hw' : fits f := fun s i => (hm s i).trans_le
    ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (hn s i))).trans hw)
  have he : fits (fun s i => f s i * n + g s i) := by
    intro s i
    exact (Nat.add_lt_add_left (hn s i) _).trans_le
      (by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ (hm s i)).trans hw)
  have ha := ((hf.unary hw' (·*n)).add hg).unary he (fun x => a (x / n) (x % n))
  convert ha.mono (n := max c d + 32) (by omega) using 1
  funext s i
  have hpos : 0 < n := Nat.zero_lt_of_lt (hn s i)
  rw [mul_comm (f s i), Nat.mul_add_div hpos, Nat.div_eq_of_lt (hn s i), add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (hn s i)]

theorem named_table {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (a : A → B → ℕ) (ha : Fintype.card A * Fintype.card B ≤ 2 ^ w)
    (x : S → Coloring.B w → A) (y : S → Coloring.B w → B)
    (p : A ≃ Fin (Fintype.card A)) (q : B ≃ Fin (Fintype.card B))
    (hp : packed F inp (fun s i => (p (x s i)).val) c)
    (hq : packed F inp (fun s i => (q (y s i)).val) d) :
    packed F inp (fun s i => a (x s i) (y s i)) (max c d + 32) := by
  let _ : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  let _ : NeZero (Fintype.card B) := ⟨Fintype.card_ne_zero⟩
  have h := binary (fun u v => a (p.symm (Fin.ofNat _ u)) (q.symm (Fin.ofNat _ v)))
    ha hp hq (fun _ _ => Fin.isLt _) (fun _ _ => Fin.isLt _)
  have he {m : ℕ} [NeZero m] (i : Fin m) : Fin.ofNat m i.val = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [he, Equiv.symm_apply_apply] using h

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section
/-! # Changing the input and the lane indexing of a packed computation -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
open Coloring
variable {F S T I J : Type} [Field F] [Fintype I] [Fintype J] {w c : ℕ}
  {inp : S → I → Bool} {f : Array S w}

theorem lift (h : packed (U := raw I) F inp f c)
    (inp' : T → J → Bool) (k : T → S) (p : I → J) (hi : Fintype.card J ≤ 2 ^ w)
    (he : ∀ t, inp' t ∘ p = inp (k t)) :
    packed (U := raw J) F inp' (fun t => f (k t)) (c + 2) := by
  have hw : (raw J).width ≤ 2 ^ w * (100 + w) ^ c :=
    hi.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hp := Cheap.project F (f := fun (x : (raw J).obj) => (x ∘ p : (raw I).obj))
    hw h.width p (fun _ _ => rfl)
  obtain ⟨a, ha, hf⟩ := h
  refine ⟨_, (hp.comp ha).mono (by omega), ?_⟩
  intro t i
  change a (inp' t ∘ p) i = _
  rw [he]
  exact hf _ _

/-- Renumber a packed domain by any static function. -/
theorem remap {D : Type} {U : Coloring.Format} {inp : S → U.obj}
    (a : S → B w → D) (idx : D ↪ B w) (ha : packed F inp (fun s j => (idx (a s j)).val) c)
    (fn : D → ℕ) : packed F inp (fun s j => fn (a s j)) (c + 12) := by
  classical
  let g (k : ℕ) := Function.extend idx fn (fun _ => 0) (Fin.ofNat (2 ^ w) k)
  have h := ha.unary (fun _ _ => Fin.isLt _) g
  have he (s : S) (j : B w) : g (idx (a s j)).val = fn (a s j) := by
    unfold g
    rw [show Fin.ofNat (2 ^ w) (idx (a s j)).val = idx (a s j) from
      Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))]
    exact idx.injective.extend_apply _ _ _
  simpa only [he] using h

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section
/-! # Returning named Boolean results from a packed calculation -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
open Coloring Install
variable {F S I J : Type} [Field F] [Fintype I] [Fintype J] {w c : ℕ}
  {inp : S → I → Bool}

private theorem read_flag (hw : 1 ≤ w) :
    ∃ (k : slots (word w)) (t : Bool → Bool), ∀ b : Bool, t (digits w b.toNat k) = b := by
  have hz : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
  have hn : digits w 0 ≠ digits w 1 := by
    intro he
    have := congrArg Fin.val ((Control.decode w).symm.injective he)
    simp only [Fin.val_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hz] at this
    omega
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  exact ⟨i, fun a => decide (a = digits w 1 i), by rintro (_|_) <;> simp [hi]⟩

/-- If the register in each lane represents a bit, any fixed naming
of the requested bits can be used for the output of the circuit. -/
theorem output (hw : 1 ≤ w) (hi : Fintype.card I ≤ 2 ^ w) (hj : Fintype.card J ≤ 2 ^ w)
    (f : S → J → Bool)
    (hf : ∀ ix : B w → J, packed (U := raw I) F inp (fun s j => (f s (ix j)).toNat) c) :
    ∃ t, BNet F t (2 ^ w * (100 + w) ^ (c + 2)) ∧ ∀ s, t (inp s) = f s := by
  classical
  have hsize : 2 ^ w * (100 + w) ^ c + 4 * Fintype.card J * w + 34 * Fintype.card J ≤ 2 ^ w * (100 + w) ^ (c + 2) := by
    have hc : 1 ≤ (100 + w) ^ c := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 2 ^ w * (100 + w) ^ c + 4 * 2 ^ w * w + 34 * 2 ^ w := by gcongr
      _ = 2 ^ w * ((100 + w) ^ c + (4 * w + 34)) := by ring
      _ ≤ 2 ^ w * ((100 + w) ^ c * (1 + (4 * w + 34))) := by
        rw [mul_add ((100 + w) ^ c), mul_one]
        gcongr
        exact Nat.le_mul_of_pos_left _ hc
      _ ≤ _ := by rw [pow_add]; gcongr; nlinarith
  cases isEmpty_or_nonempty J
  · have hd : Depends (fun (_ : I → Bool) (_ : J) => false) 0 :=
      fun _ => ⟨∅, by simp, fun _ _ _ => rfl⟩
    refine ⟨_, (hd.bnet F).mono ?_, fun _ => Subsingleton.elim _ _⟩
    simpa only [Fintype.card_eq_zero, mul_zero, add_zero] using
      hi.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (100 + w) ^ (c + 2)))
  · obtain ⟨idx⟩ : Nonempty (J ↪ B w) := Function.Embedding.nonempty_of_card_le (by simpa using hj)
    obtain ⟨k, t, he⟩ := read_flag hw
    obtain ⟨g, hg, hg'⟩ := (hf (Function.invFun idx)).unpack idx
    let a (x : J × slots (word w) → Bool) (j : J) := t (x (j, k))
    have ha : Depends a 1 := fun j => ⟨{(j, k)}, by simp, fun x y h => congrArg t (h _ (by simp))⟩
    refine ⟨_, (hg.comp (ha.bnet F)).mono ?_, fun s => funext fun j => ?_⟩
    · rw [Fintype.card_prod, card_slots, wd_word]
      rw [show localCost 1 = 34 by decide]
      exact le_trans (le_of_eq (by ring)) hsize
    · have h := hg' s j k
      rw [Function.leftInverse_invFun idx.injective j] at h
      exact (congrArg t h).trans (he _)

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Processor.Skip -/
/-! # Numbering a pair's virtual bits by whole channels -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal
variable {R : ℕ} {E J : Type} {src dst : E → Fin R}

/-- The bits with any one key have identical endpoints. -/
structure Channels (src dst : E → Fin R) (J : Type) where
  width : J → ℕ
  left : J → Fin R
  right : J → Fin R
  label : E ≃ (Σ j, Fin (width j))
  src_eq : ∀ e, src e = left (label e).1
  dst_eq : ∀ e, dst e = right (label e).1

namespace Channels

variable [Fintype E] [Fintype J] [LinearOrder J] (c : Channels src dst J)

def widthAt (u v : Fin R) (j : J) : ℕ :=
  if c.left j = u ∧ c.right j = v ∨ c.left j = v ∧ c.right j = u then c.width j else 0

abbrev Block (u v : Fin R) := Lex (Σ j, Fin (c.widthAt u v j))

private def send {u v : Fin R} (i : Links.Between src dst u v) : c.Block u v :=
  ⟨(c.label i).1, ⟨(c.label i).2.val, by
    have h := i.property
    rw [c.src_eq, c.dst_eq] at h
    rw [widthAt, if_pos h]
    exact (c.label i).2.isLt⟩⟩

omit [Fintype J] [LinearOrder J] in
private theorem sigma_eq {w : J → ℕ} {x y : (Σ j, Fin (w j))}
    (hf : x.1 = y.1) (hs : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨i, v⟩
  rcases y with ⟨j, u⟩
  change i = j at hf
  subst j
  rw [show v = u from Fin.ext hs]

private def blockEquiv (u v : Fin R) : Links.Between src dst u v ≃ c.Block u v :=
  Equiv.ofBijective (c.send (u := u) (v := v)) ⟨by
    intro x y h
    apply Subtype.ext
    apply c.label.injective
    have ha := congrArg Sigma.fst h
    have hb := congrArg (fun z => z.2.val) h
    exact sigma_eq ha hb, by
    intro t
    let j := t.1
    have hl : t.2.val < c.widthAt u v j := t.2.isLt
    unfold widthAt at hl
    split at hl
    · rename_i h
      let e := c.label.symm ⟨j, ⟨t.2.val, hl⟩⟩
      have he : c.label e = ⟨j, ⟨t.2.val, hl⟩⟩ := c.label.apply_symm_apply _
      have hp : src e = u ∧ dst e = v ∨ src e = v ∧ dst e = u := by
        rw [c.src_eq, c.dst_eq, he]
        exact h
      have ha := congrArg Sigma.fst he
      have hb := congrArg (fun z => z.2.val) he
      exact ⟨⟨e, hp⟩, sigma_eq ha hb⟩
    · omega⟩

theorem count (u v : Fin R) : Links.count src dst u v = ∑ j, c.widthAt u v j := by
  rw [Links.count, Fintype.card_congr (c.blockEquiv u v)]
  simp [Block]

def serial : Links.Numbering src dst :=
  fun u v => (Fintype.orderIsoFinOfCardEq (c.Block u v)
    (Fintype.card_congr (c.blockEquiv u v).symm)).toEquiv.trans (c.blockEquiv u v).symm

theorem serial_value {u v : Fin R} (x : Links.Between src dst u v) :
    ((c.serial u v).symm x).val =
      start (c.widthAt u v) (c.label x).1 + (c.label x).2.val :=
  serial_rank _ _ (c.blockEquiv u v x)

end Channels
end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-! # Arithmetic form of the physical address at either end of a link -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

variable {R N : ℕ}

def skip (q : Fin R → Fin R → ℕ) (u v : Fin R) := ∑ j ∈ Finset.Iio v, (q u j / R + 1)

/-- The parity bit identifies the endpoint and the position modulo
the processor count identifies the relay. -/
def wireAddress (R N u k base : ℕ) :=
  2 * base + 2 * (k / R) + (if u < k % R then 0 else 1) + (N / (4 * R)) * ((u + k % R) % R)

variable {q : Fin R → Fin R → ℕ} (hs : ∀ u v, q u v = q v u)
  (hq : ∀ u, ∑ v, q u v ≤ N / 64) (hn : 64 * R ^ 2 ≤ N)

theorem address_leg (l : Leg q) :
    (address (slot hs hq hn l)).val =
      wireAddress R N l.2.val.val l.1.2.val (skip q l.2.val (other l)) := by
  have he : (link l).val.1 + (link l).val.2 = l.2.val + via l.1 := by
    unfold link
    split
    · rfl
    · exact add_comm _ _
  change position l + N / (4 * R) * ((link l).val.1 + (link l).val.2).val = _
  rw [he]
  unfold position wireAddress
  rw [Nat.mul_add]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
open Coloring Diagonal.Links

variable {F S : Type} [Field F] {w : ℕ} {U : Coloring.Format}
  {inp : S → U.obj} {u k b : Array S w} {R N c : ℕ}

theorem wire_address (hR : 0 < R) (hR' : 2 * R ≤ 2 ^ w)
    (hu : packed F inp u c) (hk : packed F inp k c) (hb : packed F inp b c)
    (hu' : ∀ s i, u s i < R) (hk' : fits k) (hb' : fits b) :
    packed F inp (fun s i => wireAddress R N (u s i) (k s i) (b s i)) (c + 64) := by
  let via (s : S) (i : B w) := k s i % R
  have hv' : fits via := by intro s i; have := Nat.mod_lt (k s i) hR; unfold via; omega
  have hu'' : fits u := by intro s i; have := hu' s i; omega
  have hplus : fits (fun s i => u s i + via s i) := by
    intro s i
    have := hu' s i
    have := Nat.mod_lt (k s i) hR
    change u s i + k s i % R < _
    omega
  have hv := hk.unary hk' (fun t => t % R)
  have hh := ((hu.add hv).unary hplus (fun x => (N / (4 * R)) * (x % R)))
  have ix := (hb.unary hb' (2*·)).add (hk.unary hk' (fun x => 2 * (x / R)))
  have bit := hu.select hv (const F inp (fun _ => 0) hu.width) (const F inp (fun _ => 1) hu.width)
    hu'' hv'
  exact ((ix.add bit).add hh).mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section
/-!
# Inverting the physical link schedule

Parity recovers the sending endpoint. Prefix intervals identify its
partner. The quotient inside the interval and the relay identify the
virtual bit. Unused positions, including holes at interval boundaries,
are rejected by the final index check.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

open Finset
variable {R N : ℕ} (q : Fin R → Fin R → ℕ)

theorem skip_step (u : Fin R) {a b : Fin R} (hab : a < b) :
    skip q u a + (q u a / R + 1) ≤ skip q u b := by
  have h : insert a (Iio a) ⊆ Iio b := by
    intro c hc
    simp only [mem_insert, mem_Iio] at hc ⊢
    omega
  have hh := sum_le_sum_of_subset (f := fun c => q u c / R + 1) h
  rw [sum_insert (by simp)] at hh
  exact (Nat.add_comm ..).le.trans hh

private theorem candidates (a : Fin R) (i : ℕ) :
    (univ.filter (fun b => skip q a b ≤ i)).Nonempty := by
  let b : Fin R := ⟨0, a.pos⟩
  have hb : Iio b = ∅ := by ext t; simp [b, Fin.lt_def]
  exact ⟨b, mem_filter.mpr ⟨mem_univ _, by simp [skip, hb]⟩⟩

def partner (a : Fin R) (i : ℕ) : Fin R :=
  (univ.filter (fun b => skip q a b ≤ i)).max' (candidates q a i)

theorem partner_spec (a : Fin R) (i : ℕ) :
    skip q a (partner q a i) ≤ i ∧ ∀ b, skip q a b ≤ i → b ≤ partner q a i :=
  ⟨(mem_filter.mp (max'_mem _ (candidates q a i))).2,
    fun b h => le_max' _ b (mem_filter.mpr ⟨mem_univ _, h⟩)⟩

theorem le_partner (a b : Fin R) (i : ℕ) : b ≤ partner q a i ↔ skip q a b ≤ i := by
  obtain ⟨hi, h⟩ := partner_spec q a i
  refine ⟨fun hb => ?_, h b⟩
  rcases hb.eq_or_lt with rfl | hb
  · exact hi
  · exact (Nat.le_add_right ..).trans ((skip_step q a hb).trans hi)

private theorem partner_at (a b : Fin R) (k : ℕ) (hk : k < q a b) :
    partner q a (skip q a b + k / R) = b := by
  obtain ⟨hi, h⟩ := partner_spec q a (skip q a b + k / R)
  apply le_antisymm _ (h b (Nat.le_add_right ..))
  by_contra! h'
  have := skip_step q a h'
  have := Nat.div_le_div_right (c := R) hk.le
  omega

def sender (p : Slot R N) : Fin R :=
  if p.2.val % 2 = 0 then p.1.val.1 else p.1.val.2

def relay (p : Slot R N) : Fin R :=
  if p.2.val % 2 = 0 then p.1.val.2 else p.1.val.1

def mate (p : Slot R N) : Fin R := partner q (sender p) (p.2.val / 2)

def index (p : Slot R N) : ℕ :=
  R * (p.2.val / 2 - skip q (sender p) (mate q p)) + (relay p).val

def active (p : Slot R N) : Prop :=
  sender p ≠ mate q p ∧ index q p < q (sender p) (mate q p)

variable {q} (hs : ∀ u v, q u v = q v u) (hq : ∀ u, ∑ v, q u v ≤ N / 64)
  (hn : 64 * R ^ 2 ≤ N)

include hs in
private theorem key (l : Leg q) : l.2.val ≠ other l ∧ l.1.2.val < q l.2.val (other l) := by
  have hp := l.1.1.property
  unfold other
  split
  · rename_i he
    rw [he]
    exact ⟨hp.ne, l.1.2.isLt⟩
  · rename_i he
    rw [l.2.property.1.resolve_left he]
    exact ⟨hp.ne', l.1.2.isLt.trans_eq (hs _ _)⟩

theorem read_slot (l : Leg q) :
    let p := slot hs hq hn l
    sender p = l.2.val ∧ relay p = via l.1 ∧ mate q p = other l ∧ index q p = l.1.2.val := by
  intro p
  have hpair : sender p = l.2.val ∧ relay p = via l.1 := by
    unfold sender relay p slot link position
    split <;> simp_all
  have hp : p.2.val / 2 = skip q l.2.val (other l) + l.1.2.val / R := by
    change (2 * (skip q l.2.val (other l) + l.1.2.val / R) + _) / 2 = _
    split <;> omega
  have hm : mate q p = other l := by
    rw [mate, hpair.1, hp, partner_at q _ _ _ (key hs l).2]
  refine ⟨hpair.1, hpair.2, hm, ?_⟩
  rw [index, hpair.1, hpair.2, hm, hp, Nat.add_sub_cancel_left]
  exact (Nat.add_comm ..).trans (Nat.mod_add_div ..)

private theorem sender_ne (p : Slot R N) : sender p ≠ relay p := by
  unfold sender relay
  split <;> have := p.1.property <;> omega

theorem mod_index (p : Slot R N) : index q p % R = (relay p).val := by
  simp [index, Nat.add_mod, Nat.mod_eq_of_lt (relay p).isLt]

private theorem slot_ext {p t : Slot R N} (ha : sender p = sender t) (hb : relay p = relay t)
    (hm : mate q p = mate q t) (hi : index q p = index q t) : p = t := by
  have hv (z : Slot R N) : skip q (sender z) (mate q z) ≤ z.2.val / 2 :=
    (partner_spec q _ _).1
  have hd := hv p
  have he := hv t
  rw [index, index, ha, hb, hm] at hi
  rw [ha, hm] at hd
  have hhalf := Nat.eq_of_mul_eq_mul_left (sender p).pos (Nat.add_right_cancel hi)
  have hp := p.1.property
  have ht := t.1.property
  unfold sender at ha
  unfold relay at hb
  split_ifs at ha hb <;> exact Prod.ext (Subtype.ext (Prod.ext (by omega) (by omega))) (by omega)

include hs in
private theorem make_leg (a b : Fin R) (k : ℕ)
    (hne : a ≠ b) (hk : k < q a b) (hv : a.val ≠ k % R) :
    ∃ l : Leg q, l.2.val = a ∧ other l = b ∧ l.1.2.val = k := by
  have hh (v : Virtual q) (he : v.2.val = k) : a ≠ via v := by
    intro h
    apply hv
    exact (congrArg Fin.val h).trans (congrArg (· % R) he)
  rcases lt_or_gt_of_ne hne with h | h
  · let v : Virtual q := ⟨⟨(a, b), h⟩, ⟨k, hk⟩⟩
    let l : Leg q := ⟨v, a, .inl rfl, hh v rfl⟩
    exact ⟨l, rfl, by simp [l, v, other], rfl⟩
  · let v : Virtual q := ⟨⟨(b, a), h⟩, ⟨k, hk.trans_eq (hs a b)⟩⟩
    let l : Leg q := ⟨v, a, .inr rfl, hh v rfl⟩
    exact ⟨l, rfl, by simp [l, v, other, hne], rfl⟩

/-- An arithmetic decoder recognizes exactly the occupied slots. -/
theorem active_iff (p : Slot R N) : active q p ↔ p ∈ Set.range (slot hs hq hn) := by
  constructor
  · intro h
    have hv : (sender p).val ≠ index q p % R := by
      rw [mod_index]
      exact fun h => sender_ne p (Fin.ext h)
    obtain ⟨l, ha, hb, hk⟩ := make_leg hs _ _ _ h.1 h.2 hv
    obtain ⟨h₁, h₂, h₃, h₄⟩ := read_slot hs hq hn l
    refine ⟨l, slot_ext (h₁.trans ha) ?_ (h₃.trans hb) (h₄.trans hk)⟩
    rw [h₂]
    exact Fin.ext ((congrArg (· % R) hk).trans (mod_index p))
  · rintro ⟨l, rfl⟩
    obtain ⟨h₁, _, h₃, h₄⟩ := read_slot hs hq hn l
    rw [active, h₁, h₃, h₄]
    exact key hs l

private theorem legs {l k : Leg q} (hl : l.1 = k.1) :
    l = k ∨ other l = k.2.val ∧ other k = l.2.val := by
  rcases l with ⟨v, a, ha, ha'⟩
  rcases k with ⟨w, b, hb, hb'⟩
  change v = w at hl
  subst w
  by_cases he : a = b
  · left; subst b; rfl
  · right
    unfold other
    dsimp only
    grind

private theorem opposite_leg (l : Leg q) (h : other l ≠ via l.1) :
    ∃ k : Leg q, k.1 = l.1 ∧ k.2.val = other l ∧ other k = l.2.val := by
  have he : other l = l.1.1.val.1 ∨ other l = l.1.1.val.2 := by
    unfold other
    split <;> simp
  let k : Leg q := ⟨l.1, other l, he, h⟩
  rcases legs (l := l) (k := k) rfl with hh | hh
  · have hh' : l.2.val = other l := congrArg (fun z : Leg q => z.2.val) hh
    have := l.2.property.1
    have := l.1.1.property
    unfold other at hh'
    grind
  · exact ⟨k, rfl, rfl, hh.2⟩

/-- At a relay the peer leg has the same bit index and reversed endpoints. -/
def peer (q : Fin R → Fin R → ℕ) (p : Slot R N) :=
  wireAddress R N (mate q p).val (index q p) (skip q (mate q p) (sender p))

private theorem peer_leg {l k : Leg q} (hv : l.1 = k.1)
    (ha : other l = k.2.val) (hb : other k = l.2.val) :
    peer q (slot hs hq hn l) = (address (slot hs hq hn k)).val := by
  obtain ⟨h₁, _, h₃, h₄⟩ := read_slot hs hq hn l
  have hi := congrArg (fun b : Virtual q => b.2.val) hv
  rw [peer, h₁, h₃, h₄, ha, ← hb, hi, address_leg]

/-- The tape may be extended arbitrarily outside its valid addresses.
Only an active relay with a second leg reads the peer address. -/
def relayCheck (q : Fin R → Fin R → ℕ) (u : Fin R) (t : ℕ → Bool) (p : Slot R N) : Prop :=
  (¬active q p → u = p.1.val.1 → t (address p).val = false) ∧
  (active q p → relay p = u → mate q p ≠ u → t (address p).val = t (peer q p))

theorem valid_iff_check (u : Fin R) (t : ℕ → Bool) :
    valid hs hq hn u (fun i => t i.val) ↔ ∀ p : Slot R N, sees u p.1 → relayCheck q u t p := by
  constructor
  · intro h p _
    constructor
    · intro he hu
      exact h.2 p (fun hp => he ((active_iff hs hq hn p).mpr hp)) hu
    · intro ha hr hm
      obtain ⟨l, rfl⟩ := (active_iff hs hq hn p).mp ha
      obtain ⟨_, hv, he, _⟩ := read_slot hs hq hn l
      rw [hv] at hr
      rw [he, ← hr] at hm
      obtain ⟨k, hk, h₁, h₂⟩ := opposite_leg l hm
      rw [peer_leg hs hq hn hk.symm h₁.symm h₂]
      exact h.1 l k hk.symm hr
  · intro h
    constructor
    · intro l k hv hu
      rcases legs hv with rfl | ⟨ha, hb⟩
      · rfl
      · let p := slot hs hq hn l
        have hh := (h p ((incident l u).mpr (.inr hu.symm))).2
        have he := read_slot hs hq hn l
        have hm : mate q p ≠ u := by rw [he.2.2.1, ha, ← hu, hv]; exact k.2.property.2
        have ht := hh ((active_iff hs hq hn p).mpr ⟨l, rfl⟩) (he.2.1.trans hu) hm
        rwa [peer_leg hs hq hn hv ha hb] at ht
    · intro p hp hu
      exact (h p (.inl hu)).1 (fun h => hp ((active_iff hs hq hn p).mp h)) hu

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Links
end

section
/-! # Batched binary search on prefix intervals -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed

open Coloring Diagonal.Links
variable {F S : Type} [Field F] {w R : ℕ} {U : Coloring.Format} {inp : S → U.obj}

private def state (inp : S → U.obj) (x : Array S w) (s : S) : (U.pair (Perm w)).obj :=
  (inp s, fun i => Fin.ofNat (2 ^ w) (x s i))

/-- Each step gets the unchanged input and the current vector. Track
actual gate counts to avoid raising the cost exponent at every step. -/
private theorem evolve (z : ℕ → Array S w) {c : ℕ} (init : packed F inp (z 0) c)
    (next : ∀ k < w, packed F (state inp (z k)) (z (k + 1)) c) :
    packed F inp (z w) (c + 2) := by
  let T := 2 ^ w * (100 + w) ^ c
  have hi := init.width
  have run (k : ℕ) (hk : k ≤ w) : ∃ g m, Circuit F U (Perm w) g m ∧
      U.width + (Perm w).width + m ≤ (1 + 7 * k) * T ∧
      ∀ s i, g (inp s) i = Fin.ofNat (2 ^ w) (z k s i) := by
    induction k with
    | zero =>
      obtain ⟨g, ⟨m, hg, hm⟩, he⟩ := init
      exact ⟨g, m, hg, by simpa [T] using hm, he⟩
    | succ k ih =>
      obtain ⟨g, m, hg, hm, he⟩ := ih (by omega)
      obtain ⟨f, ⟨n, hf, hn⟩, he'⟩ := next k (by omega)
      refine ⟨_, _, ((Circuit.id F U).pair hg).comp hf, ?_, ?_⟩
      · rw [show (1 + 7 * (k + 1)) * T = (1 + 7 * k) * T + 7 * T by ring]
        omega
      · intro s i
        change f (inp s, g (inp s)) i = _
        rw [funext (he s)]
        exact he' s i
  obtain ⟨g, m, hg, hm, he⟩ := run w le_rfl
  refine ⟨g, ⟨m, hg, hm.trans ?_⟩, he⟩
  rw [mul_comm (1 + 7 * w), pow_add, ← mul_assoc (2 ^ w)]
  apply Nat.mul_le_mul_left
  nlinarith

private theorem state_width {c : ℕ} (hi : U.width ≤ 2 ^ w * (100 + w) ^ c) :
    (U.pair (Perm w)).width ≤ 2 ^ w * (100 + w) ^ (c + 2) := by
  rw [Coloring.Format.width_pair, Coloring.Format.width_vec, Coloring.Format.width_addr]
  have hp : 1 ≤ (100 + w) ^ c := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 2 ^ w * ((100 + w) ^ c + w) := by rw [mul_add]; omega
    _ ≤ _ := by
      rw [pow_add]
      apply Nat.mul_le_mul_left
      have he := Nat.mul_le_mul_right w hp
      have hh := Nat.mul_le_mul_left ((100 + w) ^ c) (show 1 + w ≤ (100 + w) ^ 2 by nlinarith)
      rw [mul_add] at hh
      omega

private theorem old {x y : Array S w} {c : ℕ} (hf : packed F inp x c) :
    packed F (state inp y) x (c + 5) := by
  have hp := (Cheap.id F (state_width hf.width)).fst
  obtain ⟨g, hg, he⟩ := hf
  exact ⟨_, (hp.comp hg).mono (by omega), he⟩

private theorem current (x : Array S w) {c : ℕ} (hi : U.width ≤ 2 ^ w * (100 + w) ^ c) :
    packed F (state inp x) x (c + 5) :=
  ⟨_, (Cheap.id F (state_width hi)).snd.mono (by omega), fun _ _ => rfl⟩

variable [NeZero R] {a b : S → B w → Fin R} {q : S → Fin R → Fin R → ℕ} {c : ℕ}

theorem entry (hw : R ^ 2 ≤ 2 ^ w) (hq : packed F inp (matrix w q) c)
    (ha : packed F inp (fun s i => (a s i).val) c)
    (hb : packed F inp (fun s i => (b s i).val) c) :
    packed F inp (fun s i => q s (a s i) (b s i)) (c + 30) := by
  have hf : fits (fun s i => (a s i).val) :=
    fun s i => (a s i).isLt.trans_le ((Nat.le_pow (by decide : 0 < 2)).trans hw)
  have h := (hq.lookup ((ha.unary hf (· * R)).add hb)).mono (n := c + 30) (by omega)
  simpa only [matrix_index hw] using h

private def approx (w p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let y := approx w p k + 2 ^ (w - (k + 1))
    if y ≤ p then y else approx w p k

private theorem approx_le (w p k : ℕ) : approx w p k ≤ p := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => simp only [approx]; split <;> assumption

private theorem approx_eq {w p : ℕ} (hp : p < 2 ^ w) : approx w p w = p := by
  have up (k : ℕ) (hk : k ≤ w) : p < approx w p k + 2 ^ (w - k) := by
    induction k with
    | zero => simpa [approx] using hp
    | succ k ih =>
      have h := ih (by omega)
      rw [show w - k = (w - (k + 1)) + 1 by omega, pow_succ] at h
      simp only [approx]
      split <;> omega
  have := up w le_rfl
  have := approx_le w p w
  simp only [Nat.sub_self, pow_zero] at *
  omega

/-- Find the last prefix offset not exceeding each query. The circuit
tests one candidate per lane per bit of the partner index. -/
theorem search {j : Array S w} (hw : R ^ 2 ≤ 2 ^ w)
    (hskip : packed F inp (matrix w (fun s => skip (q s))) c)
    (ha : packed F inp (fun s i => (a s i).val) c) (hj : packed F inp j c)
    (hb : ∀ s u v, skip (q s) u v < 2 ^ w) (hfit : fits j) :
    packed F inp (fun s i => (partner (q s) (a s i) (j s i)).val) (c + 64) := by
  let p s i := partner (q s) (a s i) (j s i)
  have hR : R ≤ 2 ^ w := (Nat.le_pow (by decide : 0 < 2)).trans hw
  let z (k : ℕ) (s : S) (i : B w) := approx w (p s i).val k
  have hz k s i : z k s i < R := (approx_le ..).trans_lt (p s i).isLt
  have init : packed F inp (z 0) (c + 62) :=
    (const F inp (fun _ => 0) ha.width).mono (by omega)
  have next (k : ℕ) (_ : k < w) : packed F (state inp (z k)) (z (k + 1)) (c + 62) := by
    let f x := if x + 2 ^ (w - (k + 1)) < R then x + 2 ^ (w - (k + 1)) else x
    let b (s : S) (i : B w) : Fin R := ⟨f (z k s i), by
      unfold f
      split
      · assumption
      · exact hz k _ _⟩
    have hcur := current (inp := inp) (F := F) (z k) ha.width
    have hc : packed F (state inp (z k)) (fun s i => (b s i).val) (c + 17) :=
      hcur.unary (fun s i => (hz k s i).trans_le hR) f
    have hcost := entry hw ((old hskip).mono (by omega)) ((old ha).mono (by omega)) hc
    have hnew := (old hj).select hcost hcur hc hfit (fun s i => hb s _ _)
    convert hnew.mono (n := c + 62) (by omega) using 1
    funext s i
    have hi := le_partner (q s) (a s i) (b s i) (j s i)
    change (b s i).val ≤ (p s i).val ↔ _ at hi
    have hp := (p s i).isLt
    change (if z k s i + 2 ^ (w - (k + 1)) ≤ (p s i).val then z k s i + 2 ^ (w - (k + 1))
      else z k s i) = _
    have he : (b s i).val = f (z k s i) := rfl
    unfold f at he
    split_ifs at he ⊢ <;> omega
  have he : z w = (fun s i => (p s i).val) :=
    funext fun s => funext fun i => approx_eq ((p s i).isLt.trans_le hR)
  have h := evolve z init next
  rwa [he] at h

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section
/-! # Reading a link when a worker is itself the intermediate processor -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Links
variable {R N : ℕ} {q : Fin R → Fin R → ℕ}

def endAddress (R N u a b k x y : ℕ) :=
  let left := wireAddress R N a k x
  let right := wireAddress R N b k y
  if u = k % R then (if u = a then right else left) else (if u = a then left else right)

theorem endpoint_address (hs : ∀ u v, q u v = q v u)
    (hq : ∀ u, ∑ v, q u v ≤ N / 64) (hn : 64 * R ^ 2 ≤ N)
    (z : Virtual q) (u : Fin R) (hu : sees u z.1) :
    let a := z.1.val.1
    let b := z.1.val.2
    (address (slot hs hq hn (endpointLeg z u hu))).val =
      endAddress R N u.val a.val b.val z.2.val (skip q a b) (skip q b a) := by
  intro a b
  rw [address_leg]
  have hv (u : Fin R) : u.val = z.2.val % R ↔ u = via z := ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  unfold endAddress
  simp only [hv, ← Fin.ext_iff]
  have hne : z.1.val.2 ≠ z.1.val.1 := z.1.property.ne'
  unfold endpointLeg
  by_cases h : u = via z
  · rw [dif_neg (not_ne_iff.mpr h), if_pos h]
    rcases hu with rfl | rfl
    · rw [dif_pos rfl]; simp [other, a, b, hne]
    · rw [dif_neg hne]; simp [other, a, b, hne]
  · rw [dif_pos h, if_neg h]
    rcases hu with rfl | rfl
    · simp [other, a, b]
    · simp [other, a, b, hne]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
open Coloring Diagonal.Links
variable {F S : Type} [Field F] {w : ℕ} {U : Coloring.Format}
  {inp : S → U.obj} {f g u a b k x y : Array S w} {R N c d e t : ℕ}

theorem choose_eq (hf : packed F inp f c) (hg : packed F inp g d)
    (hx : packed F inp x e) (hy : packed F inp y t) (hf' : fits f) (hg' : fits g) :
    packed F inp (fun s i => if f s i = g s i then x s i else y s i)
      (max (max c d) (max e t) + 24) := by
  have h := hf.select hg hy (hg.select hf hy hx hg' hf') hf' hg'
  convert h.mono (n := max (max c d) (max e t) + 24) (by omega) using 1
  funext s i
  split_ifs <;> omega

theorem end_address (hR : 0 < R) (hR' : 2 * R ≤ 2 ^ w)
    (hu : packed F inp u c) (ha : packed F inp a c) (hb : packed F inp b c)
    (hk : packed F inp k c) (hx : packed F inp x c) (hy : packed F inp y c)
    (hu' : fits u) (ha' : ∀ s i, a s i < R) (hb' : ∀ s i, b s i < R)
    (hk' : fits k) (hx' : fits x) (hy' : fits y) :
    packed F inp (fun s i => endAddress R N (u s i) (a s i) (b s i) (k s i) (x s i) (y s i))
      (c + 128) := by
  have ha'' : fits a := by intro s i; have := ha' s i; omega
  have hm := hk.unary hk' (· % R)
  have hm' : fits (fun s i => k s i % R) := by
    intro s i
    exact (Nat.mod_lt _ hR).trans_le (by omega)
  have hl := wire_address (N := N) hR hR' ha hk hx ha' hk' hx'
  have hr := wire_address (N := N) hR hR' hb hk hy hb' hk' hy'
  exact (hu.choose_eq hm (hu.choose_eq ha hr hl hu' ha'') (hu.choose_eq ha hl hr hu' ha'')
    hu' hm').mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

section
/-! # Simultaneous decoding of occupied positions on physical links -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

variable {R N : ℕ} {q : Fin R → Fin R → ℕ}

theorem skip_lt_of_load (hq : ∀ u, ∑ v, q u v ≤ N / 64) (hn : 64 * R ^ 2 ≤ N) (u v : Fin R) :
    skip q u v < N := by
  calc
    _ ≤ ∑ z, (q u z / R + 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ z, (q u z + 1) := Finset.sum_le_sum (fun z _ => Nat.add_le_add_right (Nat.div_le_self ..) 1)
    _ ≤ N / 64 + R := by simp [Finset.sum_add_distrib, hq]
    _ < N := by have := u.pos; have := Nat.le_pow (a := R) (by decide : 0 < 2); omega

theorem index_lt_of_size (p : Slot R N) : index q p < N := by
  have h := (Nat.mul_le_mul_left R p.2.isLt).trans (show R * (N / (4 * R)) ≤ N / 4 by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _)
  have h' := Nat.mul_le_mul_left R
    (show p.2.val / 2 - skip q (sender p) (mate q p) ≤ p.2.val by omega)
  rw [Nat.mul_succ] at h
  unfold index
  omega

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed

open Coloring Diagonal.Links
variable {F S : Type} [Field F] {w R N c : ℕ} {U : Coloring.Format} {inp : S → U.obj}

/-- Subtract ordered operands by modular addition. -/
theorem sub {f g : Array S w} {m n : ℕ}
    (hf : packed F inp f m) (hg : packed F inp g n) (hfit : fits g)
    (hle : ∀ s i, g s i ≤ f s i) :
    packed F inp (fun s i => f s i - g s i) (max m n + 20) := by
  obtain ⟨a, ha, he⟩ := hf.add (hg.unary hfit (fun k => 2 ^ w - k))
  refine ⟨a, ha.mono (by omega), fun s i => ?_⟩
  rw [he]
  apply Fin.ext
  change (f s i + (2 ^ w - g s i)) % 2 ^ w = (f s i - g s i) % 2 ^ w
  have := hle s i
  have := hfit s i
  rw [show f s i + (2 ^ w - g s i) = f s i - g s i + 2 ^ w by omega, Nat.add_mod_right]

variable [NeZero R] {q : S → Fin R → Fin R → ℕ} {p : S → B w → Slot R N}

/-- Compute the partner, index, length and peer address for each lane.
A peer address is used only when the partner leg exists. -/
theorem decode_slot (hn : 64 * R ^ 2 ≤ N) (hw : N ≤ 2 ^ w)
    (hq : ∀ s u, ∑ v, q s u v ≤ N / 64)
    (hcount : packed F inp (matrix w q) c)
    (hskip : packed F inp (matrix w (fun s => skip (q s))) c)
    (ha : packed F inp (fun s i => (sender (p s i)).val) c)
    (hb : packed F inp (fun s i => (relay (p s i)).val) c)
    (hj : packed F inp (fun s i => (p s i).2.val / 2) c) :
    packed F inp (fun s i => (mate (q s) (p s i)).val) (c + 200) ∧
    packed F inp (fun s i => Diagonal.Links.index (q s) (p s i)) (c + 200) ∧
    packed F inp (fun s i => q s (sender (p s i)) (mate (q s) (p s i))) (c + 200) ∧
    packed F inp (fun s i => peer (q s) (p s i)) (c + 200) := by
  have hr : R ^ 2 ≤ 2 ^ w := by omega
  have hr' : 2 * R ≤ 2 ^ w := by have he : R ≤ R ^ 2 := Nat.le_pow (by decide); omega
  have hfit (s) (u v : Fin R) : skip (q s) u v < 2 ^ w := (skip_lt_of_load (hq s) hn u v).trans_le hw
  have hj' : fits (fun s i => (p s i).2.val / 2) := by
    intro s i
    have := (p s i).2.isLt
    have := Nat.div_le_self N (4 * R)
    dsimp
    omega
  let b s i := mate (q s) (p s i)
  let a s i := sender (p s i)
  have hm : packed F inp (fun s i => (b s i).val) (c + 64) := search hr hskip ha hj hfit hj'
  have askip := hskip.mono (n := c + 64) (by omega)
  have asrc := ha.mono (n := c + 64) (by omega)
  have hl := entry hr askip asrc hm
  have hrgt := entry hr askip hm asrc
  have hc := entry hr (hcount.mono (by omega)) asrc hm
  have hk := hj.sub hl (fun s i => hfit s _ _) (fun s i => (partner_spec _ _ _).1)
  have hk' : fits (fun s i => (p s i).2.val / 2 - skip (q s) (a s i) (b s i)) :=
    fun s i => (Nat.sub_le ..).trans_lt (hj' s i)
  have hidx : packed F inp (fun s i => Diagonal.Links.index (q s) (p s i)) (c + 136) :=
    ((hk.unary hk' (R * ·)).add hb).mono (by omega)
  exact ⟨hm.mono (by omega), hidx.mono (by omega), hc.mono (by omega),
    wire_address (NeZero.pos R) hr' (hm.mono (by omega)) hidx (hrgt.mono (by omega))
      (fun s i => (b s i).isLt) (fun s i => (index_lt_of_size _).trans_le hw) (fun s i => hfit s _ _)⟩

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

/-! # Enumerating the incident links of one processor in parallel -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed

open Coloring Diagonal.Links

variable {F S : Type} [Field F] {w R N c : ℕ} {U : Coloring.Format} {inp : S → U.obj}

/-- Repeated lanes are harmless in a conjunction. Assign the diagonal
of the processor-pair matrix to any existing link at the processor. -/
private def fan (hr : 2 ≤ R) (u v : Fin R) : Link R :=
  if h : u < v then ⟨(u, v), h⟩ else if h : v < u then ⟨(v, u), h⟩
  else if h : u.val = 0 then ⟨(u, ⟨1, by omega⟩), by change u.val < 1; omega⟩
  else ⟨(⟨0, by omega⟩, u), by change 0 < u.val; omega⟩

private theorem fan_sees (hr : 2 ≤ R) (u v : Fin R) : sees u (fan hr u v) := by
  unfold fan
  split_ifs <;> simp [sees]

private theorem fan_covers (hr : 2 ≤ R) (u : Fin R) (p : Link R) (hu : sees u p) :
    ∃ v, fan hr u v = p := by
  rcases hu with rfl|rfl
  · exact ⟨p.val.2, by simp [fan, p.property]⟩
  · exact ⟨p.val.1, by simp [fan, p.property, p.property.not_gt]⟩

private theorem exists_lanes (hr : 2 ≤ R) (hn : 64 * R ^ 2 ≤ N) (hw : N ≤ 2 ^ w) :
    ∃ f : B w → Fin R × Fin (N / (4 * R)), Function.Surjective f := by
  have hc : R * (N / (4 * R)) ≤ 2 ^ w := by
    rw [← Nat.div_div_eq_div_mul]
    exact (Nat.mul_div_le ..).trans ((Nat.div_le_self ..).trans hw)
  have h : 0 < N / (4 * R) := Nat.div_pos (by nlinarith) (by omega)
  let _ : NeZero (R * (N / (4 * R))) := ⟨by positivity⟩
  refine ⟨fun i => finProdFinEquiv.symm (Fin.ofNat _ i.val), fun p => ?_⟩
  refine ⟨Fin.castLE hc (finProdFinEquiv p), ?_⟩
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (Nat.mod_eq_of_lt (finProdFinEquiv p).isLt)

/-- The fixed lane index specifies a peer and a byte. A small matrix
indexed by the worker and peer supplies link-specific metadata. -/
theorem relay_lanes [NeZero R] {u : S → Fin R} (hr : 2 ≤ R)
    (hn : 64 * R ^ 2 ≤ N) (hw : N ≤ 2 ^ w) (hu : packed F inp (fun s (_ : B w) => (u s).val) c) :
    ∃ p : S → B w → Slot R N,
      (∀ s i, sees (u s) (p s i).1) ∧ (∀ s t, sees (u s) t.1 → ∃ i, p s i = t) ∧
      packed F inp (fun s i => (sender (p s i)).val) (c + 64) ∧
      packed F inp (fun s i => (relay (p s i)).val) (c + 64) ∧
      packed F inp (fun s i => (p s i).2.val / 2) (c + 64) ∧
      packed F inp (fun s i => (p s i).1.val.1.val) (c + 64) ∧
      packed F inp (fun s i => (address (p s i)).val) (c + 64) := by
  obtain ⟨f, hf⟩ := exists_lanes hr hn hw
  let p (s : S) (i : B w) : Slot R N := (fan hr (u s) (f i).1, (f i).2)
  have hmeta (g : Link R → ℕ) : packed F inp (fun s i => g (p s i).1) (c + 32) := by
    have hg : packed F inp (matrix w (fun _ a b => g (fan hr a b))) (c + 2) :=
      const F inp (fun j => g (fan hr (atPair R j).1 (atPair R j).2)) hu.width
    exact entry (by omega) hg (hu.mono (by omega)) (const F inp (fun j => (f j).1.val) hu.width)
  have lo := hmeta (fun p => p.val.1.val)
  have hi := hmeta (fun p => p.val.2.val)
  have bit := const F inp (fun i => (f i).2.val % 2) hu.width
  have zero := const F inp (fun _ => 0) hu.width
  have hbit : fits (fun (_ : S) i => (f i).2.val % 2) := by
    intro s i
    have := Nat.le_pow (a := R) (by decide : 0 < 2)
    dsimp; omega
  have hz : fits (fun (_ : S) (_ : B w) => 0) := fun _ _ => Nat.two_pow_pos w
  refine ⟨p, fun s i => fan_sees hr _ _, ?_, ?_, ?_,
    (const F inp (fun i => (f i).2.val / 2) hu.width).mono (by omega), lo.mono (by omega), ?_⟩
  · intro s t ht
    obtain ⟨v, hv⟩ := fan_covers hr _ _ ht
    obtain ⟨i, he⟩ := hf (v, t.2)
    exact ⟨i, by simp [p, he, hv]⟩
  · convert (bit.choose_eq zero lo hi hbit hz).mono (n := c + 64) (by omega) using 1
    funext s i
    unfold sender p
    split <;> rfl
  · convert (bit.choose_eq zero hi lo hbit hz).mono (n := c + 64) (by omega) using 1
    funext s i
    unfold relay p
    split <;> rfl
  · have hp := hmeta (fun p => N / (4 * R) * (p.val.1 + p.val.2).val)
    exact ((const F inp (fun i => (f i).2.val) hu.width).add hp).mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

/-! # Reading the incident bits of numbered channels -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Diagonal
variable {R N : ℕ}

def routeAddress (N : ℕ) (q : Fin R → Fin R → ℕ) (u a b : Fin R) (k : ℕ) :=
  Links.endAddress R N u.val a.val b.val k (Links.skip q a b) (Links.skip q b a)

private theorem symmetric (q : Fin R → Fin R → ℕ) (u a b : Fin R) (k : ℕ)
    (hne : a ≠ b) (hu : a = u ∨ b = u) :
    routeAddress N q u a b k = routeAddress N q u b a k := by
  unfold routeAddress Links.endAddress
  have hab : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rcases hu with rfl | rfl
  · simp only [hab, ite_false, ite_true]
  · simp only [hab.symm, ite_false, ite_true]

namespace Channels

variable {E J : Type} {src dst : E → Fin R} [Fintype E] [Fintype J] [LinearOrder J]
  (c : Channels src dst J)

omit [Fintype E] [Fintype J] [LinearOrder J] in
theorem widthAt_symm (u v : Fin R) : c.widthAt u v = c.widthAt v u := by
  funext j
  simp only [widthAt, or_comm]

def address (e : E) :=
  start (c.widthAt (src e) (dst e)) (c.label e).1 + (c.label e).2.val

theorem token_address (e : E) (he : src e ≠ dst e) :
    (Links.token src dst c.serial e he).2.val = c.address e := by
  unfold Links.token address
  by_cases h : src e < dst e
  · rw [dif_pos h]
    exact c.serial_value _
  · rw [dif_neg h, widthAt_symm c (src e) (dst e)]
    exact c.serial_value _

theorem location_eq (hq : ∀ u, ∑ v, Links.count src dst u v ≤ N / 64)
    (hn : 64 * R ^ 2 ≤ N) (u : Fin R) (e : E) (he : src e ≠ dst e) (hu : src e = u ∨ dst e = u) :
    (Links.location src dst c.serial hq hn u e he hu).val =
      routeAddress N (Links.count src dst) u (src e) (dst e) (c.address e) := by
  unfold Links.location
  rw [Links.endpoint_address, token_address]
  unfold Links.token
  split
  · rfl
  · exact (symmetric _ u _ _ _ he hu).symm

end Channels

namespace Vector.packed

open Coloring
variable {F S : Type} [Field F] {w c : ℕ} {U : Coloring.Format} [NeZero R]
  {inp : S → U.obj} {q : S → Fin R → Fin R → ℕ} {u a b : S → B w → Fin R}
  {k x : Array S w}

theorem read_channel (hr : 2 ≤ R) (hw : R ^ 2 ≤ 2 ^ w)
    (hs : packed F inp (matrix w (fun s => Links.skip (q s))) c)
    (hu : packed F inp (fun s i => (u s i).val) c)
    (ha : packed F inp (fun s i => (a s i).val) c)
    (hb : packed F inp (fun s i => (b s i).val) c)
    (hk : packed F inp k c) (hx : packed F inp x c)
    (hf : ∀ s u v, Links.skip (q s) u v < 2 ^ w) (hfit : fits k) :
    packed F inp (fun s i => x s (Fin.ofNat (2 ^ w)
      (routeAddress N (q s) (u s i) (a s i) (b s i) (k s i)))) (c + 168) := by
  have hle : 2 * R ≤ 2 ^ w := (by nlinarith : 2 * R ≤ R ^ 2) |>.trans hw
  have hu' : fits (fun s i => (u s i).val) := fun s i => (u s i).isLt.trans_le (by omega)
  have hm : c ≤ c + 30 := by omega
  have ht := end_address (N := N) (NeZero.pos R) hle (hu.mono hm) (ha.mono hm) (hb.mono hm)
    (hk.mono hm) (entry hw hs ha hb) (entry hw hs hb ha)
    hu' (fun _ _ => Fin.isLt _) (fun _ _ => Fin.isLt _) hfit (fun _ _ => hf _ _ _) (fun _ _ => hf _ _ _)
  exact (hx.lookup ht).mono (by omega)

end Vector.packed
end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-! # Prefix offsets in the physical relay schedule -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector

open Install Diagonal.Links
variable {F S I : Type} [Field F] [Fintype I] {R w c : ℕ} [NeZero R]
  {inp : S → I → Bool} {q : S → Fin R → Fin R → ℕ}

private theorem size_bound (hw : R ^ 5 ≤ 2 ^ w) (hi : Fintype.card I ≤ 2 ^ w * (100 + w) ^ c) :
    Fintype.card I + 4 * 2 ^ w * w + Fintype.card (Pair R) * w +
      (2 ^ w * (100 + w) ^ (c + 12) + 3 * Fintype.card (Pair R) * w + 100000 * R ^ 5 * (w + 1)) ≤
        2 ^ w * (100 + w) ^ (c + 13) := by
  have hp : Fintype.card (Pair R) ≤ 2 ^ w := by
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_two]
    exact (Nat.pow_le_pow_right (NeZero.pos R) (by decide : 2 ≤ 5)).trans hw
  have he (j : ℕ) (hj : j ≤ c + 12) : (100 + w) ^ j ≤ (100 + w) ^ (c + 12) :=
    Nat.pow_le_pow_right (by omega) hj
  have h₁ := he c (by omega)
  have h₂ : 100008 * (w + 1) ≤ (100 + w) ^ (c + 12) :=
    le_trans (by ring_nf; omega) (he 4 (by omega))
  calc
    _ ≤ 2 ^ w * (100 + w) ^ c + 4 * 2 ^ w * w + 2 ^ w * w +
      (2 ^ w * (100 + w) ^ (c + 12) + 3 * 2 ^ w * w + 100000 * 2 ^ w * (w + 1)) := by gcongr
    _ ≤ 2 ^ w * ((100 + w) ^ c + (100 + w) ^ (c + 12) + 100008 * (w + 1)) := by ring_nf; omega
    _ ≤ 2 ^ w * ((100 + w) ^ (c + 12) * 3) := by
      have H (a b c : ℕ) (ha : a ≤ b) (hc : c ≤ b) : a + b + c ≤ b * 3 := by omega
      exact Nat.mul_le_mul_left _ (H _ _ _ h₁ h₂)
    _ ≤ _ := by rw [show c + 13 = (c + 12) + 1 by omega, pow_succ (100 + w) (c + 12)]; gcongr; omega

theorem packed.skip (h : packed (U := raw I) F inp (matrix w q) c)
    (hsize : R ^ 5 ≤ 2 ^ w) (hbound : ∀ s u v, q s u v + 1 < 2 ^ w) :
    packed (U := raw I) F inp (matrix w (fun s => Diagonal.Links.skip (q s))) (c + 13) := by
  have ht : R ^ 2 ≤ 2 ^ w := (Nat.pow_le_pow_right (NeZero.pos R) (by decide : 2 ≤ 5)).trans hsize
  have hx : fits (matrix w q) := fun s _ => (Nat.lt_succ_self _).trans (hbound s _ _)
  have hu := h.unary hx (fun k => k / R + 1)
  obtain ⟨g, hg, he⟩ := hu.unpack (index (R := R) w)
  have ho (s : S) (p : Pair R) (k) : g (inp s) (p, k) = digits w (q s p.1 p.2 / R + 1) k := by
    simpa only [matrix, pair_index ht, raw, Equiv.refl_apply] using he s p k
  have hv := hg.comp (prefixWords_net (F := F) (R := R) (w := w))
  apply packed.reshape _ (atPair R) hv (size_bound hsize h.width)
  intro s j b
  change digits w (prefixWords (g (inp s)) (atPair R j)) b = _
  rw [prefixWords_eq _ _ _ (ho s) (fun p => by
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.div_le_self _ _) 1) (hbound s p.1 p.2))]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Processor.AddressSize -/
/-!
# Numbering encoded records

A static partition names each record by a key and a row number.
The two endpoints and number of transmitted bits may depend on the
public report, but are shared by all rows with a given key.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Classical Finset
variable {R : ℕ} {E J : Type} {src dst : E → Fin R} {size : E → ℕ}

structure Records (E J : Type) where
  length : J → ℕ
  row : E ≃ (Σ j, Fin (length j))

namespace Records

variable (p : Records E J)

def key (e : E) := (p.row e).1
def index (e : E) := (p.row e).2.val

theorem index_lt (e : E) : p.index e < p.length (p.key e) := (p.row e).2.isLt

private theorem unique {e e' : E} (h : p.key e = p.key e') (hi : p.index e = p.index e') :
    e = e' := by
  apply p.row.injective
  unfold key at h
  unfold index at hi
  generalize p.row e = a, p.row e' = b at *
  rcases a with ⟨a, i⟩
  rcases b with ⟨b, j⟩
  change a = b at h
  subst b
  rw [show i = j from Fin.ext hi]

structure Routing (src dst : E → Fin R) (size : E → ℕ) where
  fromKey : J → Fin R
  toKey : J → Fin R
  bits : J → ℕ
  atSrc : ∀ e, fromKey (p.key e) = src e
  atDst : ∀ e, toKey (p.key e) = dst e
  atSize : ∀ e, bits (p.key e) = size e

namespace Routing
variable {p} (s : p.Routing src dst size)

def width (j : J) := if s.fromKey j = s.toKey j then 0 else p.length j * s.bits j

def digit (e : Encoded.Bits src dst size) := p.index e.1.val * size e.1.val + e.2.val

private def label (e : Encoded.Bits src dst size) : Σ j, Fin (s.width j) :=
  ⟨p.key e.1.val, ⟨digit (p := p) e, by
    rw [width, s.atSrc, s.atDst, if_neg e.1.property, s.atSize]
    exact (Nat.add_lt_add_left e.2.isLt _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (p.index_lt _))⟩⟩

private theorem digit_unique {u v a b w : ℕ} (ha : a < w) (hb : b < w)
    (he : u * w + a = v * w + b) : u = v ∧ a = b := by
  have h : a = b := by
    have hh := congrArg (fun x => x % w) he
    simpa [Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hh
  refine ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < w) (by omega), h⟩

private theorem label_injective : Function.Injective s.label := by
  rintro ⟨⟨e, he⟩, i⟩ ⟨⟨f, hf⟩, j⟩ h
  have hk := congrArg Sigma.fst h
  change p.key e = p.key f at hk
  have hw : size e = size f := by rw [← s.atSize, ← s.atSize, hk]
  have hn := congrArg (fun z => z.2.val) h
  change p.index e * size e + i.val = p.index f * size f + j.val at hn
  obtain ⟨hl, hj⟩ := digit_unique i.isLt (j.isLt.trans_eq hw.symm) (by simpa only [hw] using hn)
  have heq := p.unique hk hl
  subst f
  rw [show i = j from Fin.ext hj]

variable [Fintype E] [Fintype J]

private theorem same_count :
    Fintype.card (Encoded.Bits src dst size) = Fintype.card (Σ j, Fin (s.width j)) := by
  simp only [Encoded.Bits, Fintype.card_sigma, Fintype.card_fin]
  rw [← sum_subtype (univ.filter (fun i => src i ≠ dst i))
    (p := fun e => src e ≠ dst e) (by simp) size, sum_filter]
  simp_rw [← s.atSrc, ← s.atDst, ← s.atSize]
  rw [← p.row.symm.sum_comp, Fintype.sum_sigma]
  unfold key
  simp only [Equiv.apply_symm_apply]
  apply sum_congr rfl
  intro j _
  by_cases he : s.fromKey j = s.toKey j <;> simp [width, he]

def channels : Channels (Encoded.left src dst size) (Encoded.right src dst size) J where
  width := s.width
  left := s.fromKey
  right := s.toKey
  label := Equiv.ofBijective s.label ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨s.label_injective, s.same_count⟩)
  src_eq _ := (s.atSrc _).symm
  dst_eq _ := (s.atDst _).symm

theorem channels_index (e : Encoded.Bits src dst size) :
    (s.channels.label e).2.val = p.index e.1.val * size e.1.val + e.2.val := rfl

theorem channels_key (e : Encoded.Bits src dst size) :
    (s.channels.label e).1 = p.key e.1.val := rfl

end Routing
end Records
end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! # Computing group membership and channel lengths from the public report -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
open Classical Processor Install Finset
variable {F : Type} [Field F] {n h r d : ℕ} (A : Expansion F n h)

def chargeBits (i : Fin n) (z : A.I) := A.cross z i + Nat.clog 2 (Fintype.card A.I)

def mass (i : Fin n) (g : Fin r) : Form (Class r × A.I) :=
  ⟨fun z => 256 * ((if z.1.1 = g then A.chargeBits i z.2 else 0) +
    (if z.1.2.1 = g then A.chargeBits i z.2 else 0)), 0⟩

def groupFlags (N : ℕ) (i : Fin n) (x : A.CountBit r d → Bool) (g : Fin r) :=
  decide (N < (A.mass i g).value x)

theorem groupFlags_report (N : ℕ) (R : A.Report r d) (g : Fin r) :
    A.groupFlags N R.1 (A.countBits R) g = true ↔ g ∈ A.reportGroups N R := by
  have he (z : Class r × A.I) : number (fun i => A.countBits R (z, i)) = (R.2 z).val :=
    A.cnt_countBits R z
  simp only [groupFlags, decide_eq_true_eq, mass, Form.value, linear, add_zero, he,
    reportGroups, mem_filter, mem_univ, true_and, total, chargeBits, mul_sum, mul_left_comm]

def classForm (i : Fin n) (c : Class r) : Form (Class r × A.I) :=
  ⟨fun z => if z.1 = c then A.chargeBits i z.2 else 0, 0⟩

theorem classForm_report (R : A.Report r d) (c : Class r) :
    (A.classForm R.1 c).value (A.countBits R) = A.classWidth R c := by
  have he (z : Class r × A.I) : number (fun i => A.countBits R (z, i)) = (R.2 z).val :=
    A.cnt_countBits R z
  simp only [classForm, Form.value, linear, add_zero, he]
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, chargeBits, classWidth]

def flagCost (r d w : ℕ) := (1 + r) * 100000 * (1 + Fintype.card (A.CountBit r d)) * (1 + w)

theorem groupFlags_net {N w M : ℕ} (i : Fin n)
    (hc : ∀ z, A.chargeBits i z ≤ M) (hN : N < 2 ^ w)
    (hv : Fintype.card (Class r × A.I) * (2 ^ registerWidth n r d * (512 * M)) < 2 ^ w) :
    BNet F (A.groupFlags (d := d) (r := r) N i) (A.flagCost r d w) := by
  let n₀ : Form (Class r × A.I) := ⟨fun _ => 0, N⟩
  have hn (x : A.CountBit r d → Bool) : n₀.value x = N := by simp [n₀, Form.value, linear]
  have hm (g : Fin r) (x : A.CountBit r d → Bool) : (A.mass i g).value x < 2 ^ w := by
    apply lt_of_le_of_lt _ hv
    apply linear_le
    intro z
    have h := hc z.2
    simp only [mass]
    split_ifs <;> omega
  let k := 90000 * (1 + Fintype.card (A.CountBit r d)) * (1 + w)
  have hg (g : Fin r) : BNet F (fun (x : A.CountBit r d → Bool) (_ : Unit) =>
      A.groupFlags N i x g) k := by
    have he := n₀.compare F (A.mass i g) w (registerWidth n r d) (fun x => by rwa [hn]) (hm g)
    simp only [hn] at he
    unfold k
    rw [Fintype.card_prod, Fintype.card_fin]
    exact he
  have hp := (BNet.collect _ hg).rename (.refl _) (Equiv.prodUnique _ Unit)
  apply hp.mono
  rw [Fintype.card_fin]
  unfold k flagCost
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

/-!
# Fixed classes of processor symbols

The only classes with variable-length rows are the singleton selector
classes. Literal rows use a numbering that is independent of the
processor. Slot rows use the packet repetition and bit index.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Spectral Classical
namespace Records

variable {A B I J : Type}

def partition [Fintype A] [DecidableEq I] (f : A → I) : Records A I where
  length i := multiplicity f i
  row := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight (fun _ => Fintype.equivFin _))

def indexed (p : Records A I) (J : Type) : Records (J × A) (J × I) where
  length t := p.length t.2
  row :=
    ((Equiv.refl J).prodCongr p.row).trans
      ⟨fun t => ⟨(t.1, t.2.1), t.2.2⟩, fun q => (q.1.1, ⟨q.1.2, q.2⟩), fun _ => rfl, fun _ => rfl⟩

def union (p : Records A I) (q : Records B J) : Records (A ⊕ B) (I ⊕ J) where
  length := Sum.elim p.length q.length
  row := (p.row.sumCongr q.row).trans
    (Equiv.sumSigmaDistrib (fun k => Fin (Sum.elim p.length q.length k))).symm

def uniform {w : ℕ} (e : A ≃ I × Fin w) : Records A I where
  length _ := w
  row := e.trans (Equiv.sigmaEquivProd _ _).symm

end Records

abbrev Name (n r : ℕ) := ((Fin (3 * r) × Label n r) ⊕ Label n r) ⊕
  (Template n r × Cube n × Bool) ⊕ Class r

variable {F : Type} [Field F] {N l n r h t : ℕ}

private def slotRows : Position n r t h × Bool ≃ (Template n r × Cube n × Bool) × Fin (t * h) where
  toFun a := ((a.1.1.1, a.1.2.1, a.2), finProdFinEquiv (a.1.1.2, a.1.2.2))
  invFun p := (((p.1.1, (finProdFinEquiv.symm p.2).1), p.1.2.1, (finProdFinEquiv.symm p.2).2), p.1.2.2)
  left_inv _ := by simp only [Equiv.symm_apply_apply]
  right_inv _ := by simp only [Prod.mk.eta, Equiv.apply_symm_apply]

variable (fa : Machine.Ports N l l → Label n r)

def records (h t : ℕ) : Records (Pin N l l r ⊕ Expansion.Edge n r t h) (Name n r) :=
  let lit := (Records.partition (fun i => fa (.inl i))).indexed (Fin (3 * r))
  let privatePins := Records.partition (fun q => fa (Pin.position (.inr q)))
  let pos := Records.uniform (slotRows (n := n) (r := r) (t := t) (h := h))
  let sel := Records.uniform (Equiv.prodUnique (Class r) (Fin 1)).symm
  (lit.union privatePins).union (pos.union sel)

theorem name_card (n r : ℕ) :
    Fintype.card (Name n r) = 3 * r * r ^ n + r ^ n + (r ^ n) ^ 2 * 2 ^ n * 2 + r ^ 3 := by
  simp [Name]
  ring

def descriptor (A : Expansion F n h) (hn : 2 ≤ n) (N : ℕ) (R : A.Report r t) :
    Name n r → Worker r × Worker r × ℕ
  | .inl (.inl (u, z)) => ((Worker.index r).symm u, A.owner hn N R z, 1)
  | .inl (.inr z) => (A.owner hn N R z, A.owner hn N R z, 1)
  | .inr (.inl (p, x, b)) =>
    let c := (group p R.1 false, group p R.1 true, group p (other hn R.1) false)
    let v := A.owner hn N R (corner p (if b then Cube.flip Finset.univ x else x))
    (v, if A.shared N R c then v else .packet c.2.2, 1)
  | .inr (.inr c) => (A.src hn N R (.inr c), A.dst hn N R (.inr c), A.classWidth R c)

def grouping (A : Expansion F n h) (hn : 2 ≤ n) (R : A.Report r t) :
    let f := A.owner hn N R ∘ fa
    (records fa h t).Routing (A.extraSrc hn N R (Worker.index r) (Pin.src f))
      (A.extraDst hn N R (Worker.index r) (Pin.dst f)) (A.extraSize R) where
  fromKey j := Worker.index r (descriptor A hn N R j).1
  toKey j := Worker.index r (descriptor A hn N R j).2.1
  bits j := (descriptor A hn N R j).2.2
  atSrc := by rintro ((⟨u, i⟩|q)|⟨p, x⟩|c) <;> rfl
  atDst := by rintro ((⟨u, i⟩|q)|⟨p, x⟩|c) <;> rfl
  atSize := by rintro ((⟨u, i⟩|q)|⟨p, x⟩|c) <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-! # Endpoints from at most three group flags -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Install Diagonal Spectral
variable {n r : ℕ} (hn : 2 ≤ n) (i : Fin n) (mask : Fin r → Bool)

private def home (z : Label n r) : Worker r :=
  if mask (z i) then .station (z (other hn i)) else .home (z i)

def pairOf : Name n r → Worker r × Worker r
  | .inl (.inl (u, z)) => ((Worker.index r).symm u, home hn i mask z)
  | .inl (.inr z) => (home hn i mask z, home hn i mask z)
  | .inr (.inl (p, x, b)) =>
    let v := home hn i mask (corner p (if b then Cube.flip Finset.univ x else x))
    (v, if mask (p.1 i) = false ∧ mask (p.2 i) = false then v else .packet (p.1 (other hn i)))
  | .inr (.inr c) =>
    if mask c.1 = false ∧ mask c.2.1 = false then (.home c.1, .home c.2.1)
    else (.packet c.2.2, .packet c.2.2)

theorem support (k : Name n r) :
    ∃ S : Finset (Fin r), S.card ≤ 3 ∧ ∀ a b,
      (∀ j ∈ S, a j = b j) → pairOf hn i a k = pairOf hn i b k := by
  rcases k with (⟨u, z⟩|z)|⟨p, x, s⟩|c
  · exact ⟨{z i}, by simp, fun a b h => by simp only [pairOf, home, h (z i) (by simp)]⟩
  · exact ⟨{z i}, by simp, fun a b h => by simp only [pairOf, home, h (z i) (by simp)]⟩
  · let t := corner p (if s then Cube.flip Finset.univ x else x) i
    refine ⟨{t, p.1 i, p.2 i}, Finset.card_le_three, fun a b h => ?_⟩
    have ht := h t (by simp)
    unfold t at ht
    simp only [pairOf, home, ht, h (p.1 i) (by simp), h (p.2 i) (by simp)]
  · exact ⟨{c.1, c.2.1}, Finset.card_le_two.trans (by decide),
      fun a b h => by simp only [pairOf, h c.1 (by simp), h c.2.1 (by simp)]⟩

theorem endpoint_net (F : Type) [Field F] (k : Name n r) (f : Worker r × Worker r → Bool) :
    BNet F (fun t (_ : Unit) => f (pairOf hn i t k)) (r + 134) := by
  obtain ⟨S, hS, h⟩ := support hn i k
  have hd : Depends (fun t (_ : Unit) => f (pairOf hn i t k)) 3 :=
    fun _ => ⟨S, hS, fun x y he => congrArg f (h x y he)⟩
  simpa [localCost] using hd.bnet F

variable {F : Type} [Field F] {h d : ℕ} (A : Expansion F n h) (N : ℕ)

theorem pairOf_report (R : A.Report r d) (j : Name n r) :
    pairOf hn R.1 (A.groupFlags N R.1 (A.countBits R)) j =
      ((descriptor A hn N R j).1, (descriptor A hn N R j).2.1) := by
  have hf (g : Fin r) : A.groupFlags N R.1 (A.countBits R) g = false ↔ g ∉ A.reportGroups N R := by
    rw [← A.groupFlags_report]
    simp
  rcases j with (⟨u, z⟩|z)|⟨p, x, b⟩|c
  · simp only [pairOf, descriptor, home, Expansion.owner, A.groupFlags_report]
  · simp only [pairOf, descriptor, home, Expansion.owner, A.groupFlags_report]
  · simp only [pairOf, descriptor, home, Expansion.owner, A.groupFlags_report, hf, Expansion.shared,
      decide_eq_true_eq, group, Bool.false_eq_true, ite_false, ite_true]
  · simp only [pairOf, descriptor, Expansion.src, Expansion.dst, Expansion.shared, hf, decide_eq_true_eq]
    split <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! # Computing prefix lengths for the relay schedule -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Classical Diagonal Install

variable {F : Type} [Field F] {N l n h r d : ℕ}
  (A : Expansion F n h) (hn : 2 ≤ n) (fa : Machine.Ports N l l → Label n r)

private def selectLink (u v : Fin (3 * r)) (e : Worker r × Worker r) :=
  let a := Worker.index r e.1
  let b := Worker.index r e.2
  decide (a ≠ b ∧ (a = u ∧ b = v ∨ a = v ∧ b = u))

def capacity (d : ℕ) (i : Fin n) (p : Name n r) : Form (Class r × A.I) :=
  match p with
  | .inr (.inr c) => A.classForm i c
  | _ => ⟨fun _ => 0, (records fa h d).length p⟩

def bandwidth (i : Fin n) (p : Name n r) (u v : Fin (3 * r)) (x : A.CountBit r d → Bool) :=
  if selectLink u v (pairOf hn i (A.groupFlags N i x) p)
    then (capacity A fa d i p).value x else 0

private theorem capacity_eq (p : Name n r) (R : A.Report r d) :
    (capacity A fa d R.1 p).value (A.countBits R) =
      (records fa h d).length p * (descriptor A hn N R p).2.2 := by
  rcases p with (⟨u, z⟩|z)|⟨q, x, b⟩|c
  all_goals simp only [capacity, descriptor]
  · simp [Form.value, linear]
  · simp [Form.value, linear]
  · simp [Form.value, linear]
  · change _ = 1 * A.classWidth R c
    rw [one_mul, A.classForm_report]

theorem bandwidth_eq (p : Name n r) (R : A.Report r d) (u v : Fin (3 * r)) :
    bandwidth A hn fa R.1 p u v (A.countBits R) = (grouping fa A hn R).channels.widthAt u v p := by
  rw [bandwidth, pairOf_report, capacity_eq A hn fa]
  unfold Channels.widthAt selectLink
  let s := grouping fa A hn R
  let a := s.fromKey p
  let b := s.toKey p
  let W := (records fa h d).length p * s.bits p
  change (if decide (a ≠ b ∧ (a = u ∧ b = v ∨ a = v ∧ b = u)) then W else 0) =
    if a = u ∧ b = v ∨ a = v ∧ b = u then (if a = b then 0 else W) else 0
  by_cases he : a = b <;> simp [he]

variable {A hn fa} {v w : ℕ} {i : Fin n}

theorem bandwidth_net
    (hg : BNet F (A.groupFlags (r := r) (d := d) N i) v) (p : Name n r) (x y : Fin (3 * r)) :
    Register F w (bandwidth (d := d) A hn fa i p x y)
      (v + r + 50000 * (1 + Fintype.card (A.CountBit r d)) * (1 + w)) := by
  have he := hg.comp (endpoint_net hn i F p (selectLink x y))
  have hc := (capacity A fa d i p).net F w (Expansion.registerWidth n r d)
  apply (Register.mask he hc).mono
  have hw : Fintype.card (A.CountBit r d) = Fintype.card (Class r × A.I) * Expansion.registerWidth n r d :=
    (Fintype.card_prod _ _).trans (congrArg _ (Fintype.card_fin _))
  rw [← hw]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! # Computing every total and every starting position in the channel numbering -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Classical Diagonal Install Finset

variable {F : Type} [Field F] {N l n h r d : ℕ} [ord : LinearOrder (Name n r)]
  (A : Expansion F n h) (hn : 2 ≤ n) (fa : Machine.Ports N l l → Label n r)

abbrev Query (n r : ℕ) := Fin (3 * r) × Fin (3 * r) × Option (Name n r)

def addressSum (i : Fin n) (p : Query n r) (x : A.CountBit r d → Bool) :=
  ∑ j, if p.2.2.elim True (@LT.lt _ ord.toLT j) then bandwidth A hn fa i j p.1 p.2.1 x else 0

theorem addressSum_total (R : A.Report r d) (u v : Fin (3 * r)) :
    addressSum A hn fa R.1 (u, v, none) (A.countBits R) =
      ∑ j, (grouping fa A hn R).channels.widthAt u v j := by
  simp only [addressSum, Option.elim_none, ite_true, bandwidth_eq]

theorem addressSum_start (R : A.Report r d) (u v : Fin (3 * r)) (p : Name n r) :
    addressSum A hn fa R.1 (u, v, some p) (A.countBits R) =
      start ((grouping fa A hn R).channels.widthAt u v) p := by
  simp only [addressSum, Option.elim_some, bandwidth_eq, start, sum_filter]

def addresses (w : ℕ) (i : Fin n) (x : A.CountBit r d → Bool)
    (j : Query n r × slots (word w)) := digits w (addressSum A hn fa i j.1 x) j.2

def addressCost (A : Expansion F n h) (r d w v : ℕ) :=
  Fintype.card (A.CountBit r d) + Fintype.card (Query n r) *
    (2 * Fintype.card (A.CountBit r d) + (1 + Fintype.card (Name n r)) *
      (v + r + 60000 * (1 + Fintype.card (A.CountBit r d)) * (1 + w)))

variable {A hn fa} {v w : ℕ} {i : Fin n}

theorem addresses_net (hg : BNet F (A.groupFlags (r := r) (d := d) N i) v) :
    BNet F (addresses (d := d) A hn fa w i) (addressCost A r d w v) := by
  let c := v + r + 50000 * (1 + Fintype.card (A.CountBit r d)) * (1 + w)
  have ht (p : Query n r) (j : Name n r) :
      Register F w (fun x => if p.2.2.elim True (@LT.lt _ ord.toLT j) then
        bandwidth (d := d) A hn fa i j p.1 p.2.1 x else 0) c := by
    by_cases he : p.2.2.elim True (@LT.lt _ ord.toLT j)
    · simp only [if_pos he]
      exact bandwidth_net hg _ _ _
    · simp only [if_neg he]
      refine (Register.const 0).mono ?_
      unfold c
      ring_nf
      omega
  have hp (p : Query n r) : Register F w (addressSum (d := d) A hn fa i p)
      ((1 + Fintype.card (Name n r)) * (v + r + 60000 * (1 + Fintype.card (A.CountBit r d)) * (1 + w))) := by
    refine (Register.sum _ (ht p)).mono (Nat.mul_le_mul_left _ ?_)
    unfold c
    ring_nf
    omega
  exact BNet.collect _ hp

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-! # Uniform size bounds for all pair lengths and channel offsets -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Diagonal Install

variable {F : Type} [Field F] {N l n h r d w : ℕ} (A : Expansion F n h)

private theorem address_bound (hn : 2 ≤ n) (hw : 100000000 ≤ w)
    (hr : 0 < r) (hc : 2 ^ n ≤ w) (hI : Fintype.card A.I ≤ w)
    (hd : Expansion.registerWidth n r d ≤ w * 8) :
    addressCost A r d w (A.flagCost r d (w * 14)) ≤ r ^ (16 * n) * w ^ 48 := by
  let T := r ^ (2 * n) * w ^ 6
  have hp (i : ℕ) (hi : i ≤ 2 * n) : r ^ i ≤ r ^ (2 * n) := Nat.pow_le_pow_right hr hi
  have hrr : 1 ≤ r ^ (2 * n) := by simpa using hp 0 (by omega)
  have ht : 4 ≤ T := le_trans (show 4 ≤ w ^ 6 from le_trans (by omega) (Nat.le_pow (by decide)))
    (Nat.le_mul_of_pos_left _ hrr)
  have hword : 1 + w ≤ T := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ hrr)
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < w) (by decide : 2 ≤ 6))
    nlinarith
  have hname : 1 + Fintype.card (Name n r) ≤ T := by
    rw [name_card, ← pow_mul, show n * 2 = 2 * n by ring]
    have h₁ : r * r ^ n ≤ r ^ (2 * n) := by rw [← pow_succ']; apply hp; omega
    have h₂ := hp n (by omega)
    have h₃ := hp 3 (by omega)
    have h₄ := Nat.mul_le_mul_left (r ^ (2 * n)) hc
    refine le_trans (b := r ^ (2 * n) * (6 + 2 * w)) (by nlinarith only [h₁, h₂, h₃, h₄, hrr]) ?_
    exact Nat.mul_le_mul_left _ (le_trans (by nlinarith)
      (Nat.pow_le_pow_right (by omega : 0 < w) (by decide : 2 ≤ 6)))
  have hinput : 1 + Fintype.card (A.CountBit r d) ≤ 9 * r ^ 3 * w ^ 2 := by
    have he : Fintype.card (A.CountBit r d) = r ^ 3 * Fintype.card A.I * Expansion.registerWidth n r d := by
      simp only [Expansion.CountBit, Fintype.card_prod, Fintype.card_fin, Expansion.registerWidth]
      ring
    rw [he]
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (r ^ 3) hI) hd
    have hz : 0 < r ^ 3 * w ^ 2 := by positivity
    nlinarith only [hm, hz]
  have hflag : A.flagCost r d (w * 14) ≤ T := by
    unfold Expansion.flagCost
    calc
      _ ≤ (2 * r) * 100000 * (9 * r ^ 3 * w ^ 2) * (15 * w) := by gcongr <;> omega
      _ = r ^ 4 * (27000000 * w ^ 3) := by ring
      _ ≤ r ^ (2 * n) * w ^ 4 := by
        apply Nat.mul_le_mul (hp 4 (by omega))
        rw [show w ^ 4 = w * w ^ 3 by ring]
        gcongr
        omega
      _ ≤ T := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hdata : 1 + Fintype.card (A.CountBit r d) ≤ T := by
    apply le_trans _ hflag
    unfold Expansion.flagCost
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hpair : (3 * r) ^ 2 ≤ T := by
    rw [show (3 * r) ^ 2 = r ^ 2 * 9 by ring]
    exact Nat.mul_le_mul (hp 2 (by omega)) (le_trans (by omega) (Nat.le_pow (by decide)))
  have hquery : Fintype.card (Query n r) ≤ T ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    rw [← mul_assoc, ← pow_two, pow_two T]
    exact Nat.mul_le_mul hpair (by omega)
  have hs : r ≤ T := by nlinarith only [hpair]
  have hk : 60000 ≤ T := by omega
  unfold addressCost
  calc
    _ ≤ T + T ^ 2 * (T * T + T * (T + T + T * T * T)) := by gcongr <;> omega
    _ ≤ T ^ 8 := by
      have hv (i : ℕ) (hi : i ≤ 6) : T ^ i ≤ T ^ 6 := Nat.pow_le_pow_right (by omega) hi
      have hb : 6 * T ^ 6 ≤ T ^ 8 := by rw [show T ^ 8 = T ^ 2 * T ^ 6 by ring]; gcongr; nlinarith
      nlinarith only [hv 1 (by decide), hv 4 (by decide), hb]
    _ = _ := by unfold T; rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring

variable [LinearOrder (Name n r)]

theorem addresses_size (hn : 2 ≤ n) (fa : Machine.Ports N l l → Label n r) (i : Fin n)
    (hw : 100000000 ≤ w) (hN : N ≤ 2 ^ w) (hr : 0 < r) (hrN : r ^ (16 * n) ≤ 2 ^ w)
    (hc : 2 ^ n ≤ w) (hI : Fintype.card A.I ≤ w) (he : ∀ z, 512 * A.chargeBits i z ≤ w)
    (hp : Fintype.card (Packet n r d) < (2 ^ w) ^ 8) :
    BNet F (addresses (d := d) A hn fa w i) (2 ^ w * w ^ 48) ∧
      BNet F (A.groupFlags (r := r) (d := d) N i) (2 ^ w * w ^ 48) := by
  have hwN : w < 2 ^ w := Nat.lt_two_pow_self
  have hb : Expansion.registerWidth n r d ≤ w * 8 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact hp
  have hrow : Fintype.card (Class r × A.I) ≤ (2 ^ w) ^ 2 := by
    rw [Fintype.card_prod, show Fintype.card (Diagonal.Class r) = r ^ 3 by simp [Diagonal.Class]; ring, pow_two]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right hr (by omega)).trans hrN) (by omega)
  have hg := A.groupFlags_net (r := r) (d := d) (w := w * 14) (N := N) (M := w / 512) i
    (fun z => by have := he z; omega)
    (hN.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
    (by
      calc
        _ ≤ (2 ^ w) ^ 2 * (2 ^ (w * 8) * 2 ^ w) := by gcongr <;> omega
        _ = 2 ^ (w * 11) := by rw [pow_mul, pow_mul]; ring
        _ < 2 ^ (w * 14) := Nat.pow_lt_pow_right (by decide) (by omega))
  have hsize := (address_bound A hn hw hr hc hI hb).trans (Nat.mul_le_mul_right _ hrN)
  refine ⟨(addresses_net hg).mono hsize, hg.mono (le_trans ?_ hsize)⟩
  have : Nonempty (Fin (3 * r)) := ⟨⟨0, by omega⟩⟩
  unfold addressCost
  calc
    _ ≤ 0 + 1 * (0 + 1 * (A.flagCost r d (w * 14) + 0 + 0)) := by simp
    _ ≤ _ := by gcongr <;> first | exact Fintype.card_pos | omega

end OAI.LinearAlgebra.MatrixExponent.Processor
end


