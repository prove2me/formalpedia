-- Prove2me | Definitions.hex_24.hex_db.Def_SQChunk043
-- name    : SQChunk043
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:55:02.907202+00:00
-- url     : https://prove2.me/theorems/24dbad18-8cbe-5886-bda4-c68005cd7f52
-- title:
--   SQChunk043
-- statement:
--   SQChunk043 following staged handoff handoffs/squareexp/chunk_43.lean (cont-5 240b4fc5). Imports Def_SQChunk042 L7; metadata depends_on_chunks [10,11,12,13,14,34,42]; sandbox build OK wall 41.8s.
-- source:
--   Local v4.33.1 port; gate run129

import Definitions.hex_30.hex_5d.Def_SQChunk010
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Definitions.hex_97.hex_2a.Def_SQChunk012
import Definitions.hex_c7.hex_c8.Def_SQChunk013
import Definitions.hex_da.hex_47.Def_SQChunk014
import Definitions.hex_1c.hex_60.Def_SQChunk034
import Definitions.hex_2a.hex_0d.Def_SQChunk042
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Packing.RestoreCost -/
/-!
# Routing exceptional units through their two contact trees

Descend to the tip assigned to the destination, cross its unique link,
then climb to the receiving terminal. The group label stays fixed.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Detour

variable {w : ℕ} {X : Type}
local notation "L" => Nat.clog 2 w

def steps (w : ℕ) := 2 * Nat.clog 2 w + 3

private def arm (x : X) (pin : Fin w) (k : ℕ) : Hub X w :=
  if k ≤ L then .inr (x, Tree.climb pin k) else .inl x

private theorem owner_arm (x : X) (pin : Fin w) (k : ℕ) : owner (arm x pin k) = x := by
  unfold arm
  split_ifs <;> rfl

private theorem arm_inj (x : X) (pin : Fin w) {i j : ℕ} (hi : i ≤ L + 1) (hj : j ≤ L + 1)
    (he : arm x pin i = arm x pin j) : i = j := by
  unfold arm at he
  split_ifs at he with h h'
  · have eq := (Prod.mk.inj (Sum.inr.inj he)).2
    exact congrArg Fin.val (Tree.climb_injective pin (a₁ := ⟨i, by omega⟩)
      (a₂ := ⟨j, by omega⟩) eq)
  · omega

namespace Switch
variable (sw : Switch X w) {x y : X}

private theorem arm_adj [Fintype X] (x : X) (pin : Fin w) {i : ℕ} (hi : i ≤ L) :
    arm x pin (i + 1) ∈ sw.adj (arm x pin i) := by
  rcases hi.eq_or_lt with rfl | hi
  · apply sw.adj_symm
    simp [arm]
  · rw [arm, arm, if_pos hi.le, if_pos (by omega)]
    exact sw.adj_inner _ (Tree.climb_adj _ hi)

def path (hx : y ∈ sw.near x) (i : ℕ) : Hub X w :=
  if i ≤ L + 1 then arm x (sw.pin x ⟨y, hx⟩) (L + 1 - i)
  else arm y (sw.pin y ⟨x, sw.sym _ _ hx⟩) (i - (L + 2))

@[simp] theorem path_zero (hx : y ∈ sw.near x) : sw.path hx 0 = .inl x := by simp [path, arm]

@[simp] theorem path_last (hx : y ∈ sw.near x) : sw.path hx (steps w) = .inl y := by
  unfold path steps arm
  rw [if_neg (by omega), if_neg (by omega)]

theorem path_adj [Fintype X] (hx : y ∈ sw.near x) {i : ℕ} (hi : i < steps w) :
    sw.path hx (i + 1) ∈ sw.adj (sw.path hx i) := by
  unfold steps at hi
  simp only [path]
  rcases lt_trichotomy i (L + 1) with h | rfl | h
  · rw [if_pos h.le, if_pos (by omega), show L + 1 - i = L + 1 - (i + 1) + 1 by omega]
    exact sw.adj_symm _ _ (sw.arm_adj _ _ (by omega))
  · simpa [arm] using sw.adj_bridge x y hx
  · rw [if_neg h.not_ge, if_neg (by omega), show i + 1 - (L + 2) = i - (L + 2) + 1 by omega]
    exact sw.arm_adj _ _ (by omega)

/-- The endpoint owning an intermediate station. -/
def side (w i : ℕ) := decide (Nat.clog 2 w + 1 < i)

theorem path_owner (hx : y ∈ sw.near x) (i : ℕ) :
    owner (sw.path hx i) = if side w i then y else x := by
  by_cases h : i ≤ L + 1
  · simp [path, owner_arm, side, h, not_lt.mpr h]
  · simp [path, owner_arm, side, h, lt_of_not_ge h]

theorem path_inj (hx : y ∈ sw.near x) {i j : ℕ} (hi : i ≤ steps w) (hj : j ≤ steps w)
    (hs : side w i = side w j) (he : sw.path hx i = sw.path hx j) : i = j := by
  unfold steps at hi hj
  have iff : i ≤ L + 1 ↔ j ≤ L + 1 := by
    have : L + 1 < i ↔ L + 1 < j := by simpa [side] using hs
    omega
  unfold path at he
  by_cases h : i ≤ L + 1
  · rw [if_pos h, if_pos (iff.mp h)] at he
    have := arm_inj _ _ (by omega) (by omega) he
    omega
  · rw [if_neg h, if_neg (mt iff.mpr h)] at he
    have := arm_inj _ _ (by omega) (by omega) he
    omega

variable {U G : Type} (group : U → G) (ends : U → Bool → X)
  (h : ∀ u, ends u true ∈ sw.near (ends u false))

def route (p : Fin (steps w) × U) : (G × Hub X w) × (G × Hub X w) :=
  ((group p.2, sw.path (h p.2) p.1.val), (group p.2, sw.path (h p.2) (p.1.val + 1)))

theorem route_adj [Fintype X] (p : Fin (steps w) × U) :
    (sw.route group ends h p).1.1 = (sw.route group ends h p).2.1 ∧
    (sw.route group ends h p).2.2 ∈ sw.adj (sw.route group ends h p).1.2 :=
  ⟨rfl, sw.path_adj (h p.2) p.1.isLt⟩

def rule [Fintype X] [Fintype U] [Fintype G] (K : Type) [Field K] :
    Spectral.Packet.Rule K (fun u => ((group u, Sum.inl (ends u false)), (group u, Sum.inl (ends u true))))
      (fun _ : Unit => sw.route group ends h) :=
  (Spectral.Packet.Rule.path K (fun i u => (group u, sw.path (h u) i)) (steps w)).congr
    (by simp only [path_zero, path_last]) rfl

theorem packet [Fintype X] [Fintype U] [Fintype G] (K : Type) [Field K] :
    Spectral.Packet K (fun u => ((group u, Sum.inl (ends u false)), (group u, Sum.inl (ends u true))))
      (fun _ : Unit => sw.route group ends h) :=
  (sw.rule group ends h K).packet

open scoped Classical

/-- Each station on an arm is visited at most once. Count both wire
incidences at a visit, even when both ends have the same owner. -/
theorem route_degree [Fintype U] (z : G × Hub X w) :
    degree (sw.route group ends h) z ≤ 2 *
      degree (fun u => ((group u, ends u false), (group u, ends u true))) (z.1, owner z.2) := by
  let v := (z.1, owner z.2)
  let f (u : U) (s : Bool) := (group u, ends u s)
  let k := degree (fun u => (f u false, f u true)) v
  have each (n : ℕ) (hn : n ≤ 1) :
      Fintype.card {p : Fin (steps w) × U //
        (group p.2, sw.path (h p.2) (p.1.val + n)) = z} ≤ k := by
    let S := {p : Fin (steps w) × U // (group p.2, sw.path (h p.2) (p.1.val + n)) = z}
    let T := {s : U × Bool // f s.1 s.2 = v}
    have hv (p : S) : f p.val.2 (side w (p.val.1.val + n)) = v := by
      unfold v
      refine Eq.trans ?_ (congrArg (fun a => (a.1, owner a.2)) p.property)
      simp only [path_owner]
      cases side w (p.val.1.val + n) <;> rfl
    let index (p : S) : T := ⟨(p.val.2, side w (p.val.1.val + n)), hv p⟩
    have hi : Function.Injective index := by
      rintro ⟨⟨i, u⟩, hu⟩ ⟨⟨j, u'⟩, hu'⟩ e
      obtain ⟨he, hs⟩ := Prod.mk.inj (congrArg Subtype.val e)
      change u = u' at he
      subst u'
      have t := congrArg Prod.snd (hu.trans hu'.symm)
      have ht : i.val + n = j.val + n := sw.path_inj (h u) (by omega) (by omega) hs t
      have : i = j := Fin.ext (by omega)
      subst j
      rfl
    have hk : Fintype.card T = k := by
      simp only [T, k, degree, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
        Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
      exact add_comm _ _
    exact (Fintype.card_le_of_injective index hi).trans_eq hk
  rw [two_mul]
  unfold degree
  convert! Nat.add_le_add (each 0 (by decide)) (each 1 (by decide)) using 1
  congr! 3

end Switch
end OAI.LinearAlgebra.MatrixExponent.Packing.Detour
end

/-!
# Routing tethers between frozen members and the core

A short splitting tree may carry the whole frozen charge. The long
addressing trees carry only the load of a single outlet or core endpoint.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Tether
open scoped Classical
open Finset

variable {V G I : Type} {r s w : ℕ} (sw : Detour.Switch (End V r s) w)

/-- Each tether bit has its own index, even when many bits take one route. -/
structure Plan (G I : Type) where
  group : I → G
  dst : I → V
  src : I → V × Fin r
  pin : I → Fin s
  ok : ∀ i, Sum.inr (src i, Tree.tip (pin i)) ∈ sw.near (.inl (dst i))

namespace Plan
variable {sw} (P : Plan sw G I)

abbrev Wire (s w : ℕ) (I : Type) := (Fin (Detour.steps w) × I) ⊕ (Fin (Nat.clog 2 s) × I)

def ends (i : I) (t : Bool) : End V r s :=
  if t then .inr (P.src i, Tree.tip (P.pin i)) else .inl (P.dst i)

def terminal (i : I) : G × Host V r s w := (P.group i, core (P.dst i))
def frozen (i : I) : G × Host V r s w := (P.group i, member (P.src i))
def climb (k : ℕ) (i : I) : G × Host V r s w :=
  (P.group i, .inl (.inr (P.src i, Tree.climb (P.pin i) k)))

def cold := sw.route P.group P.ends P.ok
def hot (q : Fin (Nat.clog 2 s) × I) := (P.climb q.1.val q.2, P.climb (q.1.val + 1) q.2)
def supply := Sum.elim P.cold P.hot

variable [Fintype V]

theorem support (C : V → Finset V) (e : Wire s w I) :
    (P.supply e).1.1 = (P.supply e).2.1 ∧ (P.supply e).2.2 ∈ adj sw C (P.supply e).1.2 := by
  cases e with
  | inl e => exact ⟨rfl, mem_union_left _ (sw.route_adj P.group P.ends P.ok e).2⟩
  | inr e => exact ⟨rfl, branch_adj sw C (P.src e.2) (Tree.climb_adj (P.pin e.2) e.1.isLt)⟩

variable [Fintype I] [Fintype G]

theorem packet (F : Type) [Field F] :
    Spectral.Packet F (fun i => (P.terminal i, P.frozen i)) (fun _ : Unit => P.supply) := by
  have hc := sw.packet P.group P.ends P.ok F
  have hh := Spectral.Packet.path F P.climb (Nat.clog 2 s)
  have h : Spectral.Packet F (fun i => ((P.group i, Sum.inl (P.ends i true)), P.frozen i))
      (fun _ : Unit => P.hot) := by
    unfold frozen member hot
    simpa only [climb, ends, ite_true, Tree.climb_zero, Tree.climb_top] using hh
  exact hc.series h

theorem cardinality : Fintype.card (Wire s w I) =
    (Detour.steps w + Nat.clog 2 s) * Fintype.card I := by simp [Wire, add_mul]

end Plan
end OAI.LinearAlgebra.MatrixExponent.Packing.Tether
end

/-! # Squared arity on the short splitting trees -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V G I T : Type} [Fintype I]

private theorem sum_fiber_card [Fintype T] (f : I → T) :
    ∑ i, Fintype.card {j // f j = f i} = ∑ t, (Fintype.card {j // f j = t}) ^ 2 := by
  let n t := Fintype.card {j // f j = t}
  change ∑ i, n (f i) = ∑ t, n t ^ 2
  rw [← Fintype.sum_fiberwise f]
  apply sum_congr rfl
  intro t _
  have he (i : {i // f i = t}) : n (f i.val) = n t := congrArg n i.property
  simp only [he, sum_const, card_univ, Nat.nsmul_eq_mul, pow_two]
  rfl

namespace Tether.Plan
variable {r s w : ℕ} {sw : Detour.Switch (End V r s) w}
  (P : Plan sw G I) (f : I → T)
  (sep : ∀ i j, P.group i = P.group j → P.src i = P.src j → f i = f j)

include sep

/-- All paths visiting a vertex of a splitting tree come from one
frozen tensor. Each contributes at most two incidences there. -/
theorem hot_at (i : I) (k : ℕ) :
    degree P.hot (P.climb k i) ≤ 2 * Fintype.card {j // f j = f i} := by
  have once (n : ℕ) (hn : n ≤ 1) :
      Fintype.card {e : Fin (Nat.clog 2 s) × I // P.climb (e.1.val + n) e.2 = P.climb k i}
        ≤ Fintype.card {j // f j = f i} := by
    let A := {e : Fin (Nat.clog 2 s) × I // P.climb (e.1.val + n) e.2 = P.climb k i}
    have hlabel (a : A) : f a.val.2 = f i := by
      have he := a.property
      simp only [climb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at he
      exact sep _ _ he.1 he.2.1
    let send (a : A) : {j // f j = f i} := ⟨a.val.2, hlabel a⟩
    apply Fintype.card_le_of_injective send
    rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ he
    have eq : j = l := congrArg Subtype.val he
    subst l
    have hc := ha.trans hb.symm
    simp only [climb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, true_and] at hc
    have e := Tree.climb_injective (P.pin j) (a₁ := ⟨a.val + n, by omega⟩)
      (a₂ := ⟨b.val + n, by omega⟩) hc
    have : a = b := Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
    subst b
    rfl
  rw [two_mul]
  unfold degree
  convert! Nat.add_le_add (once 0 (by decide)) (once 1 le_rfl) using 1

variable [Fintype V] [Fintype G] [Fintype T]

/-- Only the short splitting-tree depth multiplies the frozen square
budget. It is independent of the full host degree. -/
theorem hot_squares :
    ∑ z, (degree P.hot z) ^ 2 ≤ 4 * Nat.clog 2 s * ∑ t, (Fintype.card {i // f i = t}) ^ 2 := by
  simp_rw [pow_two (degree P.hot _)]
  rw [weighted_degree, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _k : Fin (Nat.clog 2 s), ∑ i, 4 * Fintype.card {j // f j = f i} := by
      refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
      have := P.hot_at f sep i k.val
      have := P.hot_at f sep i (k.val + 1)
      change degree P.hot (P.climb k.val i) + degree P.hot (P.climb (k.val + 1) i) ≤ _
      omega
    _ = _ := by rw [← mul_sum, sum_fiber_card]; simp [mul_assoc, mul_left_comm]

omit [Fintype V] [Fintype G] [Fintype T] in
theorem hot_max (B : ℝ) (hb : 0 ≤ B) (hB : ∀ t, Fintype.card {j // f j = t} ≤ B)
    (z : G × Host V r s w) : degree P.hot z ≤ 2 * B := by
  by_cases hz : ∃ i k, P.climb k i = z
  · obtain ⟨i, k, rfl⟩ := hz
    have hd : (degree P.hot (P.climb k i) : ℝ) ≤ 2 * Fintype.card {j // f j = f i} := by
      exact_mod_cast P.hot_at f sep i k
    exact hd.trans (mul_le_mul_of_nonneg_left (hB _) (by norm_num))
  · push Not at hz
    simp [degree_sum, arityCost, hot, hz, hb]

omit sep [Fintype V] [Fintype G] [Fintype T] in
/-- A single outlet serves a single core destination. Thus both sides
of any cold route satisfy the same core load bound. -/
theorem cold_max (B : ℝ) (hb : 0 ≤ B)
    (dst : ∀ g v, Fintype.card {i // P.group i = g ∧ P.dst i = v} ≤ B)
    (dest : ∀ i j, P.group i = P.group j → P.src i = P.src j → P.pin i = P.pin j → P.dst i = P.dst j)
    (z : G × Host V r s w) : degree P.cold z ≤ 2 * B := by
  let a i := ((P.group i, P.ends i false), (P.group i, P.ends i true))
  have bound (g : G) (v : End V r s) : degree a (g, v) ≤ B := by
    cases v with
    | inl v =>
      simpa [degree_sum, arityCost, a, ends, sum_boole, Fintype.card_subtype] using dst g v
    | inr v =>
      by_cases he : ∃ i, P.group i = g ∧ (P.src i, Tree.tip (P.pin i)) = v
      · obtain ⟨i, hi, hv⟩ := he
        have hd : degree a (g, .inr v) ≤ Fintype.card {j // P.group j = g ∧ P.dst j = P.dst i} := by
          rw [degree_sum, Fintype.card_subtype, card_eq_sum_ones, sum_filter]
          refine sum_le_sum fun j _ => ?_
          by_cases hj : P.group j = g ∧ (P.src j, Tree.tip (P.pin j)) = v
          · obtain ⟨e, p⟩ := Prod.mk.inj (hj.2.trans hv.symm)
            have := dest j i (hj.1.trans hi.symm) e (Tree.tip_injective p)
            simp [arityCost, a, ends, hj.1, hj.2, this]
          · simp [arityCost, a, ends, hj]
        exact (Nat.cast_le.mpr hd).trans (dst _ _)
      · have hn (i : I) : ¬(P.group i = g ∧ (P.src i, Tree.tip (P.pin i)) = v) :=
          fun h => he ⟨i, h⟩
        simp [degree_sum, arityCost, a, ends, hn, hb]
  have h : (degree P.cold z : ℝ) ≤ 2 * degree a (z.1, Detour.owner z.2) := by
    exact_mod_cast sw.route_degree P.group P.ends P.ok z
  exact h.trans (mul_le_mul_of_nonneg_left (bound _ _) (by norm_num))

end Tether.Plan
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Indexing frozen members and tether outlets

A positive load floor and a bound on the total load at a site give a
bound on the required slots. One outlet per distinct core destination
suffices. Thus a group of parallel bits is never split.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Tether
open Finset
open scoped Classical

variable {I T V : Type} [Fintype I]

/-- Number the occupants of each location without conflicts. -/
theorem number (loc : I → V) (l : I → ℝ) (b : ℝ) (hb : 0 < b)
    (lo : ∀ i, b ≤ l i) (r : ℕ) (hi : ∀ v, push loc l v ≤ r * b) :
    ∃ t : I → Fin r, Function.Injective (fun i => (loc i, t i)) := by
  have slots (v : V) : Nonempty ({i // loc i = v} ↪ Fin r) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.cast_le (α := ℝ)]
    apply le_of_mul_le_mul_right _ hb
    calc
      _ = push loc (fun _ => b) v := by
        rw [push, ← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_subtype]
      _ ≤ push loc l v := push_le_push loc lo v
      _ ≤ _ := hi v
  let p := fun v => Classical.choice (slots v)
  let t i := p (loc i) ⟨i, rfl⟩
  have aux i v (he : loc i = v) : t i = p v ⟨i, he⟩ := by subst v; rfl
  refine ⟨t, fun i j h => ?_⟩
  obtain ⟨e, h⟩ := Prod.mk.inj h
  rw [aux i _ e, aux j _ rfl] at h
  exact congrArg Subtype.val ((p _).injective h)

/-- Bits of a frozen member have the same outlet exactly when they
have the same core destination. -/
theorem outlets (f : I → T) (v : I → V) (b : ℝ) (hb : 0 < b)
    (lo : ∀ i, b ≤ Fintype.card {j // f j = f i ∧ v j = v i})
    (s : ℕ) (hi : ∀ t, Fintype.card {i // f i = t} ≤ s * b) :
    ∃ pin : I → Fin s, ∀ i j, f i = f j → (pin i = pin j ↔ v i = v j) := by
  let A := Set.range (fun i => (f i, v i))
  let e (i : I) : A := ⟨(f i, v i), i, rfl⟩
  let wt := push e (fun _ => 1)
  let owner (p : A) := p.val.1
  have hw (p : A) : b ≤ wt p := by
    obtain ⟨i, hi⟩ := p.property
    have he : e i = p := Subtype.ext hi
    rw [← he]
    have eq (j : I) : e j = e i ↔ f j = f i ∧ v j = v i := by
      rw [Subtype.ext_iff]
      simp only [e, Prod.mk.injEq]
    simpa only [wt, push, eq, sum_boole, Fintype.card_subtype] using lo i
  have cap t : push owner wt t ≤ s * b := by
    unfold wt
    rw [push_comp]
    change push f (fun _ => 1) t ≤ _
    simpa only [push, sum_boole, Fintype.card_subtype] using hi t
  obtain ⟨p, hp⟩ := number owner wt b hb hw s cap
  refine ⟨p ∘ e, fun i j he => ⟨fun h => ?_, fun h => congrArg p (Subtype.ext (Prod.ext he h))⟩⟩
  exact congrArg (fun z : A => z.val.2) (hp (show (owner (e i), p (e i)) = _ from Prod.ext he h))

end OAI.LinearAlgebra.MatrixExponent.Packing.Tether
end

/-! # Restoring individual frozen members on the common host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

variable {F T : Type} {x y : Wire} {h u : ℕ} {L : Fringe x y T} (G : HostNet F L h u)

def far (i : slots x ⊕ slots y) := G.units.place (portEnd G.diagram i)

/-- Parallel tether bits from one frozen tensor to a core occurrence. -/
def parallelBits (i : slots x ⊕ slots y) :=
  letI : DecidableEq (G.V × Cell h) := Classical.typeDecidableEq _
  Fintype.card {j // L.tensor j = L.tensor i ∧ G.far j = G.far i}

theorem Preserves.parallelBits {h' u' : ℕ} {Q : HostNet F L h' u'} (hq : G.Preserves Q)
    (i : slots x ⊕ slots y) : G.parallelBits i ≤ Q.parallelBits i := by
  obtain ⟨o, _, ho, _⟩ := hq
  simp only [HostNet.parallelBits, Fintype.card_subtype]
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, (ho j).trans ((congrArg o hj.2).trans (ho i).symm)⟩

structure Restore (D r s : ℕ) where
  degree : ∀ v, (G.N v).card ≤ D
  slot : T → Fin r
  unique : Function.Injective (fun t => (G.park t, slot t))
  pin : slots x ⊕ slots y → Fin s
  outlet : ∀ i j, L.tensor i = L.tensor j → (pin i = pin j ↔ G.far i = G.far j)
  pins : ∀ x, ↥(Tether.near G.N r s x) ↪ Fin (Tether.width D r s) :=
    (Detour.switch (Tether.near G.N r s) (Tether.near_symm G.N G.ns)
      (Tether.near_card G.N D degree)).pin

theorem restore [Fintype T] (D r s : ℕ) (B b : ℝ) (hb : 0 < b)
    (host : G.Bounded 3 D B) (member_cap : B ≤ L.scale * (r * b))
    (charges : ∀ t, b ≤ L.charge t ∧ L.charge t ≤ s * b)
    (contacts : ∀ i, b ≤ G.parallelBits i) : Nonempty (G.Restore D r s) := by
  have upper (v : G.V × Cell h) : push G.park L.charge v ≤ r * b := by
    apply le_of_mul_le_mul_left _ L.pos
    refine le_trans ?_ ((host.2.2 v.1 v.2).trans member_cap)
    change _ ≤ (G.tetherLoad v : ℝ) + degree G.pair v * (u : ℝ) +
      L.scale * push G.park L.charge v + G.rate * G.past v
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg G.rate_nonneg (Nat.cast_nonneg _)))
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨p, hp⟩ := Tether.number G.park L.charge b hb (fun t => (charges t).1) r upper
  obtain ⟨pin, hit⟩ := Tether.outlets L.tensor G.far b hb contacts s
    (fun t => (L.cover t).trans (charges t).2)
  exact ⟨{ degree := host.2.1, slot := p, unique := hp, pin := pin, outlet := hit }⟩

namespace Restore
variable {G} {D r s : ℕ} (A : G.Restore D r s)
local notation "W" => Tether.width D r s

abbrev Space (_ : G.Restore D r s) := Tether.Host G.V r s W

def sw : Detour.Switch (Tether.End G.V r s) W :=
  ⟨Tether.near G.N r s, Tether.near_symm G.N G.ns, A.pins⟩

def plan : Tether.Plan A.sw (Cell h) (slots x ⊕ slots y) where
  group i := (G.far i).2
  dst i := (G.far i).1
  src i := ((G.park (L.tensor i)).1, A.slot (L.tensor i))
  pin := A.pin
  ok i := mem_image_of_mem _ (mem_product.mpr
    ⟨mem_product.mpr ⟨(G.tether i).2.2, mem_univ _⟩, mem_univ _⟩)

def toCore (z : G.V × Cell h) : Cell h × A.Space := (z.2, Tether.core z.1)

theorem core_injective : Function.Injective A.toCore := by
  intro p q he
  simp only [toCore, Tether.core, Prod.mk.injEq, Sum.inl.injEq] at he
  exact Prod.ext he.2 he.1

def toFrozen (t : T) : Cell h × A.Space :=
  ((G.park t).2, Tether.member ((G.park t).1, A.slot t))

theorem frozen_injective : Function.Injective A.toFrozen := by
  intro p q he
  simp only [toFrozen, Tether.member, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, and_true] at he
  exact A.unique (Prod.ext (Prod.ext he.2.1 he.1) he.2.2)

theorem frozen_eq (i : slots x ⊕ slots y) : A.plan.frozen i = A.toFrozen (L.tensor i) :=
  Prod.ext (G.tether i).2.1 rfl

theorem sep (i j : slots x ⊕ slots y) (hg : A.plan.group i = A.plan.group j)
    (hs : A.plan.src i = A.plan.src j) : L.tensor i = L.tensor j := by
  apply A.frozen_injective
  rw [← frozen_eq, ← frozen_eq, Tether.Plan.frozen, Tether.Plan.frozen, hg, hs]

variable [Fintype T]

omit [Fintype T] in
theorem hot_max (B : ℝ) (hB : 0 ≤ B) (hc : ∀ t, L.charge t ≤ B) (z : Cell h × A.Space) :
    Packing.degree A.plan.hot z ≤ 2 * B :=
  A.plan.hot_max L.tensor A.sep B hB (fun t => (L.cover t).trans (hc t)) z

theorem hot_squares : (∑ z, (Packing.degree A.plan.hot z : ℝ) ^ 2) ≤
    4 * Nat.clog 2 s * ∑ t, (L.charge t) ^ 2 := by
  have h := A.plan.hot_squares L.tensor A.sep
  have h' : (∑ z, (Packing.degree A.plan.hot z : ℝ) ^ 2) ≤
      4 * Nat.clog 2 s * ∑ t, (Fintype.card {i // L.tensor i = t} : ℝ) ^ 2 := by
    exact_mod_cast h
  exact h'.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (L.cover t) 2) (by positivity))

theorem cold_max (B : ℝ) (hb : 0 ≤ B) (host : G.Bounded 3 D B) (z : Cell h × A.Space) :
    Packing.degree A.plan.cold z ≤ 2 * B := by
  apply A.plan.cold_max B hb _ _ z
  · intro i v
    have ht : (G.tetherLoad (v, i) : ℝ) ≤ B := le_trans (le_add_of_nonneg_right (by positivity))
      ((G.core_le_load v i).trans (host.2.2 v i))
    rw [tetherLoad, port_load] at ht
    simpa [plan, far, push, Prod.ext_iff, and_comm, sum_boole, Fintype.card_subtype] using ht
  · intro i j hg hs hp
    exact congrArg Prod.fst ((A.outlet i j (A.sep i j hg hs)).mp hp)

end Restore
end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-!
# Restoring the frozen border and the degree-four support

Keep the core wires and realize the tethers by one exact packet.
The orientation of each old incidence is retained. Exterior bits
are never identified, even when frozen members share a parking site.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
open scoped Classical
open Spectral

variable {F T : Type} {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)

abbrev Wires (_ : G.Restore D r s) :=
  Tether.Plan.Wire s (Tether.width D r s) (slots x ⊕ slots y) ⊕ G.diagram.E

def owner : G.diagram.V ⊕ T → Cell h × A.Space :=
  Sum.elim (A.toCore ∘ G.units.place) A.toFrozen

def oldCore (e : G.diagram.E) :=
  (A.toCore (G.units.place (G.diagram.source e)), A.toCore (G.units.place (G.diagram.target e)))

def supply : A.Wires → (Cell h × A.Space) × (Cell h × A.Space) :=
  Sum.elim A.plan.supply A.oldCore

def adj : A.Space → Finset A.Space := Tether.adj A.sw G.C

theorem support (e : A.Wires) :
    (A.supply e).1.1 = (A.supply e).2.1 ∧ (A.supply e).2.2 ∈ A.adj (A.supply e).1.2 := by
  cases e with
  | inl e => exact A.plan.support G.C e
  | inr e =>
    simp only [supply, Sum.elim_inr, oldCore, G.units.left, G.units.right, toCore, true_and]
    exact Tether.core_adj _ _ (G.edge _)

variable [Fintype T] [Field F] (B : Border F T a b x y) (hB : L.tensor = B.tensor)

def demands (e : (B.attach G.diagram).E) :=
  (A.owner ((B.attach G.diagram).source e), A.owner ((B.attach G.diagram).target e))

include hB in
theorem packet : Packet F (A.demands B) (fun _ : Unit => A.supply) := by
  let flip : slots x ⊕ slots y → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have ht := (A.plan.packet F).orient flip
  have hp := ((ht.keep A.oldCore).place (Sum.elim id id)).reindex
    (Equiv.sumComm G.diagram.E (slots x ⊕ slots y))
  convert hp using 1
  · funext e
    rcases e with e | i | j
    · rfl
    · change (A.plan.terminal (.inl i), A.toFrozen (B.tensor (.inl i))) =
        (A.plan.terminal (.inl i), A.plan.frozen (.inl i))
      rw [A.frozen_eq, hB]
    · change (A.toFrozen (B.tensor (.inr j)), A.plan.terminal (.inr j)) =
        (A.plan.frozen (.inr j), A.plan.terminal (.inr j))
      rw [A.frozen_eq, hB]
  · funext _ e
    cases e <;> rfl

omit [Field F] in
private theorem aligned :
    (B.attach G.diagram).Aligned (fun _ : Unit => A.owner) (fun _ => id) (A.demands B) :=
  fun _ _ => ⟨rfl, rfl⟩

abbrev graph : Diagram F a b :=
  (B.attach G.diagram).replaced (A.packet B hB).rule (fun _ => A.owner) (fun _ => id) ()

theorem eval : (A.graph B hB).eval = (B.attach G.diagram).eval := by
  funext x y
  simpa only [Fintype.sum_unique] using
    (B.attach G.diagram).eval_replaced (A.packet B hB).rule (fun _ => A.owner) (fun _ => id) x y

theorem supported (e : (A.graph B hB).E) :
    let p := (A.graph B hB).source e
    let q := (A.graph B hB).target e
    p.1 = q.1 ∧ q.2 ∈ A.adj p.2 := by
  obtain ⟨i, rfl⟩ := ((B.attach G.diagram).cutEdges (A.packet B hB).rule
    (fun _ => A.owner) (fun _ => id) (A.aligned B) ()).surjective e
  exact A.support i.val

theorem arity (p : Cell h × A.Space) :
    (A.graph B hB).arity p ≤ exterior (B.attach G.diagram) A.owner p + Packing.degree A.supply p :=
  (B.attach G.diagram).arity_replaced (A.packet B hB).rule (fun _ => A.owner) (fun _ => id)
    (A.aligned B) () p

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
end

/-! # Total load and squared load after restoring bounded degree -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V W : Type} [Fintype V] {f : V → W}

private theorem push_inj (hf : Function.Injective f) (l : V → ℝ) (v : V) :
    push f l (f v) = l v := by simp [push, hf.eq_iff]

private theorem push_zero (l : V → ℝ) {w : W} (hw : w ∉ Set.range f) :
    push f l w = 0 := by
  have hn v : f v ≠ w := fun h => hw ⟨v, h⟩
  simp [push, hn]

private theorem push_sq (hf : Function.Injective f) (l : V → ℝ) (w : W) :
    (push f l w) ^ 2 = push f (fun v => (l v) ^ 2) w := by
  by_cases h : w ∈ Set.range f
  · obtain ⟨v, rfl⟩ := h
    rw [push_inj hf, push_inj hf]
  · rw [push_zero _ h, push_zero _ h]; norm_num

namespace HostNet.Restore

variable {F T : Type} [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)

/-- Charge every parked member and all incident supply bits, also when
coarsening makes some of those bits internal to a site. -/
def charge (p : Cell h × A.Space) := push A.toFrozen L.charge p + Packing.degree A.supply p

theorem charge_nonneg (p : Cell h × A.Space) : 0 ≤ A.charge p :=
  add_nonneg (push_nonneg _ _ L.nonneg _) (Nat.cast_nonneg _)

theorem exterior_covers (B : Border F T a b x y)
    (cap : ∀ t, ((B.attach G.diagram).arity (.inr t) : ℝ) ≤ L.charge t)
    (p : Cell h × A.Space) : exterior (B.attach G.diagram) A.owner p ≤ push A.toFrozen L.charge p := by
  let H := B.attach G.diagram
  let f : slots a ⊕ slots b → T :=
    Sum.elim (fun i => (B.src.symm (.inl i)).1) (fun j => (B.dst.symm (.inl j)).1)
  have hf : portEnd H = Sum.inr ∘ f := by funext q; cases q <;> rfl
  have bound (t : T) : push f (fun _ => 1) t ≤ L.charge t := by
    have hi := site_arity H id (.inr t)
    rw [port_load, hf] at hi
    have bit : push f (fun _ => 1) t ≤ (H.arity (.inr t) : ℝ) := by
      rw [show (H.arity (.inr t) : ℝ) = push id (fun i => (H.arity i : ℝ)) (.inr t)
        by exact (push_inj Function.injective_id (fun i => (H.arity i : ℝ)) (.inr t)).symm, hi]
      have eq : push (id ∘ Sum.inr ∘ f) (fun _ => 1) (Sum.inr t : H.V) =
          push f (fun _ => 1) t := by simp only [push, Function.comp_apply, id_eq, Sum.inr.injEq]
      rw [eq]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact bit.trans (cap t)
  change (exterior H A.owner p : ℝ) ≤ _
  rw [port_load, hf]
  change push (A.toFrozen ∘ f) (fun _ => 1) p ≤ _
  rw [← push_comp]
  exact push_le_push A.toFrozen bound p

theorem charge_covers [Field F] (B : Border F T a b x y) (he : L.tensor = B.tensor)
    (cap : ∀ t, ((B.attach G.diagram).arity (.inr t) : ℝ) ≤ L.charge t)
    (p : Cell h × A.Space) : (A.graph B he).arity p ≤ A.charge p := by
  have outside := A.exterior_covers B cap p
  have := Nat.cast_le (α := ℝ) |>.mpr (A.arity B he p)
  rw [Nat.cast_add] at this
  exact this.trans (add_le_add_left outside _)

theorem mass :
    ∑ p, A.charge p ≤ 2 * G.X +
      (1 + 2 * (Detour.steps (Tether.width D r s) + Nat.clog 2 s)) * L.Z := by
  have hc : Fintype.card G.diagram.E = G.X := by
    simp [X, Fintype.card_congr G.units.bits]
  rw [show (∑ p, A.charge p) = ∑ t, L.charge t + 2 * Fintype.card A.Wires by
    simp only [charge, sum_add_distrib, sum_push, ← Nat.cast_sum, sum_degree, Nat.cast_mul, Nat.cast_ofNat]]
  unfold Wires
  rw [Fintype.card_sum, Tether.Plan.cardinality, hc, Nat.cast_add, Nat.cast_mul, Nat.cast_add]
  have ht := mul_le_mul_of_nonneg_left L.tethers
    (show (0 : ℝ) ≤ Detour.steps (Tether.width D r s) + Nat.clog 2 s by positivity)
  have hp := L.reserve_nonneg
  unfold Fringe.Z at *
  linarith [L.reserve_nonneg]

omit [Fintype T] in
theorem core_degree (p : Cell h × A.Space) :
    (Packing.degree A.oldCore p : ℝ) = push A.toCore (fun v => (Packing.degree G.pair v : ℝ) * u) p := by
  let pair (e : G.diagram.E) := (G.units.place (G.diagram.source e), G.units.place (G.diagram.target e))
  have hh (z : G.V × Cell h) : Packing.degree pair z = Packing.degree G.pair z * u := by
    rw [← degree_bundle G.pair u z, degree_sum, degree_sum]
    exact Fintype.sum_equiv G.units.bits _ _ (fun e =>
      congrArg (arityCost z) (Prod.ext (G.units.left e) (G.units.right e)))
  change (Packing.degree (fun e => Prod.map A.toCore A.toCore (pair e)) p : ℝ) = _
  simp only [degree_map, hh, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_mul, push]

private def light (p : Cell h × A.Space) :=
  (Packing.degree A.oldCore p : ℝ) + Packing.degree A.plan.cold p

private theorem light_bound (B : ℝ) (hb : 0 ≤ B) (host : G.Bounded 3 D B)
    (p : Cell h × A.Space) : A.light p ≤ 3 * B := by
  have hc : (Packing.degree A.oldCore p : ℝ) ≤ B := by
    rw [core_degree]
    by_cases hx : p ∈ Set.range A.toCore
    · obtain ⟨⟨v, i⟩, rfl⟩ := hx
      rw [push_inj A.core_injective]
      exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
        ((G.core_le_load v i).trans (host.2.2 v i))
    · rw [push_zero _ hx]; exact hb
  unfold light
  linarith [A.cold_max B hb host p]

private theorem parts (p : Cell h × A.Space) :
    A.charge p = push A.toFrozen L.charge p + Packing.degree A.plan.hot p + A.light p := by
  simp only [charge, light, supply, Tether.Plan.supply, degree_partition, Nat.cast_add]
  ring

theorem maximum (B Q : ℝ) (hb : 0 ≤ B) (hq : 0 ≤ Q)
    (host : G.Bounded 3 D B) (hQ : ∀ t, L.charge t ≤ Q) (p : Cell h × A.Space) :
    A.charge p ≤ 3 * (B + Q) := by
  have hf : push A.toFrozen L.charge p ≤ Q := by
    by_cases h : p ∈ Set.range A.toFrozen
    · obtain ⟨t, rfl⟩ := h
      rw [push_inj A.frozen_injective]
      exact hQ _
    · rw [push_zero _ h]; exact hq
  rw [parts]
  linarith [A.hot_max Q hq hQ p, A.light_bound B hb host p]

/-- Full-degree routing contributes only a light-arity term. The large
frozen square budget is multiplied only by the short outlet depth. -/
theorem squares (B : ℝ) (hb : 0 ≤ B) (host : G.Bounded 3 D B) :
    ∑ p, (A.charge p) ^ 2 ≤ 3 * (1 + 4 * Nat.clog 2 s) * (∑ t, (L.charge t) ^ 2) +
      9 * B * ∑ p, A.charge p := by
  have point (p : Cell h × A.Space) : (A.charge p) ^ 2 ≤
      3 * ((push A.toFrozen L.charge p) ^ 2 + (Packing.degree A.plan.hot p : ℝ) ^ 2) + 9 * B * A.charge p := by
    let x := push A.toFrozen L.charge p
    let y : ℝ := Packing.degree A.plan.hot p
    let z := A.light p
    have hx : 0 ≤ x := push_nonneg _ _ L.nonneg _
    have hy : 0 ≤ y := Nat.cast_nonneg _
    have hz : 0 ≤ z := by unfold z light; positivity
    have he : A.charge p = x + y + z := A.parts p
    have ht : z ≤ 3 * B := A.light_bound B hb host p
    change (A.charge p) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2) + 9 * B * A.charge p
    rw [he]
    nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z),
      mul_nonneg hb hx, mul_nonneg hb hy, mul_le_mul_of_nonneg_right ht hz]
  have := sum_le_sum (fun p (_ : p ∈ univ) => point p)
  simp only [sum_add_distrib, ← mul_sum, push_sq A.frozen_injective, sum_push] at this
  linarith [A.hot_squares]

omit [Fintype T] in
private theorem repeated (b : ℝ) (units : b ≤ u) (contacts : ∀ i, b ≤ G.parallelBits i)
    (e : A.Wires) : b ≤ Fintype.card {i // A.supply i = A.supply e} := by
  let : DecidableEq (G.V × Cell h) := Classical.typeDecidableEq _
  rcases e with (⟨k, i⟩ | ⟨k, i⟩) | e
  · refine (contacts i).trans (Nat.cast_le.mpr ?_)
    unfold parallelBits
    let t (j : {j // L.tensor j = L.tensor i ∧ G.far j = G.far i}) :
        {e // A.supply e = A.supply (.inl (.inl (k, i)))} := ⟨.inl (.inl (k, j.val)), by
      have hh := (A.outlet _ _ j.property.1).mpr j.property.2
      simp only [supply, Tether.Plan.supply, Sum.elim_inl, Tether.Plan.cold, Detour.Switch.route,
        Tether.Plan.ends, plan, j.property.1, j.property.2, hh]⟩
    exact Fintype.card_le_of_injective t (by intro j l h; simpa [t, Subtype.ext_iff] using h)
  · refine (contacts i).trans (Nat.cast_le.mpr ?_)
    unfold parallelBits
    let t (j : {j // L.tensor j = L.tensor i ∧ G.far j = G.far i}) :
        {e // A.supply e = A.supply (.inl (.inr (k, i)))} := ⟨.inl (.inr (k, j.val)), by
      have hh := (A.outlet _ _ j.property.1).mpr j.property.2
      simp only [supply, Tether.Plan.supply, Sum.elim_inl, Sum.elim_inr, Tether.Plan.hot,
        Tether.Plan.climb, plan, j.property.1, j.property.2, hh]⟩
    exact Fintype.card_le_of_injective t (by intro j l h; simpa [t, Subtype.ext_iff] using h)
  · let t (j : Fin u) : {i // A.supply i = A.supply (.inr e)} :=
      ⟨.inr (G.units.bits.symm ((G.units.bits e).1, j)), by
        simp only [supply, Sum.elim_inr, oldCore, G.units.left, G.units.right, Equiv.apply_symm_apply]⟩
    have hi : Function.Injective t := by intro j l he; simpa [t, Subtype.ext_iff] using he
    refine units.trans (Nat.cast_le.mpr ?_)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective t hi

/-- Unoccupied sites have zero charge. Every other site carries at
least one whole original bundle or one surviving frozen member. -/
theorem floor (b : ℝ) (units : b ≤ u) (contacts : ∀ i, b ≤ G.parallelBits i)
    (frozen : ∀ t, b ≤ L.charge t) (p : Cell h × A.Space) :
    A.charge p = 0 ∨ b ≤ A.charge p := by
  unfold charge
  by_cases hf : p ∈ Set.range A.toFrozen
  · obtain ⟨t, rfl⟩ := hf
    rw [push_inj A.frozen_injective]
    exact .inr ((frozen t).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  rw [push_zero _ hf, zero_add]
  by_cases ha : ∃ e, (A.supply e).1 = p ∨ (A.supply e).2 = p
  · obtain ⟨e, he⟩ := ha
    refine .inr ((A.repeated b units contacts e).trans (Nat.cast_le.mpr ?_))
    rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, degree_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : A.supply i = A.supply e
    · rcases he with he|he <;> simp [h, arityCost, he]
    · simp [h]
  · push Not at ha
    left
    simp [degree_sum, arityCost, (ha _).1, (ha _).2]

end HostNet.Restore
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Original tether multiplicities are lower bounds after cutting -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Freeze
open scoped Classical

variable {F : Type} {a b : Wire} {G : Diagram F a b} (Z : Freeze G)

private theorem parallel_tether (i : slots Z.x ⊕ slots Z.y) (e : G.E)
    (hs : G.source e = G.source (Z.tether i)) (ht : G.target e = G.target (Z.tether i)) :
    ∃ j, Z.tether j = e ∧ Z.border.tensor j = Z.border.tensor i ∧
      portEnd Z.core j = portEnd Z.core i := by
  cases i with
  | inl i =>
    have h : Z.frozen (G.target e) := ht.symm ▸ (Z.input i).property
    obtain ⟨j, hj⟩ := Z.input.surjective ⟨e, h⟩
    have eq : Z.tether (.inl j) = e := congrArg Subtype.val hj
    exact ⟨.inl j, eq, Subtype.ext ((congrArg G.target eq).trans ht),
      Subtype.ext ((congrArg G.source eq).trans hs)⟩
  | inr i =>
    have h : Z.frozen (G.source e) := hs.symm ▸ (Z.output i).property
    obtain ⟨j, hj⟩ := Z.output.surjective ⟨e, h⟩
    have eq : Z.tether (.inr j) = e := congrArg Subtype.val hj
    exact ⟨.inr j, eq, Subtype.ext ((congrArg G.source eq).trans hs),
      Subtype.ext ((congrArg G.target eq).trans ht)⟩

namespace Frame
variable {V : Type} [Fintype V] {h u : ℕ} {Z}
    (H : Z.Frame V h) (hu : 0 < u) (hd : Z.Divisible u)
    (L : Fringe Z.x Z.y Z.Fixed) (hL : L.tensor = Z.border.tensor)

theorem host_parallel
    (hw : ∀ v w, u ∣ Fintype.card {e // G.source e = v ∧ G.target e = w})
    (i : slots Z.x ⊕ slots Z.y) : u ≤ (H.host hu hd L hL).parallelBits i := by
  let Q := H.host hu hd L hL
  let W := {e // G.source e = G.source (Z.tether i) ∧ G.target e = G.target (Z.tether i)}
  have : Nonempty W := ⟨⟨Z.tether i, rfl, rfl⟩⟩
  have lower : u ≤ Fintype.card W := Nat.le_of_dvd Fintype.card_pos (hw _ _)
  refine lower.trans ?_
  choose j he ht hc using fun e : W => Z.parallel_tether i e.val e.property.1 e.property.2
  have far (e : W) : Q.far (j e) = Q.far i :=
    congrArg (fun v : Z.Core => H.place v.val) (hc e)
  let f (e : W) : {p // L.tensor p = L.tensor i ∧ Q.far p = Q.far i} :=
    ⟨j e, by rw [hL]; exact ht e, far e⟩
  have inj : Function.Injective f := by
    intro e e' eq
    exact Subtype.ext ((he e).symm.trans
      ((congrArg (fun p => Z.tether p.val) eq).trans (he e')))
  unfold HostNet.parallelBits
  convert! Fintype.card_le_of_injective f inj using 2

end Frame
end OAI.LinearAlgebra.MatrixExponent.Packing.Freeze
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Packing.HostReset -/
section
/-!
# The result of resetting a host

Group-prefixed endpoints keep distinct blocks independent. The common
host contains both core links and possible tethers. Width is measured
in the same unit before and after the reset.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Packing

variable {V U : Type} [Fintype V] [Fintype U] {h : ℕ}

structure ResetResult (F : Type) [Field F] (a : ℕ) (N : V → Finset V)
    (src dst : U → V) (ix : U → Cell h) (l : V → Cell h → ℝ)
    (u B W : ℝ) (H D : ℕ) where
  vertex : Type
  wire : Type
  [fv : Fintype vertex]
  [fw : Fintype wire]
  core : vertex → Finset vertex
  full : vertex → Finset vertex
  core_symm : ∀ v w, w ∈ core v → v ∈ core w
  full_symm : ∀ v w, w ∈ full v → v ∈ full w
  sub : ∀ v, core v ⊆ full v
  core_degree : ∀ v, (core v).card ≤ 3
  full_degree : ∀ v, (full v).card ≤ D
  positions : Fintype.card vertex ≤ H * 2 ^ (h - a) * Fintype.card V
  le : a ≤ h
  mix : Cell h ≃ₗ[ZMod 2] Cell h
  owner : V × Cell h → Cell a × vertex
  origin : vertex → V
  uniform : ∃ (Y : Type) (_ : Fintype Y) (e : vertex ≃ V × Y), ∀ t, (e t).1 = origin t
  group : ∀ p, (owner p).1 = ancestor le (mix p.2)
  origin_owner : ∀ p, origin (owner p).2 = p.1
  tether : ∀ v z, z ∈ N v → ∀ x, (owner (z, x)).2 ∈ full (owner (v, x)).2
  supply : wire → (Cell a × vertex) × (Cell a × vertex)
  support : ∀ e, (supply e).1.1 = (supply e).2.1 ∧ (supply e).2.2 ∈ core (supply e).1.2
  active : ∀ e t, ∃ q, src q = origin (cond t (supply e).2 (supply e).1).2 ∨
    dst q = origin (cond t (supply e).2 (supply e).1).2
  rule : Spectral.Packet.Rule F (fun i => (owner (src i, ix i), owner (dst i, ix i)))
    (fun _ : Unit => supply)
  cost : Fintype.card wire * u ≤ W * (Fintype.card V * (2 : ℝ) ^ a * B + ∑ v, ∑ x, l v x)
  load : ∀ p, push owner (Function.uncurry l) p + degree supply p * u ≤ 89 * B

attribute [instance] ResetResult.fv ResetResult.fw

/-- Undo the normalization by a single base's capacity. -/
noncomputable def ResetResult.unscale {F : Type} [Field F] {a H D : ℕ} {N : V → Finset V}
    {src dst : U → V} {ix : U → Cell h} {l : V → Cell h → ℝ} {u B W : ℝ} (hb : 0 < B)
    (G : ResetResult F a N src dst ix (fun v x => l v x / B) (u / B) 1 W H D) :
    ResetResult F a N src dst ix l u B W H D := by
  refine { G with cost := ?_, load := ?_ }
  · have hc := G.cost
    simp only [mul_one, ← Finset.sum_div] at hc
    calc
      _ = (Fintype.card G.wire : ℝ) * (u / B) * B := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc hb.le).trans_eq (by field_simp)
  · intro p
    have hc := G.load p
    rw [show Function.uncurry (fun v x => l v x / B) = fun p => Function.uncurry l p / B from rfl,
      push_div, ← mul_div_assoc, ← add_div, mul_one, div_le_iff₀ hb] at hc
    exact hc

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# The reset as an exact wire packet

Good contacts use the fixed reserved links. Exceptional ones have their
own paths in the contact trees. All sites project to a group and a slot
in the common trivalent host.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Schedule

open Finset
open scoped Classical

variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
variable {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ}
variable (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
variable (D : Z.Dispatch o w) (R : Rotor F Y w)

-- Freeze the same finite enumeration as the delivery packet.
instance {P U' X W : Type} [Fintype P] [Fintype X] [Fintype U']
    {leaf : P → X} {point : U' → Bool → P} {good : U' → Prop}
    {edge : U' → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
    {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l' : P → ℝ}
    (p : Delivery leaf point good edge outLeaf cap Y w out l' u) :
    Fintype (p.Wires R) := inferInstance

abbrev Space (V : Type) (h a L : ℕ) := R.Host (Site V (h - a)) L

def terminal (p : V × Cell h) := ((Z.leaf p).drop a, D.terminal p)

def owner (p : V × Cell h) : Cell a × Space R V h a L :=
  (Z.group p.2, R.input (Z.terminal D p))

def mainPlace (x : Site V h × R.Hardware) : Cell a × Space R V h a L :=
  (x.1.group a, Sum.inl (x.1.drop a, x.2))

def treePlace (x : Cell a × Detour.Hub (Site V (h - a) × Fin Y) L) : Cell a × Space R V h a L :=
  (x.1, R.hub x.2)

theorem place_source (q : {i // Z.good i}) (t : Bool) :
    mainPlace R (D.source R q t) = Z.owner (L := L) D R (T.point q.val t) := by
  exact Prod.ext (Z.group_end _ t) rfl

variable (sw : Detour.Switch (Site V (h - a) × Fin Y) L)
variable (ok : ∀ i : U, Z.terminal D (T.point i true) ∈ sw.near (Z.terminal D (T.point i false)))

abbrev Exceptional := {i : U // ¬Z.good i}
abbrev Wires := D.Wires R ⊕ (Fin (Detour.steps L) × Z.Exceptional)

def treeRoute := sw.route (fun i : Z.Exceptional => Z.group (T.ix i.val))
  (fun i t => Z.terminal D (T.point i.val t)) (fun i => ok i.val)

def supply : Z.Wires (L := L) D R → (Cell a × Space R V h a L) × (Cell a × Space R V h a L) :=
  Sum.elim (fun e => Prod.map (mainPlace R) (mainPlace R) (D.supply R e))
    (fun e => Prod.map (treePlace R) (treePlace R) (Z.treeRoute D sw ok e))

def rule :
    Spectral.Packet.Rule F (fun i => (Z.owner D R (T.point i false), Z.owner D R (T.point i true)))
      (fun _ : Unit => Z.supply D R sw ok) := by
  have hf := D.deployRule R
  have hp := hf.place (mainPlace (V := V) (h := h) (a := a) (L := L) R)
  apply Spectral.Packet.Rule.partition Z.good
  · exact hp.congr (by simp only [Z.place_source]) rfl
  · exact (sw.rule (fun i : Z.Exceptional => Z.group (T.ix i.val))
      (fun i t => Z.terminal D (T.point i.val t)) (fun i => ok i.val) F).place (treePlace R)

theorem supported (e : Z.Wires (L := L) D R) :
    let z := Z.supply D R sw ok e
    z.1.1 = z.2.1 ∧ z.2.2 ∈ R.links sw (peer o) z.1.2 := by
  cases e with
  | inl e =>
    refine ⟨D.same_group R (Site.group a) (fun i _ => ?_) e, R.links_net sw _ ?_⟩
    · rw [Z.group_end, Z.group_end]
    · exact D.supply_mem R (Site.drop a) (peer o) (fun q => D.peer_relative q false) e
  | inr e =>
    have ha := sw.route_adj (fun i : Z.Exceptional => Z.group (T.ix i.val))
      (fun i t => Z.terminal D (T.point i.val t)) (fun i => ok i.val) e
    exact ⟨ha.1, R.links_detour sw _ ha.2⟩

end OAI.LinearAlgebra.MatrixExponent.Packing.Schedule
end

/-! # Incidence budget on the permutation hardware -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

private theorem add_degree {S A B : Type} [Fintype A] [Fintype B]
    (f : A → S × S) (g : B → S × S) (v : S) :
    degree (Sum.elim f g) v = degree f v + degree g v := by
  rw [degree_sum, degree_sum, degree_sum, Fintype.sum_sum_type]
  rfl

variable {F : Type} [Field F] {Y w n : ℕ} (R : Rotor F Y w)

namespace Rotor

private theorem walk_inj (t : Bool) (i : Fin Y) (j : Fin w) {k l : ℕ}
    (hk : k ≤ Nat.clog 2 w + 1) (hl : l ≤ Nat.clog 2 w + 1)
    (he : R.walk t i j k = R.walk t i j l) : k = l := by
  cases k <;> cases l
  · rfl
  · cases he
  · cases he
  · rename_i k l
    have eq : Tree.climb j k = Tree.climb j l := by simpa [walk] using he
    exact congrArg (fun a => a.val + 1)
      (Tree.climb_injective j (a₁ := ⟨k, by omega⟩) (a₂ := ⟨l, by omega⟩) eq)

private theorem layer_degree (v : R.Hardware) :
    Packing.degree (R.layerEdge (n := n)) v ≤ 3 * n := by
  rw [degree_sum, Fintype.sum_sigma]
  calc
    _ ≤ ∑ _i : Fin n, 3 := by
      apply sum_le_sum
      intro i _
      rcases v with v | v
      · have ht : (∑ e, if R.pos e = v then 1 else 0) ≤ 3 := by
          simpa only [sum_boole, Nat.cast_id, Fintype.card_subtype] using R.degree v
        simp only [Fintype.sum_sum_type] at ht
        simp only [arityCost, layerEdge, edge, Sum.inl.injEq, sum_add_distrib]
        omega
      · simp [arityCost, layerEdge]
    _ = _ := by simp [mul_comm]

variable {A : Type} [Fintype A] (p q : A → Fin Y) (lane : A → Fin n × Fin w)

/-- A path visits each vertex at most once, hence contributes at most
two incidences there. -/
private theorem path_degree (t : Bool) (v : R.Hardware) :
    Packing.degree (R.pathEdge t p lane) v ≤ 2 * Fintype.card A := by
  let : DecidableEq R.Hardware := Classical.typeDecidableEq _
  have once (a : A) (k : ℕ) (hk : k ≤ 1) :
      (∑ j : Fin (Nat.clog 2 w + 1), if R.walk t (p a) (lane a).2 (j.val + k) = v then 1 else 0) ≤ 1 := by
    rw [sum_boole, Nat.cast_id]
    apply card_le_one.mpr
    intro i hi j hj
    have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    exact Fin.ext (Nat.add_right_cancel (R.walk_inj _ _ _ (by omega) (by omega) he))
  rw [degree_sum, Fintype.sum_prod_type, sum_comm]
  calc
    _ ≤ ∑ _a : A, 2 := by
      refine sum_le_sum fun a _ => ?_
      simp only [arityCost, pathEdge, sum_add_distrib]
      exact Nat.add_le_add (once a 0 (by decide)) (once a 1 le_rfl)
    _ = _ := by simp [mul_comm]

theorem supply_degree (v : R.Hardware) :
    Packing.degree (R.supply p q lane) v ≤ 3 * n + 4 * Fintype.card A := by
  rw [supply, add_degree, add_degree]
  have := R.layer_degree (n := n) v
  have := R.path_degree p lane false v
  have := R.path_degree q lane true v
  omega

end Rotor

namespace Delivery

variable {P U X W : Type} [Fintype P] [Fintype U] [Fintype X]
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}
  (d : Delivery leaf point good edge outLeaf cap Y w out l u)

private theorem degree_inside (x : X) (v : R.Hardware) :
    degree (d.inside R) (x, v) = degree (R.supply (d.inputAt x) (d.outputAt x) (d.lane x)) v := by
  let : DecidableEq R.Hardware := Classical.typeDecidableEq _
  rw [degree_sum, degree_sum, Fintype.sum_sigma, sum_eq_single x]
  · simp only [inside, arityCost, Prod.mk.injEq, true_and]
    exact sum_congr rfl (fun _ _ => by congr 1)
  · intro y _ hy
    simp [inside, arityCost, hy]
  · simp

omit [Fintype X] in
private theorem degree_links (x : X) (v : R.Hardware) :
    degree (fun q => (d.target R q false, d.target R q true)) (x, v) ≤
      Fintype.card (GoodEnd leaf point good x) := by
  let : DecidableEq (X × R.Hardware) := Classical.typeDecidableEq _
  have hb : (∑ q : {i // good i}, ∑ t : Bool, if leaf (point q.val t) = x then 1 else 0) =
      Fintype.card (GoodEnd leaf point good x) := by
    rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  have h (q : {i // good i}) (t : Bool) :
      (if d.target R q t = (x, v) then 1 else 0) ≤ if leaf (point q.val t) = x then 1 else 0 := by
    by_cases ht : d.target R q t = (x, v)
    · have he : leaf (point q.val t) = x := congrArg Prod.fst ht
      simp [he, ht]
    · simp [ht]
  rw [degree_sum, ← hb]
  apply sum_le_sum
  intro q _
  rw [Fintype.sum_bool, add_comm]
  unfold arityCost
  exact Nat.add_le_add (h q false) (h q true)

/-- Bound both endpoints of all supply wires on each absolute host site.
This includes repeated incidences and both ends of a loop. -/
theorem incidence (hY : 0 < Y) (hw : 0 < w) (x : X × R.Hardware) :
    degree (d.supply R) x ≤ 8 * (d.layers x.1 * Y * w) := by
  obtain ⟨x, v⟩ := x
  rw [supply, add_degree, degree_inside]
  have hi := R.supply_degree (d.inputAt x) (d.outputAt x) (d.lane x) v
  have hd := degree_links R d x v
  have he := d.card_ends x
  have hl : d.layers x ≤ d.layers x * Y * w :=
    (Nat.le_mul_of_pos_right _ hY).trans (Nat.le_mul_of_pos_right _ hw)
  change _ ≤ 8 * (d.layers x * Y * w)
  omega

end Delivery
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Per-site bounds on loads and wires in the reset packet -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Schedule

open Finset
open scoped Classical

variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
variable {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ}
variable (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
variable (D : Z.Dispatch o w) (R : Rotor F Y w)

private def dest (p : V × Cell h) := (Z.group p.2, Z.terminal D p)

private theorem leaf_of_dest {p q : V × Cell h} (e : Z.dest D p = Z.dest D q) :
    Z.leaf p = Z.leaf q := by
  apply Site.group_drop (Z.leaf_depth p) (Z.leaf_depth q)
  · rw [Z.leaf_group, Z.leaf_group]
    exact congrArg Prod.fst e
  · exact congrArg (fun z => z.2.1) e

private theorem leaf_bound {X : Type} (f : V × Cell h → X)
    (he : ∀ p q, f p = f q → Z.leaf p = Z.leaf q) (x : X) :
    push f (Function.uncurry l) x ≤ 3 := by
  by_cases h : ∃ p, f p = x
  · obtain ⟨p, rfl⟩ := h
    refine le_trans ?_ ((Z.at_leaf (Z.leaf p)).trans (by norm_num))
    unfold push
    apply sum_le_sum
    intro q _
    by_cases hc : f q = f p
    · rw [if_pos hc, if_pos (he _ _ hc)]
    · rw [if_neg hc]
      split_ifs <;> first | exact (Z.sizes _ _).1 | exact le_rfl
  · push Not at h
    simp [push, h]

theorem owner_load (p : Cell a × Space R V h a L) :
    push (Z.owner D R) (Function.uncurry l) p ≤ 3 := by
  apply Z.leaf_bound
  intro q r he
  apply Z.leaf_of_dest D
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  exact Prod.ext h₁ (R.input_injective h₂)

private theorem core_load (z : Cell a × (Site V (h - a) × Fin Y)) :
    degree (fun i => (Z.dest D (T.point i false), Z.dest D (T.point i true))) z * u ≤ 3 := by
  rw [degree_push (fun i t => Z.dest D (T.point i t))]
  change push (Z.dest D ∘ Function.uncurry T.point) _ _ ≤ _
  rw [← push_comp]
  exact (push_le_push (Z.dest D) (fun p => Z.mass p.1 p.2) z).trans
    (Z.leaf_bound _ (fun _ _ => Z.leaf_of_dest D) z)

private theorem main_degree (hY : 0 < Y) (hw : 0 < w) (z : Cell a × Space R V h a L) :
    degree (fun e => Prod.map (mainPlace R) (mainPlace R) (D.supply R e)) z * u ≤ 80 := by
  apply degree_le_map (D.supply R) (mainPlace R) (fun x => a ≤ x.1.depth) u 80 (by norm_num)
  · intro x
    have cost {i n : ℕ} (hi : i ≤ 8 * (n * Y * w)) (hn : (n : ℝ) * Y * w * u ≤ 10) :
        (i : ℝ) * u ≤ 80 := by
      have hc : (i : ℝ) ≤ 8 * ((n : ℝ) * Y * w) := by exact_mod_cast hi
      linarith only [mul_le_mul_of_nonneg_right hc Z.width.le, hn]
    exact cost (D.incidence R hY hw x) (D.cost x.1)
  · intro x hx
    have hempty : IsEmpty (GoodEnd Z.leaf T.point Z.good x.1) :=
      ⟨fun p => hx (p.property ▸ Z.leaf_depth _)⟩
    simpa only [D.empty x.1 hempty, zero_mul, mul_zero, Nat.le_zero] using D.incidence R hY hw x
  · intro x hx y hy he
    obtain ⟨hg, he'⟩ := Prod.mk.inj he
    obtain ⟨hd, hr⟩ := Prod.mk.inj (Sum.inl.inj he')
    exact Prod.ext (Site.group_drop hx hy hg hd) hr

variable (sw : Detour.Switch (Site V (h - a) × Fin Y) L)
variable (ok : ∀ i : U, Z.terminal D (T.point i true) ∈ sw.near (Z.terminal D (T.point i false)))

private theorem tree_degree (z : Cell a × Space R V h a L) :
    degree (fun e => Prod.map (treePlace R) (treePlace R) (Z.treeRoute D sw ok e)) z * u ≤ 6 := by
  apply degree_le_map _ _ (fun _ => True) _ _ (by norm_num)
  · intro p
    let v := (p.1, Detour.owner p.2)
    let f i := (Z.dest D (T.point i false), Z.dest D (T.point i true))
    let e : Z.Exceptional ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
    have ht : degree (Z.treeRoute D sw ok) p ≤ 2 * degree (f ∘ e) v :=
      sw.route_degree (fun i : Z.Exceptional => Z.group (T.ix i.val))
        (fun i t => Z.terminal D (T.point i.val t)) (fun i => ok i.val) p
    have hi : (degree (Z.treeRoute D sw ok) p : ℝ) ≤ 2 * degree f v := by
      exact_mod_cast ht.trans (Nat.mul_le_mul_left 2 (degree_select f e v))
    have hc : degree f v * u ≤ 3 := Z.core_load D v
    linarith only [mul_le_mul_of_nonneg_right hi Z.width.le, hc]
  · simp
  · intro x _ y _ he
    obtain ⟨hg, hx⟩ := Prod.mk.inj he
    exact Prod.ext hg (R.hub_injective hx)

theorem incidence (hY : 0 < Y) (hw : 0 < w) (p : Cell a × Space R V h a L) :
    degree (Z.supply D R sw ok) p * u ≤ 86 := by
  rw [supply, degree_partition, Nat.cast_add, add_mul]
  linarith only [Z.main_degree D R hY hw p, Z.tree_degree D R sw ok p]

def origin : Space R V h a L → V :=
  Sum.elim (fun z => z.1.1) (fun z => z.1.1.1)

/-- No core wiring is introduced at a frozen host position. -/
theorem active (e : Z.Wires (L := L) D R) (t : Bool) :
    ∃ q b, (T.point q b).1 =
      origin R (cond t (Z.supply D R sw ok e).2 (Z.supply D R sw ok e).1).2 := by
  rcases e with (⟨x, e⟩ | q) | ⟨i, q⟩
  · have hn : Nonempty (GoodEnd Z.leaf T.point Z.good x) := by
      rcases e with e | e | e
      · exact ⟨e.2⟩
      · by_contra h
        have he := D.empty x (not_nonempty_iff.mp h)
        have := e.1.isLt
        omega
      · exact ⟨e.2⟩
    obtain ⟨p⟩ := hn
    have hp := congrArg Prod.fst p.property
    refine ⟨p.val.1.val, p.val.2, ?_⟩
    cases t <;> exact hp
  · exact ⟨q.val, t, by cases t <;> rfl⟩
  · have hub (s : Detour.Hub (Site V (h - a) × Fin Y) L) :
        origin R (R.hub s) = (Detour.owner s).1.1 := by cases s <;> rfl
    have path (n : ℕ) :
        ∃ b, (T.point q.val b).1 = origin R (R.hub (sw.path (ok q.val) n)) := by
      rw [hub, sw.path_owner]
      split_ifs
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    refine ⟨q.val, ?_⟩
    cases t
    · exact path i.val
    · exact path (i.val + 1)

end OAI.LinearAlgebra.MatrixExponent.Packing.Schedule
end

/-! # Total core width after the degree reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Schedule

open Finset
open scoped Classical

variable {V A U F : Type} [Fintype V] [Fintype U] [Field F] {h a k Y w L : ℕ}
variable {T : Demands V A U h} {N : V → Finset V} {d : V → V → ℕ}
variable {l : V → Cell h → ℝ} {u g ε : ℝ}
variable (Z : Schedule T N d a k l u g ε) {o : Z.Plugs Y}
variable (D : Z.Dispatch o w) (R : Rotor F Y w)

/-- Width is measured relative to the capacity of one base. -/
theorem total_cost (c : ℝ) (hc : 0 ≤ c) (hR : (Fintype.card R.E : ℝ) ≤ c * Y * w)
    (he : Detour.steps L * ε ≤ 1) :
    (Fintype.card (Z.Wires (L := L) D R) : ℝ) * u ≤
      (40 * (c + 2 * (Nat.clog 2 w + 1) + 1) + 1) *
        (Fintype.card V * (2 : ℝ) ^ a + ∑ v, ∑ x, l v x) := by
  let A := (univ : Finset (Σ v, Cell (Z.base v))).image (baseSite Z.base Z.depth)
  have act i (hi : Z.good i) t : Z.leaf (T.point i t) ∈ A := by
    rw [Z.routes i hi t]
    exact mem_image_of_mem _ (mem_univ _)
  let M := ∑ v, ∑ x, l v x
  have hM : 0 ≤ M := sum_nonneg fun v _ => sum_nonneg fun x _ => (Z.sizes v x).1
  let X := Fintype.card V * (2 : ℝ) ^ a
  have hX : 0 ≤ X := by unfold X; positivity
  have count : (A.card : ℝ) ≤ 4 * (X + M) := calc
    _ ≤ (Fintype.card (Σ v, Cell (Z.base v)) : ℝ) := Nat.cast_le.mpr card_image_le
    _ ≤ 2 * X + 4 * M := by
      simp only [Fintype.card_sigma, card_cell, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
      simpa only [X, M, mul_assoc] using Z.count
    _ ≤ _ := by linarith
  let C : ℝ := c + 2 * (Nat.clog 2 w + 1) + 1
  have hC : 0 ≤ C := by unfold C; positivity
  have hr : (Fintype.card (D.Wires R) : ℝ) * u ≤ 40 * C * (X + M) := calc
    _ ≤ 10 * C * A.card := D.width_le R c hc Z.width.le hR A act
    _ ≤ 10 * C * (4 * (X + M)) := mul_le_mul_of_nonneg_left count (by positivity)
    _ = _ := by ring
  have ex : (Fintype.card Z.Exceptional : ℝ) * u ≤ ε * M := by
    have hy := Z.exceptional
    unfold Exceptional
    rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const, sum_filter]
    simpa only [ite_not] using hy
  have hd : (Detour.steps L : ℝ) * (Fintype.card Z.Exceptional : ℝ) * u ≤ X + M := calc
    _ ≤ (Detour.steps L : ℝ) * (ε * M) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ex (by positivity)
    _ ≤ M := by rw [← mul_assoc]; exact mul_le_of_le_one_left hM he
    _ ≤ X + M := le_add_of_nonneg_left hX
  change _ ≤ (40 * C + 1) * (X + M)
  unfold Wires
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, add_mul]
  linarith

end OAI.LinearAlgebra.MatrixExponent.Packing.Schedule
end

/-!
# Resetting the core degree

The rotor and the core degree determine the depth, load and position
overheads. The full degree, which counts tethers, enters only the bound
on the new full degree. Every core demand is transmitted exactly.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {F V U : Type} [Field F] [Fintype V] [Fintype U] {Y w Δ D h a k : ℕ}

def resetWidth (c : ℝ) (w : ℕ) := 40 * (c + 2 * (Nat.clog 2 w + 1) + 1) + 1

def resetPositions (R : Rotor F Y w) (Δ : ℕ) :=
  2 * (Fintype.card R.Hardware + Y * Fintype.card (Tree.Node (terminalWidth Δ Y)))

abbrev Schedule.Address (h : ℕ) := Σ i : Fin (h + 1), Cell i.val

def Schedule.splitHost (R : Rotor F Y w) (a h L : ℕ) :
    Schedule.Space R V h a L ≃ V × R.Host (Schedule.Address (h - a)) L where
  toFun
    | .inl ((v, j), z) => (v, .inl (j, z))
    | .inr (((v, j), t), r) => (v, .inr ((j, t), r))
  invFun
    | (v, .inl (j, z)) => .inl ((v, j), z)
    | (v, .inr ((j, t), r)) => .inr (((v, j), t), r)
  left_inv := by rintro (x|y) <;> rfl
  right_inv := by rintro ⟨v, x|y⟩ <;> rfl

private theorem size_limit (R : Rotor F Y w) :
    Fintype.card (Schedule.Space R V h a (terminalWidth Δ Y)) ≤
      resetPositions R Δ * 2 ^ (h - a) * Fintype.card V := by
  unfold Schedule.Space Rotor.Host
  unfold resetPositions
  calc
    _ = Fintype.card (Site V (h - a)) *
        (Fintype.card R.Hardware + Y * Fintype.card (Tree.Node (terminalWidth Δ Y))) := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    _ ≤ (2 * 2 ^ (h - a) * Fintype.card V) *
        (Fintype.card R.Hardware + Y * Fintype.card (Tree.Node (terminalWidth Δ Y))) :=
      Nat.mul_le_mul_right _ (Site.card _ _)
    _ = _ := by ring

def Schedule.result {N C : V → Finset V} {src dst : U → V} {ix : U → Cell h}
    {edge : ∀ i, dst i ∈ C (src i)} {l : V → Cell h → ℝ} {u g ε : ℝ}
    (Z : Schedule (coreDemands ix edge) N (resetDelay C Δ D) a k l u g ε)
    {o : Z.Plugs Y} (q : Z.Dispatch o w) (R : Rotor F Y w) (hY : 0 < Y) (hw : 0 < w)
    (hΔ : 0 < Δ) (hD : Δ ≤ D)
    (ns : ∀ v z, z ∈ N v → v ∈ N z) (cs : ∀ v z, z ∈ C v → v ∈ C z)
    (sub : ∀ v, C v ⊆ N v) (ndeg : ∀ v, (N v).card ≤ D)
    (pin : ∀ x : Site V (h - a) × Fin Y, ↥(terminalNear C Δ Y x) ↪ Fin (terminalWidth Δ Y))
    (c : ℝ) (hc : 0 ≤ c) (hR : (Fintype.card R.E : ℝ) ≤ c * Y * w)
    (he : Detour.steps (terminalWidth Δ Y) * ε ≤ 1) :
    ResetResult F a N src dst ix l u 1 (resetWidth c w)
      (resetPositions R Δ) (3 + terminalWidth D Y) := by
  let L := terminalWidth Δ Y
  let sw : Detour.Switch (Site V (h - a) × Fin Y) L :=
    ⟨terminalNear C Δ Y, terminal_symm cs _ _, pin⟩
  have ok (i : U) : Z.terminal q (dst i, ix i) ∈ sw.near (Z.terminal q (src i, ix i)) :=
    mem_product.mpr ⟨Z.leaf_near cs sub (fun _ _ he => by simp [he]) (edge i) (ix i), mem_univ _⟩
  let A := terminalNear (h := h - a) N D Y
  refine {
    vertex := Schedule.Space R V h a L
    wire := Z.Wires (L := L) q R
    core := R.links sw (peer o)
    full := R.full sw (peer o) A
    core_symm := R.links_symm sw _ (peer_involutive o)
    full_symm := R.full_symm sw _ _ (peer_involutive o) (terminal_symm ns _ _)
    sub := R.links_sub sw _ _
    core_degree := R.links_degree sw _
    full_degree := R.full_degree sw _ _ (terminal_card _ _ _ (hΔ.trans_le hD) ndeg)
    positions := size_limit R
    le := (Nat.le_add_right _ _).trans Z.block
    mix := Z.π
    owner := Z.owner q R
    origin := Schedule.origin R
    uniform := ⟨_, inferInstance, Schedule.splitHost R a h L, by rintro (x|y) <;> rfl⟩
    group := fun _ => rfl
    origin_owner := fun _ => rfl
    tether := ?_
    supply := Z.supply q R sw ok
    support := Z.supported q R sw ok
    active := ?_
    rule := Z.rule q R sw ok
    cost := ?_
    load := ?_ }
  · intro v z hz x
    apply R.input_full
    exact mem_product.mpr ⟨Z.leaf_near ns (fun _ => subset_rfl)
      (fun _ _ _ => by split_ifs <;> omega) hz x, mem_univ _⟩
  · intro e t
    obtain ⟨i, b, hb⟩ := Z.active q R sw ok e t
    cases b
    · exact ⟨i, .inl hb⟩
    · exact ⟨i, .inr hb⟩
  · rw [mul_one]
    exact Z.total_cost q R c hc hR he
  · intro p
    have lo := Z.owner_load q R p
    have hi := Z.incidence q R sw ok hY hw p
    linarith

/-- A trivalent rotor of width `w` resets arbitrarily many independent
graphs on a common host. The cutoff for the group length is independent
of the number of frozen neighbors. -/
theorem reset_exists (hY : 0 < Y) (hw : 0 < w)
    (hΔ : 0 < Δ) (enough : 4 * coreBins Δ ≤ Y)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ k, Y ^ 2 * w ≤ 2 ^ k ∧
    ∀ (F : Type) [Field F] (R : Rotor F Y w), (Fintype.card R.E : ℝ) ≤ c * Y * w →
    ∀ (V U : Type) [Fintype V] [Fintype U] (h a D : ℕ), a + k ≤ h → Δ ≤ D →
    ∀ (N C : V → Finset V) (src dst : U → V) (ix : U → Cell h) (edge : ∀ i, dst i ∈ C (src i)),
    (∀ v z, z ∈ N v → v ∈ N z) → (∀ v z, z ∈ C v → v ∈ C z) →
    (∀ v, C v ⊆ N v) → (∀ v, (N v).card ≤ D) → (∀ v, (C v).card ≤ Δ) →
    ∀ (l : V → Cell h → ℝ) (u B : ℝ), (∀ v x, 0 ≤ l v x ∧ l v x ≤ B) →
    0 < u → u ≤ B → (∀ v x, (coreDemands ix edge).incident u v x ≤ l v x) →
    Nonempty (ResetResult F a N src dst ix l u ((2 : ℝ) ^ k * B) (resetWidth c w)
      (resetPositions R Δ) (3 + terminalWidth D Y)) := by
  let L := Detour.steps (terminalWidth Δ Y)
  have hL : 0 < (L : ℝ) := by unfold L Detour.steps; positivity
  obtain ⟨k, hk, ex⟩ := core_schedule Y w Δ (1 / L) hY hw hΔ (by positivity) enough
  refine ⟨k, hk, ?_⟩
  intro F _ R hR V U _ _ h a D ha hD N C src dst ix edge ns cs sub ndeg cdeg l u B hl hu ub mass
  let S := (2 : ℝ) ^ k * B
  have hB : 0 < B := hu.trans_le ub
  have hS : 0 < S := by unfold S; positivity
  have hs : B / S = 1 / (2 : ℝ) ^ k := by unfold S; field_simp
  have hl' v x : 0 ≤ l v x / S ∧ l v x / S ≤ 1 / (2 : ℝ) ^ k :=
    ⟨div_nonneg (hl v x).1 hS.le, (div_le_div_of_nonneg_right (hl v x).2 hS.le).trans_eq hs⟩
  have hi v x : (coreDemands ix edge).incident (u / S) v x ≤ l v x / S := by
    unfold Demands.incident
    rw [push_div]
    exact div_le_div_of_nonneg_right (mass v x) hS.le
  obtain ⟨Z, o, ⟨q⟩⟩ := ex V U h a D ha hD N C src dst ix edge ns cs sub ndeg cdeg
    _ _ hl' (div_pos hu hS) ((div_le_div_of_nonneg_right ub hS.le).trans_eq hs) hi
  have he : (L : ℝ) * (1 / L) ≤ 1 := by simp [hL.ne']
  let sw := Detour.switch (terminalNear (h := h - a) C Δ Y)
    (terminal_symm cs _ _) (terminal_card _ _ _ hΔ cdeg)
  let Q := Z.result q R hY hw hΔ hD ns cs sub ndeg sw.pin c hc hR he
  exact ⟨Q.unscale hS⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Applying a reset to a core diagram

All exterior ports, including tether ends, remain separately named.
Only crossing supplies survive, still bundled in the original unit.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.ResetResult

open Finset Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {x y : Wire} {a h u D H : ℕ}
  {src dst : E → V} {ix : E → Cell h} {N : V → Finset V} {l : V → Cell h → ℝ} {B W : ℝ}
  (q : ResetResult F a N src dst ix l u B W H D)
  {G : Diagram F x y} (s : Bundles G src dst ix u)

def assign (_ : Unit) (v : G.V) := q.owner (s.place v)

private abbrev raw := (q.rule.bundle u).reindex s.bits

private def demand (e : G.E) :=
  (q.owner (src (s.bits e).1, ix (s.bits e).1), q.owner (dst (s.bits e).1, ix (s.bits e).1))

private theorem aligned : G.Aligned (q.assign s) (fun _ => id) (q.demand s) := by
  intro _ e
  exact ⟨congrArg q.owner (s.left e), congrArg q.owner (s.right e)⟩

abbrev contract := G.replaced (q.raw s) (q.assign s) (fun _ => id) ()

theorem eval_contract (p : Val x) (r : Val y) : (q.contract s).eval p r = G.eval p r := by
  simpa only [Fintype.sum_unique] using G.eval_replaced (q.raw s) (q.assign s) (fun _ => id) p r

abbrev Survivors := {e : q.wire // (q.supply e).1 ≠ (q.supply e).2}

private def crossingIndex :
    q.Survivors × Fin u ≃
      Diagram.Cut (W := fun _ : Unit => fun z : q.wire × Fin u => q.supply z.1) (fun _ => id) () where
  toFun e := ⟨(e.1.val, e.2), e.1.property⟩
  invFun e := (⟨e.val.1, e.property⟩, e.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

def remaining : q.Survivors × Fin u ≃ (q.contract s).E :=
  q.crossingIndex.trans (G.cutEdges (q.raw s) (q.assign s) (fun _ => id) (q.aligned s) ())

def bundles : Bundles (q.contract s) (fun e : q.Survivors => (q.supply e.val).1.2)
    (fun e => (q.supply e.val).2.2) (fun e => (q.supply e.val).1.1) u where
  place := Prod.swap
  bits := (q.remaining s).symm
  left e := by
    obtain ⟨p, rfl⟩ := (q.remaining s).surjective e
    rw [Equiv.symm_apply_apply]
    rfl
  right e := by
    obtain ⟨p, rfl⟩ := (q.remaining s).surjective e
    rw [Equiv.symm_apply_apply, (q.support _).1]
    rfl

theorem cost_contract :
    (Fintype.card (q.contract s).E : ℝ) ≤ W * (Fintype.card V * (2 : ℝ) ^ a * B + ∑ v, ∑ x, l v x) := by
  rw [← Fintype.card_congr (q.remaining s), Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le _))
    (Nat.cast_nonneg _)).trans q.cost

theorem arity_contract (he : ∀ p, (exterior G s.place p : ℝ) ≤ l p.1 p.2)
    (p : Cell a × q.vertex) : ((q.contract s).arity p : ℝ) ≤ 89 * B := by
  have hb := G.arity_replaced (q.raw s) (q.assign s) (fun _ => id) (q.aligned s) () p
  change (q.contract s).arity p ≤ exterior G (q.owner ∘ s.place) p +
    degree (fun i : q.wire × Fin u => q.supply i.1) p at hb
  rw [degree_bundle] at hb
  refine (Nat.cast_le.mpr hb).trans (le_trans ?_ (q.load p))
  rw [Nat.cast_add, Nat.cast_mul, exterior_comp]
  exact add_le_add_left (push_le_push q.owner he p) _

end OAI.LinearAlgebra.MatrixExponent.Packing.ResetResult
end

/-! # Degree reset on a common host with frozen tensors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet

open Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {h u a : ℕ}
  {L : Fringe x y T} (G : HostNet F L h u)

section Transform
variable {B W : ℝ} {H D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B W H D)

private theorem moved (p : slots x ⊕ slots y) :
    (q.bundles G.units).place (portEnd (q.contract G.units) p) =
      (q.owner (G.units.place (portEnd G.diagram p))).swap := by
  cases p <;> rfl

def afterReset : HostNet F L a u where
  diagram := q.contract G.units
  V := q.vertex
  E := q.Survivors
  src e := (q.supply e.val).1.2
  dst e := (q.supply e.val).2.2
  ix e := (q.supply e.val).1.1
  units := q.bundles G.units
  past := G.carried (Prod.swap ∘ q.owner)
  park := Prod.swap ∘ q.owner ∘ G.park
  frozen := G.frozen ∘ q.origin
  N := q.full
  C := q.core
  ns := q.full_symm
  cs := q.core_symm
  sub := q.sub
  kept t := by
    dsimp only [Function.comp_apply, Prod.fst_swap]
    rw [q.origin_owner]
    exact G.kept t
  core e := by
    have hs t : ¬ G.frozen (q.origin (cond t (q.supply e.val).2 (q.supply e.val).1).2) := by
      obtain ⟨i, he|he⟩ := q.active e.val t
      · exact he ▸ (G.core i).1
      · exact he ▸ (G.core i).2
    exact ⟨hs false, hs true⟩
  edge e := (q.support e.val).2
  tether t := by
    rw [G.moved q t]
    let p := G.units.place (portEnd G.diagram t)
    let z := G.park (L.tensor t)
    change ¬G.frozen (q.origin (q.owner p).2) ∧ (q.owner p).1 = (q.owner z).1 ∧
      (q.owner z).2 ∈ q.full (q.owner p).2
    obtain ⟨hf, hi, he⟩ := G.tether t
    change p.2 = z.2 at hi
    rw [q.origin_owner, q.group, q.group, hi]
    refine ⟨hf, rfl, ?_⟩
    have ht := q.tether p.1 z.1 he p.2
    rw [show (z.1, p.2) = z by rw [hi]] at ht
    exact ht

theorem reset_load (v : q.vertex) (i : Cell a) :
    (G.afterReset q).load v i ≤ 89 * B := by
  let Q := G.afterReset q
  let f := Prod.swap ∘ q.owner
  have hm := G.reassign Q f rfl (G.moved q) rfl (v, i)
  have hp : push f (Function.uncurry G.load) (v, i) = push q.owner (Function.uncurry G.load) (i, v) := by
    apply sum_congr rfl
    intro j _
    simp [f, Prod.ext_iff, and_comm]
  have hd : degree Q.pair (v, i) ≤ degree q.supply (i, v) := by
    let e : Q.E ↪ q.wire := Function.Embedding.subtype _
    refine le_trans ?_ (degree_select q.supply e (i, v))
    rw [degree_sum, degree_sum]
    apply sum_le_sum
    intro t _
    have he := (q.support (e t)).1
    change arityCost (v, i)
      (((q.supply (e t)).1.2, (q.supply (e t)).1.1),
       ((q.supply (e t)).2.2, (q.supply (e t)).1.1)) ≤ arityCost (i, v) (q.supply (e t))
    simp [arityCost, Prod.ext_iff, and_comm, he]
  exact hm.trans ((add_le_add hp.le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
    (Nat.cast_nonneg _))).trans (q.load (i, v)))

theorem afterReset_spec {σ : ℝ} (width : 0 ≤ W)
    (slack : B * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ) :
    (G.afterReset q).Bounded 3 D (89 * B) ∧ (G.afterReset q).X ≤ W * (σ + 2 * G.X + 2 * L.Z) ∧
      G.Preserves (G.afterReset q) ∧ (G.afterReset q).mass = G.mass + 2 * G.X ∧
      G.Tracks (G.afterReset q) (H + 1) := by
  obtain ⟨S, _, β, hβ⟩ := q.uniform
  refine ⟨⟨q.core_degree, q.full_degree, G.reset_load q⟩, ?_,
    ⟨Prod.swap ∘ q.owner, rfl, G.moved q, ⟨(prefixMap q.le).comp q.mix.toLinearMap,
      (prefixMap_onto q.le).comp q.mix.surjective, q.group⟩,
      S, inferInstance, β, fun t => (hβ _).trans (q.origin_owner (G.park t))⟩, G.carry_sum (Prod.swap ∘ q.owner), ?_⟩
  · have hs : (Fintype.card G.V : ℝ) * 2 ^ a * B ≤ σ := by
      rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] at slack
    change ((Fintype.card q.Survivors * u : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le _))
      (Nat.cast_nonneg _)).trans (q.cost.trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith only [hs, G.sum_load]) width

  · have hpos : 0 < H + 1 := by omega
    have ht : G.Tracks (G.afterReset q) (1 * (H + 1)) := by
      refine tracks_of_slots β (fun v => {v}) (by simp [eq_comm]) (by simp) hpos
        (q.positions.trans (by gcongr; omega)) ?_
      intro j
      rw [mem_singleton]
      exact (hβ _).trans ((congrArg (fun p => q.origin p.1) (G.moved q j)).trans
        (q.origin_owner _))
    simpa only [one_mul] using ht

end Transform

/-- Reset all groups using one choice of common links and a single rotor. -/
theorem reset {Y w Δ : ℕ} (hY : 0 < Y) (hw : 0 < w)
    (hΔ : 0 < Δ) (enough : 4 * coreBins Δ ≤ Y)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ k, ∀ (F : Type) [Field F] (R : Rotor F Y w), (Fintype.card R.E : ℝ) ≤ c * Y * w →
      ∀ (T : Type) [Fintype T] (x y : Wire) (L : Fringe x y T)
      (h a u D : ℕ) (B σ : ℝ) (G : HostNet F L h u),
      a + k ≤ h → Δ ≤ D → G.Bounded Δ D B → 0 < u → u ≤ B →
      (2 : ℝ) ^ k * B * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ →
      ∃ Q : HostNet F L a u,
        (∀ x y, Q.diagram.eval x y = G.diagram.eval x y) ∧
        Fintype.card Q.V ≤ resetPositions R Δ * 2 ^ (h - a) * Fintype.card G.V ∧
        Q.Bounded 3 (3 + terminalWidth D Y) (89 * (2 : ℝ) ^ k * B) ∧
        Q.X ≤ resetWidth c w * (σ + 2 * G.X + 2 * L.Z) ∧ G.Preserves Q ∧
        Q.mass = G.mass + 2 * G.X ∧ G.Tracks Q (resetPositions R Δ + 1) := by
  obtain ⟨k, _, ex⟩ := reset_exists hY hw hΔ enough c hc
  refine ⟨k, ?_⟩
  intro F _ R hR T _ x y L h a u D B σ G ha hD bounds hu hb slack
  have load v i : (coreDemands G.ix G.edge).incident u v i ≤ G.load v i := by
    unfold Demands.incident
    rw [← degree_push]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load v i)
  obtain ⟨q⟩ := ex F R hR G.V G.E h a D ha hD G.N G.C G.src G.dst G.ix G.edge G.ns G.cs G.sub
    bounds.2.1 bounds.1 _ _ _ (fun v i => ⟨G.load_nonneg v i, bounds.2.2 v i⟩)
    (Nat.cast_pos.mpr hu) hb load
  obtain ⟨bound, rest⟩ := G.afterReset_spec q (by unfold resetWidth; positivity) slack
  exact ⟨G.afterReset q, q.eval_contract _, q.positions, by simpa only [mul_assoc] using bound, rest⟩

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Assembly.Reset.Child.Width -/
/-!
# Reset splits depend on one group and a bounded neighborhood

Each propagation increases the depth by a positive amount. It never
leaves the current group. An edge with a delay at least the remaining
height can be omitted even when other neighbors can cause splits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Packing Finset
open scoped Classical

variable {h a : ℕ} (ha : a ≤ h) (π : Equiv.Perm (Cell h)) (s : Cell a)

def InGroup (x : Cell h) : Prop := ancestor ha (π x) = s

theorem load_eq {l m : Cell h → ℝ} (hl : ∀ x, InGroup ha π s x → l x = m x)
    {i : ℕ} (hi : a ≤ i) {z : Cell i} (hz : ancestor hi z = s) :
    load l π i z = load m π i z := by
  unfold load
  split
  · refine sum_congr rfl fun x _ => ?_
    split
    · rename_i he
      exact hl x ((congrArg (ancestor hi) he).trans hz)
    · rfl
  · rfl

variable {V W : Type} {N : V → Finset V} {N' : W → Finset W}
  {d : V → V → ℕ} {d' : W → W → ℕ} {l : V → Cell h → ℝ} {l' : W → Cell h → ℝ}

abbrev High (l : V → Cell h → ℝ) (π : Equiv.Perm (Cell h)) (v : V) (i : ℕ) (z : Cell i) :=
  2 < load (l v) π i z

theorem high_lt (hl : ∀ v x, l v x ≤ 1) {v : V} {i : ℕ} {z : Cell i}
    (hq : High l π v i z) : i < h := by
  unfold High load at hq
  split at hq
  · rename_i hi
    exact heavy.lt (hl v) ⟨hi, lt_trans (by norm_num) hq⟩
  · norm_num at hq

/-- Matching local rows along walks of length strictly less than the
number of remaining bits suffices. -/
structure Forward (R : ℕ → V → W → Prop) (N : V → Finset V) (N' : W → Finset W)
    (d : V → V → ℕ) (d' : W → W → ℕ) (l : V → Cell h → ℝ) (l' : W → Cell h → ℝ) : Prop where
  item : ∀ v x, l v x ≤ 1
  values : ∀ k v w, R k v w → k < h - a → ∀ x, InGroup ha π s x → l v x = l' w x
  edges : ∀ k v w, R k v w → k < h - a → ∀ t ∈ N v, 2 * d v t < h - a →
    0 < d v t ∧ ∃ t' ∈ N' w, d v t = d' w t' ∧ R (k + 1) t t'

variable {π s ha} {R : ℕ → V → W → Prop}

private theorem move {v w : W} {i k : ℕ} (he : w ∈ N' v) (hk : k = d' v w)
    (j : Cell (i + 2 * k)) (hg : Spread N' d' (High l' π) w _ j) :
    Spread N' d' (High l' π) v i (ancestor (Nat.le_add_right ..) j) := by
  subst k
  exact .move he j hg

theorem Forward.spread (hf : Forward ha π s R N N' d d' l l') {v : V} {i : ℕ} {z : Cell i}
    (hm : Spread N d (High l π) v i z) :
    ∀ {k w}, R k v w → (hi : a + k ≤ i) → ancestor (by omega : a ≤ i) z = s →
      Spread N' d' (High l' π) w i z := by
  have bound : ∀ v i z, High l π v i z → i < h := fun _ _ _ => high_lt π hf.item
  induction hm with
  | @start v i z hm =>
    intro k w hr hi hz
    have ht := bound v i z hm
    exact .start (show 2 < load (l' w) π i z by
      rw [← load_eq ha π s (hf.values k v w hr (by omega)) (by omega) hz]
      exact hm)
  | @move v t i he z hm ih =>
    intro k w hr hi hz
    have ht := hm.depth bound
    obtain ⟨hd, u, hu, heq, hR⟩ := hf.edges k v w hr (by omega) t he (by omega)
    exact move hu heq z (ih hR (by omega) hz)

variable {v : V} {w : W} {base : V → ℕ} {base' : W → ℕ}

theorem split_eq {R' : ℕ → W → V → Prop}
    (hf : Forward ha π s R N N' (fun x y => 8 * d x y) (fun x y => 8 * d' x y) l l')
    (hg : Forward ha π s R' N' N (fun x y => 8 * d' x y) (fun x y => 8 * d x y) l' l)
    (hr : R 0 v w) (hr' : R' 0 w v) (hb : a ≤ base v) (he : base v = base' w)
    (x : Cell h) (hx : InGroup ha π s x) (i : ℕ) (hi : i ≤ h) :
    ResetSplit N d base l π v i (ancestor hi (π x)) ↔
      ResetSplit N' d' base' l' π w i (ancestor hi (π x)) := by
  unfold ResetSplit
  rw [← he]
  by_cases ht : i < base v
  · exact ⟨fun _ => .inl ht, fun _ => .inl ht⟩
  simp only [ht, false_or]
  exact ⟨fun hm => hf.spread hm hr (by omega) hx, fun hm => hg.spread hm hr' (by omega) hx⟩

theorem depth_eq {M M' : (i : ℕ) → Cell i → Prop} (x : Cell h)
    (he : ∀ i (hi : i ≤ h), M i (ancestor hi x) ↔ M' i (ancestor hi x)) :
    leafDepth M x = leafDepth M' x := by
  unfold leafDepth
  congr! 2 with i
  exact forall_congr' (fun hi => not_congr (he i hi.le))

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-!
# Comparing reset neighborhoods

At a host the only names needed for switch pins and reserved links
are the positions of its neighbors. The host itself also has a
position, whether or not it is a neighbor.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Finset Packing
open scoped Classical

variable {V W A A' K : Type} {b d h Y : ℕ}

private def numbering (s : Finset K) (x : K) : ℕ :=
  if hx : x ∈ s then (Fintype.equivFin ↥s ⟨x, hx⟩).val else 0

def rank [Fintype A] (key : A ↪ K) (bound : Fintype.card A ≤ b) : A ↪ Fin b where
  toFun x := ⟨numbering (univ.map key) (key x), by
    rw [numbering, dif_pos (mem_map_of_mem key (mem_univ x))]
    exact (Fin.isLt _).trans_le (by simpa using bound)⟩
  inj' x y h := by
    have eq := congrArg Fin.val h
    dsimp only at eq
    rw [numbering, numbering, dif_pos (mem_map_of_mem key (mem_univ x)),
      dif_pos (mem_map_of_mem key (mem_univ y))] at eq
    exact key.injective (congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext eq)))

theorem rank_eq [Fintype A] [Fintype A'] {key : A ↪ K} {key' : A' ↪ K}
    {bound : Fintype.card A ≤ b} {bound' : Fintype.card A' ≤ b} {x : A} {y : A'}
    (sur : ∀ a, ∃ a', key a = key' a') (inv : ∀ a', ∃ a, key' a' = key a)
    (he : key x = key' y) :
    rank key bound x = rank key' bound' y := by
  have hs : univ.map key = univ.map key' := by
    ext t
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨a', he⟩ := sur a
      exact ⟨a', he.symm⟩
    · rintro ⟨a', rfl⟩
      obtain ⟨a, he⟩ := inv a'
      exact ⟨a, he.symm⟩
  exact Fin.ext (congrArg₂ numbering hs he)

structure Chart (C : V → Finset V) (d : ℕ) where
  label : V → V → Option (Fin (2 ^ d))
  self : ∀ v, label v v = none
  inj : ∀ v, Set.InjOn (label v) (↑(insert v (C v)))

namespace Chart
variable {C : V → Finset V} {D : W → Finset W} (s : Chart C d) (t : Chart D d)

def Maps (v : V) (w : W) : Prop :=
  ∀ x ∈ C v, ∃ y ∈ D w, s.label v x = t.label w y

theorem same_root {v x : V} {w y : W} (hx : x ∈ insert v (C v)) (hy : y ∈ insert w (D w))
    (he : s.label v x = t.label w y) : x = v ↔ y = w := by
  constructor
  · intro h; apply t.inj w hy (mem_insert_self _ _); rw [← he, h, s.self, t.self]
  · intro h; apply s.inj v hx (mem_insert_self _ _); rw [he, h, s.self, t.self]

variable [Fintype V] [Fintype W] {Δ : ℕ}

theorem near_host {x y : Site V h} (he : y ∈ near C Δ x) : y.1 ∈ insert x.1 (C x.1) := by
  rcases (mem_near ..).mp he with rfl | he
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem he.1

theorem Maps.near {v : V} {w : W} (hs : s.Maps t v w) (x : Schedule.Address h)
    (y : Site V h) (hy : y ∈ near C Δ (v, x)) :
    ∃ z, (z, y.2) ∈ near D Δ (w, x) ∧ s.label v y.1 = t.label w z := by
  rcases (mem_near ..).mp hy with rfl | ⟨hy, h⟩
  · exact ⟨w, near_self _ _ _, (s.self v).trans (t.self w).symm⟩
  obtain ⟨z, hz, he⟩ := hs _ hy
  exact ⟨z, (mem_near ..).mpr (.inr ⟨hz, h⟩), he⟩

def treeKey (x : Site V h × Fin Y) :
    ↥(terminalNear C Δ Y x) ↪ Option (Fin (2 ^ d)) × Schedule.Address h × Fin Y where
  toFun y := (s.label x.1.1 y.val.1.1, y.val.1.2, y.val.2)
  inj' a b h := by
    obtain ⟨hq, ht⟩ := Prod.mk.inj h
    have hu := s.inj _ (near_host (mem_product.mp a.property).1)
      (near_host (mem_product.mp b.property).1) hq
    exact Subtype.ext (Prod.ext (Prod.ext hu (Prod.mk.inj ht).1) (Prod.mk.inj ht).2)

def treePin (hΔ : 0 < Δ) (hc : ∀ v, (C v).card ≤ Δ) (x : Site V h × Fin Y) :
    ↥(terminalNear C Δ Y x) ↪ Fin (terminalWidth Δ Y) :=
  rank (s.treeKey x) (by simpa using terminal_card C Δ Y hΔ hc x)

private theorem treeKey_maps {v : V} {w : W} (hs : s.Maps t v w)
    (x : Schedule.Address h) (i : Fin Y) (q : ↥(terminalNear C Δ Y ((v, x), i))) :
    ∃ r : ↥(terminalNear D Δ Y ((w, x), i)), s.treeKey ((v, x), i) q = t.treeKey ((w, x), i) r := by
  obtain ⟨z, hz, he⟩ := Maps.near s t hs x _ (mem_product.mp q.property).1
  exact ⟨⟨((z, q.val.1.2), q.val.2), mem_product.mpr ⟨hz, mem_univ _⟩⟩, Prod.ext he rfl⟩

theorem treePin_eq {v : V} {w : W} (hs : s.Maps t v w) (ht : t.Maps s w v)
    (hΔ : 0 < Δ) (hc : ∀ v, (C v).card ≤ Δ) (hd : ∀ w, (D w).card ≤ Δ)
    (x : Schedule.Address h) (i : Fin Y) (q : ↥(terminalNear C Δ Y ((v, x), i)))
    (r : ↥(terminalNear D Δ Y ((w, x), i))) (he : s.treeKey ((v, x), i) q = t.treeKey ((w, x), i) r) :
    s.treePin hΔ hc _ q = t.treePin hΔ hd _ r :=
  rank_eq (s.treeKey_maps t hs x i) (t.treeKey_maps s ht x i) he

end Chart
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

section
/-! # Number of child host and neighbor address bits -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
open Packing
variable {F : Type} [Field F] {Y l : ℕ}

noncomputable def extra (P : Rotor F Y l) (Δ n : ℕ) := n + Nat.clog 2 (resetPositions P Δ)

noncomputable def width (D Y : ℕ) (full : Bool) := if full then Nat.clog 2 (4 + terminalWidth D Y) else 2

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
end

/-! # Common numbering of the output terminals for all reset groups -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Chart
open Packing Finset
open scoped Classical

variable {V W : Type} {C : V → Finset V} {D : W → Finset W} {h Y d : ℕ}

theorem partner_mem (sym : ∀ v w, w ∈ C v → v ∈ C w) (q : CoreContact C) (t : Bool) :
    unitEnds q (!t) ∈ C (unitEnds q t) := by
  cases t
  · exact q.property
  · exact sym _ _ q.property

theorem contact_ext (q r : CoreContact C) (t : Bool)
    (hq : unitEnds q t = unitEnds r t) (hr : unitEnds q (!t) = unitEnds r (!t)) : q = r := by
  cases t
  · exact Subtype.ext (Prod.ext hq hr)
  · exact Subtype.ext (Prod.ext hr hq)

abbrev Address := Σ i : ℕ, Cell i
abbrev PlugKey (d : ℕ) := Bool × Option (Fin (2 ^ d)) × Address × ℕ

def address {base : V → ℕ} (z : Link base (unitEnds (C := C))) : Address := ⟨_, z.2⟩

theorem address_inj {base : V → ℕ} {p q : Link base (unitEnds (C := C))}
    (he : p.1 = q.1) (hz : address p = address q) : p = q := Sigma.ext he (Sigma.mk.inj hz).2

variable (s : Chart C d) (sym : ∀ v w, w ∈ C v → v ∈ C w) {base : V → ℕ}
    (hb : ∀ v, base v ≤ h) (cap : CoreContact C → ℝ)

abbrev Ports (Y : ℕ) (x : Site V h) := Slots base unitEnds hb cap Y x

def plugKey (x : Site V h) : Ports hb cap Y x ↪ PlugKey d where
  toFun p := (p.1.val.2, s.label x.1 (unitEnds p.1.val.1.1 (!p.1.val.2)), address p.1.val.1, p.2.val)
  inj' := by
    rintro ⟨⟨⟨i, t⟩, hi⟩, a⟩ ⟨⟨⟨j, t'⟩, hj⟩, b⟩ he
    change (t, _, _, _) = (t', _, _, _) at he
    obtain ⟨rfl, he⟩ := Prod.mk.inj he
    obtain ⟨he, h⟩ := Prod.mk.inj he
    obtain ⟨h, h'⟩ := Prod.mk.inj h
    have hv : unitEnds i.1 t = x.1 := congrArg (fun z : Site V _ => z.1) hi
    have hw : unitEnds j.1 t = x.1 := congrArg (fun z : Site V _ => z.1) hj
    have hm : unitEnds i.1 (!t) = unitEnds j.1 (!t) := s.inj _
      (mem_insert_of_mem (hv ▸ partner_mem sym i.1 t)) (mem_insert_of_mem (hw ▸ partner_mem sym j.1 t)) he
    have := address_inj (contact_ext _ _ t (hv.trans hw.symm) hm) h
    subst j
    cases Fin.ext h'
    rfl

def plugs [Fintype V] (bound : ∀ x, Nonempty (Ports hb cap Y x ↪ Fin Y)) (x : Site V h) :
    Ports hb cap Y x ↪ Fin Y :=
  rank (s.plugKey sym hb cap x) (by simpa using Fintype.card_le_of_embedding (bound x).some)

variable (s' : Chart D d) (sym' : ∀ v w, w ∈ D v → v ∈ D w) {base' : W → ℕ}
    (hb' : ∀ v, base' v ≤ h) (cap' : CoreContact D → ℝ)

def Matches (base : V → ℕ) (base' : W → ℕ) (q : CoreContact C) (r : CoreContact D) :=
  ∀ b, base (unitEnds q b) = base' (unitEnds r b)

theorem Matches.depth {q : CoreContact C} {r : CoreContact D} (hm : Matches base base' q r) :
    contactDepth base unitEnds q = contactDepth base' unitEnds r :=
  congrArg₂ max (hm false) (hm true)

private theorem prefix_eq {i j k l : ℕ} (a : Cell k) (b : Cell l)
    (hi : i ≤ k) (hj : j ≤ l) (hk : i ≤ h) (hl : j ≤ h)
    (e : i = j) (f : (⟨k, a⟩ : Address) = ⟨l, b⟩) :
    (⟨⟨i, Nat.lt_succ_of_le hk⟩, ancestor hi a⟩ : Schedule.Address h) =
      ⟨⟨j, Nat.lt_succ_of_le hl⟩, ancestor hj b⟩ := by cases e; cases f; rfl

theorem Matches.site {z : Link base (unitEnds (C := C))} {z' : Link base' (unitEnds (C := D))}
    (hm : Matches base base' z.1 z'.1) (ha : address z = address z') (t : Bool) :
    (outLeaf base unitEnds hb z t).2 = (outLeaf base' unitEnds hb' z' t).2 :=
  prefix_eq z.2 z'.2 (le_contactDepth _ _ _ _) (le_contactDepth _ _ _ _) (hb _) (hb' _) (hm t) ha

def Reserves (base : V → ℕ) (base' : W → ℕ) (v : V) (w : W) : Prop :=
  ∀ (q : CoreContact C) t, unitEnds q t = v → ∃ r : CoreContact D,
    unitEnds r t = w ∧ s.label v (unitEnds q (!t)) = s'.label w (unitEnds r (!t)) ∧
    Matches base base' q r ∧ cap q = cap' r

theorem link_exists (z : Link base (unitEnds (C := C))) (c : CoreContact D)
    (hm : Matches base base' z.1 c) :
    ∃ z' : Link base' unitEnds, z'.1 = c ∧ address z = address z' := by
  exact ⟨⟨c, cast (congrArg Cell hm.depth) z.2⟩, rfl,
    Sigma.ext hm.depth (cast_heq _ _).symm⟩

theorem key_maps {v : V} {w : W} (hs : s.Reserves cap s' cap' base base' v w)
    (x : Schedule.Address h) (p : Ports hb cap Y (v, x)) :
    ∃ q : Ports hb' cap' Y (w, x), s.plugKey sym hb cap _ p = s'.plugKey sym' hb' cap' _ q := by
  obtain ⟨⟨⟨z, t⟩, hz⟩, i⟩ := p
  obtain ⟨c, hc, he, hm, hy⟩ := hs z.1 t (congrArg (fun z : Site V h => z.1) hz)
  obtain ⟨u, rfl, ha⟩ := link_exists z c hm
  have hloc : outLeaf base' unitEnds hb' u t = (w, x) :=
    Prod.ext hc ((Matches.site hb hb' hm ha t).symm.trans (congrArg Prod.snd hz))
  have hi : i.val < ⌈cap' u.1 * Y / 8⌉₊ := hy ▸ i.isLt
  exact ⟨⟨⟨(u, t), hloc⟩, ⟨i.val, hi⟩⟩, Prod.ext rfl (Prod.ext he (Prod.ext ha rfl))⟩

theorem plugs_eq [Fintype V] [Fintype W] {v : V} {w : W}
    (hs : s.Reserves cap s' cap' base base' v w) (ht : s'.Reserves cap' s cap base' base w v)
    (bound : ∀ x, Nonempty (Ports hb cap Y x ↪ Fin Y))
    (bound' : ∀ x, Nonempty (Ports hb' cap' Y x ↪ Fin Y))
    (x : Schedule.Address h) (p : Ports hb cap Y (v, x)) (q : Ports hb' cap' Y (w, x))
    (he : s.plugKey sym hb cap _ p = s'.plugKey sym' hb' cap' _ q) :
    s.plugs sym hb cap bound _ p = s'.plugs sym' hb' cap' bound' _ q :=
  rank_eq (s.key_maps sym hb cap s' sym' hb' cap' hs x)
    (s'.key_maps sym' hb' cap' s sym hb cap ht x) he

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Chart
end

/-!
# Testing exceptional contacts with local data

Capacity depends on one total over all blocks. Given that scalar,
testing a particular base reads only the loads in its own group.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Packing
open scoped Classical

variable {h a : ℕ} {ha : a ≤ h} {s : Cell a} {π : Equiv.Perm (Cell h)}

private def overfull (π : Equiv.Perm (Cell h)) (x : Cell h) {i k : ℕ} (hi : i ≤ h)
    (hk : i ≤ k) (cap : ℝ) (m : Cell h → ℝ) : Prop :=
  ∃ z : Cell k, ancestor hk z = ancestor hi (π x) ∧ cap < load m π k z

private theorem overfull_eq {x : Cell h} (hx : InGroup ha π s x)
    {i i' k k' : ℕ} (hi : i ≤ h) (hk : i ≤ k) (hi' : i' ≤ h) (hk' : i' ≤ k')
    (hm : a ≤ i) (e : i = i') (f : k = k')
    {c c' : ℝ} (hc : c = c') {m m' : Cell h → ℝ}
    (hw : ∀ y, InGroup ha π s y → m y = m' y) :
    overfull π x hi hk c m ↔ overfull π x hi' hk' c' m' := by
  subst i'; subst k'; subst c'
  unfold overfull
  apply exists_congr
  intro z
  by_cases hz : ancestor hk z = ancestor hi (π x)
  · have hs : ancestor (hm.trans hk) z = s := (congrArg (ancestor hm) hz).trans hx
    rw [load_eq ha π s hw (hm.trans hk) hs]
  · simp [hz]

variable {V W A A' : Type} {N : V → Finset V} {N' : W → Finset W}
  {d : V → V → ℕ} {d' : W → W → ℕ} {l : V → Cell h → ℝ} {l' : W → Cell h → ℝ}
  {v : V} {w : W} {base : V → ℕ} {base' : W → ℕ}
  {ends : A → Bool → V} {ends' : A' → Bool → W}
  {y : A → Cell h → ℝ} {y' : A' → Cell h → ℝ} {g g' : ℝ}

private def pressure (N : V → Finset V) (d : V → V → ℕ) (l : V → Cell h → ℝ)
    (π : Equiv.Perm (Cell h)) (v : V) {i : ℕ} (hi : i ≤ h) (x : Cell h) : Prop :=
  Spread N (fun p q => 8 * d p q) (High l π) v i (ancestor hi (π x))

private theorem failed_iff (hb : ∀ v, base v ≤ h) (x : Cell h) :
    BadBase N d base (contactDepth base ends) (contactEnd base ends) l y g π (prefixSite base hb π (v, x)) ↔
      pressure N d l π v (hb v) x ∨ ∃ c t, ends c t = v ∧
        overfull π x (hb (ends c t)) (le_contactDepth base ends c t)
          (mean (y c) (contactDepth base ends c) + 1 / g) (y c) := by
  unfold BadBase prefixSite pressure
  apply or_congr_right
  constructor
  · rintro ⟨⟨c, z⟩, t, hc, he⟩
    have hv : ends c t = v := congrArg Sigma.fst he
    subst v
    exact ⟨c, t, rfl, z, eq_of_heq (Sigma.mk.inj he).2, hc⟩
  · rintro ⟨c, t, rfl, z, he, hc⟩
    exact ⟨⟨c, z⟩, t, hc, congrArg (Sigma.mk (ends c t)) he⟩

/-- Match the incident contacts and their multiplicities at every block
in the group, as well as their aggregate capacities. -/
def Contacts (ha : a ≤ h) (π : Equiv.Perm (Cell h)) (s : Cell a)
    (base : V → ℕ) (ends : A → Bool → V) (y : A → Cell h → ℝ) (cap : A → ℝ)
    (base' : W → ℕ) (ends' : A' → Bool → W) (y' : A' → Cell h → ℝ) (cap' : A' → ℝ)
    (v : V) (w : W) : Prop :=
  ∀ c t, ends c t = v → ∃ c', ends' c' t = w ∧
    contactDepth base ends c = contactDepth base' ends' c' ∧ cap c = cap' c' ∧
    ∀ x, InGroup ha π s x → y c x = y' c' x

private theorem pressure_mono {R : ℕ → V → W → Prop}
    (hf : Forward ha π s R N N' (fun v w => 8 * d v w) (fun v w => 8 * d' v w) l l')
    (hr : R 0 v w) {i i' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h) (ho : a ≤ i) (he : i = i')
    {x : Cell h} (hx : InGroup ha π s x) (p : pressure N d l π v hi x) :
    pressure N' d' l' π w hi' x := by
  subst i'
  exact hf.spread p hr ho hx

theorem Forward.failed {R : ℕ → V → W → Prop}
    (hf : Forward ha π s R N N' (fun v w => 8 * d v w) (fun v w => 8 * d' v w) l l')
    (hr : R 0 v w) (ho : a ≤ base v) (he : base v = base' w) (hb : ∀ v, base v ≤ h)
    (hb' : ∀ w, base' w ≤ h) (hc : Contacts ha π s base ends y
      (fun c => mean (y c) (contactDepth base ends c) + 1 / g) base' ends' y'
      (fun c' => mean (y' c') (contactDepth base' ends' c') + 1 / g') v w)
    {x : Cell h} (hx : InGroup ha π s x) :
    BadBase N d base (contactDepth base ends) (contactEnd base ends) l y g π (prefixSite base hb π (v, x)) →
      BadBase N' d' base' (contactDepth base' ends') (contactEnd base' ends') l' y' g' π
        (prefixSite base' hb' π (w, x)) := by
  rw [failed_iff, failed_iff]
  rintro (hp|⟨c, t, rfl, hc'⟩)
  · exact .inl (pressure_mono hf hr _ _ ho he hx hp)
  · obtain ⟨c', rfl, he', hcap, hy⟩ := hc c t rfl
    exact .inr ⟨c', t, rfl, (overfull_eq hx _ _ _ _ ho he he' hcap hy).mp hc'⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Packing.FieldLift -/
/-!
# Packing and matching one dyadic group

Represent a colony by its host and dyadic interval. Each unit wire keeps
its block index, while its two hosts determine its two colonies.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {h : ℕ}

namespace Grouping
variable {N C : V → Finset V} {Δ D k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l)

local instance : DecidableEq g.Colony := Classical.typeDecidableEq _

variable {E : Type} [Fintype E] (src dst : E → V) (ix : E → Cell h)

theorem outgoing (u : ℝ) (hu : 0 ≤ u)
    (hs : ∀ v x, u * (univ.filter fun e => src e = v ∧ ix e = x).card ≤ l v x)
    (p : g.Colony) (x : Cell h) :
    u * (univ.filter fun e => g.ends src ix e = p ∧ ix e = x).card ≤ l p.1 x := by
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) hu) (hs _ _)
  intro e he
  obtain ⟨_, hp, hx⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ _, congrArg Sigma.fst hp, hx⟩

theorem destinations (hd : ∀ e, dst e ∈ C (src e)) (p : g.Colony) :
    ((univ.filter fun e => g.ends src ix e = p).image (g.ends dst ix)).card ≤ coreBins Δ := by
  apply le_trans _ (g.bins p.1 p.2.val p.2.property)
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun q : g.Colony => ⟨q.1, q.2.val⟩)
  · intro q hq
    obtain ⟨e, he, rfl⟩ := mem_image.mp hq
    rw [← (mem_filter.mp he).2]
    exact mem_sigma.mpr ⟨hd e, mem_image.mpr ⟨ix e, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩
  · rintro ⟨v, a⟩ _ ⟨w, b⟩ _ eq
    obtain ⟨rfl, hab⟩ := Sigma.mk.inj eq
    have he : a = b := Subtype.ext (eq_of_heq hab)
    cases he
    rfl

theorem card_bound :
    (Fintype.card g.Colony : ℝ) ≤
      Fintype.card V + 16 * (∑ v, ∑ x, l v x) / ((2 : ℝ) ^ k * B) := by
  simpa only [Colony, Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum] using g.total

end Grouping

/-- Pay for all core bins out of the total load and one allowance per host. -/
theorem bin_charge {B S K P H L X Z σ : ℝ}
    (hb : 0 < B) (hs : 0 < S) (hp : 0 ≤ P) (hz : 0 ≤ Z) (hσ : 0 ≤ σ)
    (hk : 256 * (K + 1) ≤ S) (hh : S * B * H ≤ σ)
    (hl : L ≤ 2 * (X + Z)) (hc : P ≤ H + 16 * L / (S * B)) :
    B * (K + 1) * P ≤ X / 8 + (Z + σ) := by
  have h₁ := mul_le_mul_of_nonneg_right hk (mul_nonneg hb.le hp)
  have h₂ := (le_div_iff₀ (mul_pos hs hb)).mp (sub_le_iff_le_add'.mpr hc)
  linarith

/-- A packing together with a compatible matching that internalizes at least
a quarter of the core width, less the tether and host allowances. -/
theorem pack_subround {E : Type} [Fintype E] {k : ℕ}
    (N C : V → Finset V) (Δ D : ℕ) (hΔ : 0 < Δ) (hD : 0 < D)
    (eSym : ∀ v u, u ∈ N v → v ∈ N u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ N v) (eDeg : ∀ v, (N v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hk : 1 ≤ k) (hkh : k ≤ h) (B : ℝ) (hB : 0 < B)
    (l : V → Cell h → ℝ) (hl : ∀ v x, 0 ≤ l v x ∧ l v x ≤ B)
    (src dst : E → V) (ix : E → Cell h) (u Z σ : ℝ) (hu : 0 < u) (hZ : 0 ≤ Z)
    (hs : ∀ v x, u * (univ.filter fun e => src e = v ∧ ix e = x).card ≤ l v x)
    (hd : ∀ e, dst e ∈ C (src e))
    (hbins : 256 * (coreBins Δ + 1) ≤ 2 ^ k)
    (hhosts : (2 : ℝ) ^ k * B * Fintype.card V ≤ σ)
    (hload : (∑ v, ∑ x, l v x) ≤ 2 * (u * Fintype.card E + Z)) :
    ∃ (g : Grouping N C Δ D k B l) (m : Matching (g.ends src ix) (g.ends dst ix) ix),
      u * Fintype.card E / 4 - (Z + σ) ≤ u * m.count := by
  obtain ⟨g⟩ := pack_group N C Δ D hΔ hD eSym cSym sub eDeg cDeg hk hkh B hB l hl
  obtain ⟨m, hm⟩ := subround (g.ends src ix) (g.ends dst ix) ix u B (coreBins Δ) hu hB.le
    (fun p x => (g.outgoing src ix u hu.le hs p x).trans (hl p.1 x).2)
    (g.destinations src dst ix hd)
  have hb : (256 : ℝ) * (coreBins Δ + 1) ≤ 2 ^ k := by exact_mod_cast hbins
  have hσ : 0 ≤ σ := le_trans (by positivity) hhosts
  have hc := bin_charge hB (by positivity) (Nat.cast_nonneg _) hZ hσ hb hhosts hload g.card_bound
  exact ⟨g, m, by linarith only [hc, hm]⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Charging the incidences of replacement wires

Each gadget has fewer than `4*b` wires. Both ends of every wire are
charged to one of its four original endpoints. The matched pairs use
disjoint sets of original wires.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset Spectral.Tensor
open scoped Classical

variable {V E : Type} [Fintype E]

private def weight (v x : V) : ℕ := if x = v then 1 else 0

namespace Grouping

variable [Fintype V] {N C : V → Finset V} {Δ D h k : ℕ}
  {B : ℝ} {l : V → Cell h → ℝ} (g : Grouping N C Δ D k B l)
  {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)

def oldContact (col : Bool) (e : E) :=
  (g.route m col (src e) (ix e), g.route m col (dst e) (ix e))

theorem contact_degree (b : ℕ) (f : m.items → Fin 8 → ℕ)
    (hf : ∀ e, ∑ j, f e j < 4 * b) (col : Bool) (z : Site V h) :
    degree (g.contact (b := b) (f := f) m col) z ≤ 8 * b * degree (g.oldContact m col) z := by
  let old e := arityCost z (g.oldContact m col e)
  let new (s : m.replaced b f) := arityCost z (g.contact m col s)
  let wt := weight z
  let mass e := old (m.mate e) + old e.val
  have one (e : m.items) (i : Fin 6) : wt (g.party m col e i) ≤ mass e := by
    have a : wt (g.party m col e 0) + wt (g.party m col e 1) +
        (wt (g.party m col e 2) + wt (g.party m col e 3)) = mass e := rfl
    have h₀ : wt (g.party m col e 0) ≤ mass e := by omega
    have h₁ : wt (g.party m col e 1) ≤ mass e := by omega
    have h₂ : wt (g.party m col e 2) ≤ mass e := by omega
    have h₃ : wt (g.party m col e 3) ≤ mass e := by omega
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · cases col <;> assumption
    · cases col <;> assumption
  have gadget (e : m.items) :
      (∑ j, ∑ i : Fin (f e j), new (.inl ⟨e, j, i⟩)) ≤ 8 * b * mass e := calc
    _ ≤ ∑ j, ∑ _i : Fin (f e j), (mass e + mass e) :=
      sum_le_sum fun j _ => sum_le_sum fun i _ =>
        Nat.add_le_add (one e (sixPair j).1) (one e (sixPair j).2)
    _ = (∑ j, f e j) * (mass e + mass e) := by simp [sum_mul]
    _ ≤ 4 * b * (mass e + mass e) := Nat.mul_le_mul_right _ (hf e).le
    _ = 8 * b * mass e := by ring
  have unpaired (e : m.unpaired) : (∑ i : Fin b, new (.inr (e, i))) ≤ 8 * b * old e.val := by
    change (∑ _i : Fin b, old e.val) ≤ _
    simpa using Nat.mul_le_mul_right (old e.val) (show b ≤ 8 * b by omega)
  have split : (∑ e, old e) = (∑ e, mass e) + ∑ e : m.unpaired, old e.val := by
    rw [← Equiv.sum_comp m.partition, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    rfl
  rw [degree_sum, degree_sum]
  change (∑ e, new e) ≤ 8 * b * (∑ e, old e)
  rw [split, mul_add, mul_sum, mul_sum, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sigma]
  exact Nat.add_le_add (sum_le_sum fun e _ => gadget e) (sum_le_sum fun e _ => unpaired e)

/-- Each new wire has width `u / b`. Both endpoints count toward the load,
including two incidences at a common site when the wire is a loop. -/
theorem contact_load (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    (hedge : ∀ e, dst e ∈ C (src e)) (hl : ∀ v x, 0 ≤ l v x) (hB : 0 ≤ B)
    (b : ℕ) (hb : 0 < b) (f : m.items → Fin 8 → ℕ) (hf : ∀ e, ∑ j, f e j < 4 * b)
    (u : ℝ) (hu : 0 < u)
    (hload : ∀ t : V × Cell h,
      u * degree (fun e => ((src e, ix e), (dst e, ix e))) t ≤ l t.1 t.2)
    (col : Bool) (z : Site V h) :
    u / b * degree (g.contact (b := b) (f := f) m col) z ≤
      8 * (near C Δ z).card * ((2 : ℝ) ^ k * B) := by
  let pair (e : E) := ((src e, ix e), (dst e, ix e))
  let r (t : V × Cell h) := g.route m col t.1 t.2
  have hold : u * degree (g.oldContact m col) z ≤ (near C Δ z).card * ((2 : ℝ) ^ k * B) := by
    refine le_trans ?_ (g.route_load m cs sub hedge hl hB col z)
    change u * degree (fun e => Prod.map r r (pair e)) z ≤ _
    rw [degree_map, Nat.cast_sum, mul_sum]
    apply sum_le_sum
    intro t _
    by_cases htz : g.route m col t.1 t.2 = z
    · simpa only [r, if_pos htz] using hload t
    · simp [r, htz]
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  calc
    _ ≤ u / b * (8 * b * degree (g.oldContact m col) z) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hu.le hb'.le)
      exact_mod_cast g.contact_degree m b f hf col z
    _ = 8 * (u * degree (g.oldContact m col) z) := by
      rw [← mul_assoc, mul_left_comm (u / _), div_mul_cancel₀ _ hb'.ne', mul_assoc]
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hold (by norm_num : (0 : ℝ) ≤ 8)

end Grouping
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Choosing the cheaper contraction before identifying any endpoints

The profile alone gives two complementary upper bounds on the number
of crossings. Their comparison does not inspect the actual diagram.
Additional coincidences of endpoints can only reduce the chosen cost.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

def profileScore (c : Bool) (f : Fin 8 → ℕ) :=
  ∑ j, if c = decide (4 ≤ j.val) then 0 else f j

theorem score_sum (f : Fin 8 → ℕ) :
    profileScore true f + profileScore false f = ∑ j, f j := by
  unfold profileScore
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases decide (4 ≤ j.val) <;> simp

def side {I : Type} [Fintype I] (f : I → Fin 8 → ℕ) : Bool :=
  decide ((∑ i, profileScore true (f i)) < ∑ i, profileScore false (f i))

private theorem side_bound {I : Type} [Fintype I] (f : I → Fin 8 → ℕ) :
    2 * (∑ i, profileScore (side f) (f i)) ≤ ∑ i, ∑ j, f i j := by
  simp_rw [← score_sum, sum_add_distrib]
  unfold side
  by_cases h : (∑ i, profileScore true (f i)) < ∑ i, profileScore false (f i)
  · rw [decide_eq_true h]; omega
  · rw [decide_eq_false h]; omega

namespace Grouping

variable {V E : Type} [Fintype V] [Fintype E] {N C : V → Finset V} {Δ D h k : ℕ}
  {B : ℝ} {l : V → Cell h → ℝ} (g : Grouping N C Δ D k B l)
  {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)

theorem cross_side (b : ℕ) (f : m.items → Fin 8 → ℕ) (hf : ∀ e, ∑ j, f e j < 4 * b) :
    2 * Fintype.card {e : m.replaced b f //
      (g.contact m (side f) e).1 ≠ (g.contact m (side f) e).2} + m.count ≤
      2 * b * Fintype.card E := by
  let col := side f
  let cost (e : m.replaced b f) : ℕ :=
    if (g.contact m col e).1 ≠ (g.contact m col e).2 then 1 else 0
  have unit (e : m.replaced b f) : cost e ≤ 1 := by
    unfold cost
    split_ifs <;> omega
  have first (e : m.items) (j : Fin 8) :
      (∑ t : Fin (f e j), cost (.inl ⟨e, j, t⟩)) ≤
        if col = decide (4 ≤ j.val) then 0 else f e j := by
    split_ifs with hc
    · have he := g.party_closed m e j
      rw [← hc] at he
      have hz (t : Fin (f e j)) : cost (.inl ⟨e, j, t⟩) = 0 := if_neg (not_not.mpr he)
      simp only [hz, sum_const_zero, le_refl]
    · simpa using sum_le_sum (s := univ) (fun t _ => unit (.inl ⟨e, j, t⟩))
  have bound : ∑ e, cost e ≤ (∑ e, profileScore col (f e)) + Fintype.card m.unpaired * b := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma]
    apply Nat.add_le_add
    · exact sum_le_sum fun e _ => sum_le_sum fun j _ => first e j
    · simpa using sum_le_sum (s := univ) (fun e _ => unit (.inr e))
  have total : (∑ e, ∑ j, f e j) + m.count ≤ m.count * (4 * b) := by
    have h := sum_le_sum (s := univ) (fun e _ => Nat.succ_le_of_lt (hf e))
    simpa only [Nat.succ_eq_add_one, sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul,
      mul_one, m.card_items] using h
  rw [Fintype.card_subtype, card_filter]
  change 2 * (∑ e, cost e) + m.count ≤ _
  have hc := side_bound f
  change 2 * (∑ e, profileScore col (f e)) ≤ _ at hc
  calc
    _ ≤ m.count * (4 * b) + 2 * (Fintype.card m.unpaired * b) := by omega
    _ = _ := by rw [← m.card_partition]; ring

theorem cross_bound (b : ℕ) (f : m.items → Fin 8 → ℕ) (hf : ∀ e, ∑ j, f e j < 4 * b) :
    ∃ col, 2 * Fintype.card {e : m.replaced b f // (g.contact m col e).1 ≠ (g.contact m col e).2}
      + m.count ≤ 2 * b * Fintype.card E :=
  ⟨side f, g.cross_side m b f hf⟩

end Grouping
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Simultaneous replacement of matched bundles

Each matched pair uses the same six-site identity, with its own
selector. Unmatched bundles pass through unchanged. The choices of
row or column contractions can be made after expanding this identity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Spectral Spectral.Tensor Classical

variable {V E : Type} [Fintype V] [Fintype E] {N C : V → Finset V} {Δ D h k : ℕ}
  {B : ℝ} {l : V → Cell h → ℝ} (g : Grouping N C Δ D k B l)
  {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)

namespace Grouping

abbrev Parties := (Σ _ : m.items, Fin 6) ⊕ (V × Cell h)

def locate (col : Bool) : g.Parties m → Site V h
  | .inl ⟨e, j⟩ => g.party m col e j
  | .inr (v, x) => g.route m col v x

private abbrev Demand (b : ℕ) := (Σ _ : m.items, Fin 2 × Fin b) ⊕ (m.unpaired × Fin b)

private def demandIndex (b : ℕ) : Demand g m b ≃ E × Fin b :=
  (((((Equiv.sigmaEquivProd _ _).trans (Equiv.prodAssoc _ _ _).symm).sumCongr (.refl _)).trans
    (Equiv.sumProdDistrib _ _ _).symm).trans (m.partition.prodCongr (.refl _)))

private def untouched {b : ℕ} (e : m.unpaired × Fin b) : (V × Cell h) × (V × Cell h) :=
  ((src e.1.val, ix e.1.val), (dst e.1.val, ix e.1.val))

private def demand0 {b : ℕ} : Demand g m b → g.Parties m × g.Parties m :=
  Packet.together (Packet.parallelDemand (fun _ e => sixDemandPair e.1)) (untouched g m)

def demand {b : ℕ} : E × Fin b → g.Parties m × g.Parties m :=
  demand0 g m ∘ (demandIndex g m b).symm

theorem locate_demand {b : ℕ} (col : Bool) (e : E × Fin b) :
    Prod.map (g.locate m col) (g.locate m col) (g.demand m e) =
      (g.route m col (src e.1) (ix e.1), g.route m col (dst e.1) (ix e.1)) := by
  obtain ⟨q, rfl⟩ := (demandIndex g m b).surjective e
  rw [demand, Function.comp_apply, Equiv.symm_apply_apply]
  rcases q with ⟨q, j, t⟩|⟨q, t⟩
  · exact congrArg (Prod.map (fun p => g.route m col p.1 p.2)
      (fun p => g.route m col p.1 p.2)) (g.rep_demand m col q j)
  · rfl

abbrev Selector (A : ℕ) (H : Finset (Fin 8 → ℕ)) := m.items → Fin A × ↥H

def profile {A H} (i : g.Selector m A H) (v : m.items) : Fin 8 → ℕ := (i v).2.val

def supplies {b : ℕ} {f : m.items → Fin 8 → ℕ} : m.replaced b f → g.Parties m × g.Parties m
  | .inl ⟨e, j, _⟩ => (.inl ⟨e, (sixPair j).1⟩, .inl ⟨e, (sixPair j).2⟩)
  | .inr t => (.inr (untouched g m t).1, .inr (untouched g m t).2)

omit [Fintype E] in
theorem locate_supply {b : ℕ} {f : m.items → Fin 8 → ℕ} (col : Bool) (e : m.replaced b f) :
    Prod.map (g.locate m col) (g.locate m col) (g.supplies m e) = g.contact m col e := by
  rcases e with ⟨q, j, t⟩|⟨q, t⟩ <;> rfl

private def supplyIndex (b z : ℕ) (f : m.items → Fin 8 → ℕ) :
    (m.replaced b f × Fin z) ≃ m.replaced (b * z) (fun q j => f q j * z) :=
  (Equiv.sumProdDistrib _ _ _).trans <| Equiv.sumCongr
    ((Equiv.sigmaProdDistrib _ _).trans <| Equiv.sigmaCongrRight fun _ =>
      (Equiv.sigmaProdDistrib _ _).trans <| Equiv.sigmaCongrRight fun _ => finProdFinEquiv)
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv))

/-- A profile of each selector counts sub-bundles of width `z`. -/
def wireRule {K : Type} [Field K] {b z A : ℕ} {H : Finset (Fin 8 → ℕ)}
    (P : Packet.Rule K (fun e : Fin 2 × Fin (b * z) => sixDemandPair e.1)
      (fun i : Fin A × ↥H => fun e : Σ j : Fin 8, Fin (i.2.1 j * z) => sixPair e.1)) :
    Packet.Rule K (g.demand (b := b * z) m)
      (fun i : g.Selector m A H => fun e : m.replaced b (g.profile m i) × Fin z =>
        g.supplies m e.1) := by
  let all := (Packet.Rule.parallel (fun _ : m.items => P)).keep (untouched g m (b := b * z))
  let old := all.reindex (demandIndex g m (b * z)).symm
  let new := old.supplies_equiv (fun i => supplyIndex g m b z (g.profile m i))
  refine new.congr rfl ?_
  funext i e
  rcases e with ⟨⟨e, j, s⟩|⟨e, s⟩, t⟩ <;> rfl

theorem wireIdentity {K : Type} [Field K] {b z A : ℕ} {H : Finset (Fin 8 → ℕ)}
    (P : Packet K (fun e : Fin 2 × Fin (b * z) => sixDemandPair e.1)
      (fun i : Fin A × ↥H => fun e : Σ j : Fin 8, Fin (i.2.1 j * z) => sixPair e.1)) :
    Packet K (g.demand (b := b * z) m)
      (fun i : g.Selector m A H => fun e : m.replaced b (g.profile m i) × Fin z =>
        g.supplies m e.1) :=
  (g.wireRule m P.rule).packet

end Grouping
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Contracting a matched subround

On the core diagram, tether ends are named exterior wires. The selector
determines which layout to contract. Every surviving bundle still has
exactly `z` bits and the sum of the diagrams is the unmodified tensor.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Spectral Classical

/-- Fixed independently of the subdivision width. -/
structure Gadget (F : Type) [Field F] where
  b : ℕ
  copies : ℕ
  shapes : Finset (Fin 8 → ℕ)
  pos : 0 < b
  cost : ∀ f ∈ shapes, ∑ j, f j < 4 * b
  packet : ∀ z : ℕ, 0 < z →
    Packet F (fun e : Fin 2 × Fin (b * z) => Tensor.sixDemandPair e.1)
      (fun i : Fin copies × ↥shapes => fun e : Σ j : Fin 8, Fin (i.2.1 j * z) => Tensor.sixPair e.1)

theorem gadget_exists (F : Type) [Field F] : Nonempty (Gadget F) :=
  let ⟨b, c, H, hb, hc, h⟩ := Tensor.six_packets F
  ⟨⟨b, c, H, hb, hc, h⟩⟩

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) (G : Diagram F a b) (z : ℕ)

namespace Grouping

abbrev Choice := g.Selector m P.copies P.shapes

abbrev Supply (i : g.Choice m P) := m.replaced P.b (g.profile m i)

abbrev Crossing (i : g.Choice m P) (c : Bool) :=
  {e : g.Supply m P i // (g.contact m c e).1 ≠ (g.contact m c e).2}

def layout (i : g.Choice m P) := side (g.profile m i)

abbrev Survivors (i : g.Choice m P) := g.Crossing m P i (g.layout m P i)

def ends' (i : g.Choice m P) (e : g.Survivors m P i) : Site V h × Site V h :=
  g.contact m (g.layout m P i) e.1

variable {G z}
variable (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z)

def assign (i : g.Choice m P) (v : G.V) :=
  g.route m (g.layout m P i) (s.place v).1 (s.place v).2

private def station (i : g.Choice m P) := g.locate m (g.layout m P i)

private theorem aligned :
    G.Aligned (g.assign m P s) (g.station m P) (g.demand m ∘ s.bits) := by
  intro i e
  have := g.locate_demand m (g.layout m P i) (s.bits e)
  simp only [assign, s.left, s.right, station, Function.comp_apply]
  exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩

abbrev expansion := (g.wireRule m (P.packet z hz).rule).reindex s.bits

abbrev contract (i : g.Choice m P) :=
  G.replaced (g.expansion m P s hz) (g.assign m P s) (g.station m P) i

theorem eval_contract (x : Val a) (y : Val b) :
    ∑ i, (g.contract m P s hz i).eval x y = G.eval x y :=
  G.eval_replaced _ _ _ x y

theorem bound_survivors (i : g.Choice m P) :
    2 * Fintype.card (g.Survivors m P i) + m.count ≤ 2 * P.b * Fintype.card E :=
  g.cross_side m P.b (g.profile m i) (fun t => P.cost _ (i t).2.property)

private abbrev SupplyEnd (i : g.Choice m P) (e : g.Supply m P i × Fin z) :=
  g.supplies m e.1

private theorem across (i : g.Choice m P) (e : g.Supply m P i) :
    (g.contact m (g.layout m P i) e).1 ≠ (g.contact m (g.layout m P i) e).2 ↔
      g.station m P i (g.supplies m e).1 ≠ g.station m P i (g.supplies m e).2 := by
  rw [← g.locate_supply m (g.layout m P i)]
  rfl

private def crossingIndex (i : g.Choice m P) :
    g.Survivors m P i × Fin z ≃ Diagram.Cut (W := g.SupplyEnd m P (z := z)) (g.station m P) i where
  toFun e := ⟨(e.1.val, e.2), (g.across m P i _).mp e.1.property⟩
  invFun e := (⟨e.val.1, (g.across m P i _).mpr e.property⟩, e.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

def remaining (i : g.Choice m P) :
    g.Survivors m P i × Fin z ≃ (g.contract m P s hz i).E :=
  (g.crossingIndex m P i).trans
    (G.cutEdges (g.expansion m P s hz) _ _ (g.aligned m P s) i)

theorem contact_contract (i : g.Choice m P) (t : g.Survivors m P i × Fin z) :
    ((g.contract m P s hz i).source (g.remaining m P s hz i t),
     (g.contract m P s hz i).target (g.remaining m P s hz i t)) = g.ends' m P i t.1 :=
  g.locate_supply m (g.layout m P i) t.1.val

/-- The saving counts individual wire bits, even though matching was
performed on whole bundles. -/
theorem width_contract (i : g.Choice m P) :
    2 * Fintype.card (g.contract m P s hz i).E + m.count * z ≤ 2 * Fintype.card G.E := by
  rw [← Fintype.card_congr (g.remaining m P s hz i), Fintype.card_congr s.bits]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have ht := Nat.mul_le_mul_right z (g.bound_survivors m P i)
  rw [add_mul, mul_assoc 2] at ht
  rw [show 2 * P.b * Fintype.card E * z = 2 * (Fintype.card E * (P.b * z)) by ring] at ht
  exact ht

theorem contraction (i : g.Choice m P) {Z : ℝ} (hZ : 0 ≤ Z)
    (matched : (P.b * z : ℕ) * (Fintype.card E : ℝ) / 4 - Z ≤ (P.b * z : ℕ) * (m.count : ℝ)) :
    (Fintype.card (g.contract m P s hz i).E : ℝ) ≤
      (1 - 1 / (8 * (P.b : ℝ))) * Fintype.card G.E + Z := by
  have hw : 2 * (Fintype.card (g.contract m P s hz i).E : ℝ) + m.count * (z : ℝ) ≤
      2 * (Fintype.card G.E : ℝ) := by exact_mod_cast g.width_contract m P s hz i
  have hb : 1 ≤ (P.b : ℝ) := by exact_mod_cast P.pos
  have hn : Fintype.card G.E = Fintype.card E * (P.b * z) := by
    simpa using Fintype.card_congr s.bits
  have hm : (Fintype.card G.E : ℝ) / (8 * (P.b : ℝ)) ≤ m.count * (z : ℝ) / 2 + Z := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [hn]
    push_cast at matched ⊢
    nlinarith only [matched, mul_le_mul_of_nonneg_right hb hZ, hZ]
  rw [sub_mul, one_mul, one_div_mul_eq_div]
  linarith only [hw, hm]

theorem input_contract (i : g.Choice m P) (t : slots a) :
    ((g.contract m P s hz i).src.symm (.inl t)).1 = g.assign m P s i (G.src.symm (.inl t)).1 := rfl

theorem output_contract (i : g.Choice m P) (t : slots b) :
    ((g.contract m P s hz i).dst.symm (.inl t)).1 = g.assign m P s i (G.dst.symm (.inl t)).1 := rfl

theorem arity_contract (i : g.Choice m P) (v : Site V h) :
    (g.contract m P s hz i).arity v ≤ exterior G (g.assign m P s i) v +
      degree (g.contact (b := P.b) (f := g.profile m i) m (g.layout m P i)) v * z := by
  let col := g.layout m P i
  let edge := g.contact (b := P.b) (f := g.profile m i) m col
  let f (e : g.Supply m P i × Fin z) :=
    Prod.map (g.station m P i) (g.station m P i) (g.supplies m e.1)
  have eqn : f = fun e => edge e.1 := funext fun e => g.locate_supply m col e.1
  have ht := G.arity_replaced (g.expansion m P s hz) (g.assign m P s) (g.station m P)
    (g.aligned m P s) i v
  change (g.contract m P s hz i).arity v ≤ exterior G (g.assign m P s i) v + degree f v at ht
  rwa [eqn, degree_bundle] at ht

theorem load_contract (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    (hedge : ∀ e, dst e ∈ C (src e)) (hl : ∀ v x, 0 ≤ l v x) (hB : 0 ≤ B)
    (hi : ∀ t : V × Cell h,
      (P.b * z : ℕ) * (degree (fun e => ((src e, ix e), (dst e, ix e))) t : ℝ) ≤ l t.1 t.2)
    (he : ∀ t, (exterior G s.place t : ℝ) ≤ l t.1 t.2)
    (i : g.Choice m P) (v : Site V h) :
    ((g.contract m P s hz i).arity v : ℝ) ≤ 9 * (near C Δ v).card * ((2 : ℝ) ^ k * B) := by
  let col := g.layout m P i
  let f (t : V × Cell h) := g.route m col t.1 t.2
  have h₁ : (exterior G (g.assign m P s i) v : ℝ) ≤ (near C Δ v).card * ((2 : ℝ) ^ k * B) := by
    change (exterior G (f ∘ s.place) v : ℝ) ≤ _
    rw [exterior_comp]
    refine le_trans ?_ (g.route_load m cs sub hedge hl hB col v)
    exact Finset.sum_le_sum fun t _ => by split_ifs <;> first | exact he t | exact le_rfl
  have hb : 0 < (P.b : ℝ) := Nat.cast_pos.mpr P.pos
  have h₂ := g.contact_load m cs sub hedge hl hB P.b P.pos (g.profile m i)
    (fun t => P.cost _ (i t).2.property) (P.b * z : ℕ) (Nat.cast_pos.mpr (Nat.mul_pos P.pos hz))
    hi col v
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hb.ne'] at h₂
  have ht := (Nat.cast_le (α := ℝ)).mpr (g.arity_contract m P s hz i v)
  rw [Nat.cast_add, Nat.cast_mul] at ht
  dsimp only [col] at h₂
  linarith only [ht, h₁, h₂]

end Grouping
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Contracting on a projected host

Surviving core bundles have both ends in one group. Reassign tether
ends and frozen charges by the same layout, keeping their names intact.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet

open Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h a z Δ D k : ℕ} {B : ℝ} {P : Gadget F} {G : HostNet F L h (P.b * z)}
  (s : G.Projection Δ D a) (g : Grouping G.N G.C Δ D k B G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix)
  (hz : 0 < z) (hle : Δ ≤ D) (i : g.Choice m P)

private theorem keep (col : Bool) (v : G.V) (t : Cell h) :
    s.frozen (s.place (g.route m col v t)).1 ↔ G.frozen v := by
  rw [s.keep]
  rcases g.route_cases m col v t with he | ⟨e, he, _, _, ht⟩
  · rw [he]; rfl
  · rw [ht, ← he]
    exact iff_of_false (G.core (m.mate e)).2 (G.core e.val).1

private theorem active (col : Bool) (e : m.items) (j : Fin 6) :
    ¬s.frozen (s.place (g.party m col e j)).1 := by
  unfold Grouping.party
  rw [keep]
  obtain ⟨h₁, h₂⟩ := G.core (m.mate e)
  obtain ⟨h₃, h₄⟩ := G.core e.val
  fin_cases j
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · cases col <;> assumption
  · cases col <;> assumption

private theorem surviving (e : g.Survivors m P i) :
    let t := g.ends' m P i e
    (s.place t.1).2 = (s.place t.2).2 ∧ (s.place t.2).1 ∈ s.C (s.place t.1).1 :=
  s.core _ _ (g.contact_mem m G.cs G.sub G.edge _ e.val)

def assignment (p : G.V × Cell h) : s.W × Cell a :=
  s.place (g.route m (g.layout m P i) p.1 p.2)

theorem port_contract (q : slots x ⊕ slots y) :
    s.place (portEnd (g.contract m P G.units hz i) q) =
      assignment s g m i (G.units.place (portEnd G.diagram q)) := by
  cases q <;> rfl

def contracted : HostNet F L a z where
  diagram := g.contract m P G.units hz i
  V := s.W
  E := g.Survivors m P i
  src e := (s.place (g.ends' m P i e).1).1
  dst e := (s.place (g.ends' m P i e).2).1
  ix e := (s.place (g.ends' m P i e).1).2
  units := {
    place := s.place
    bits := (g.remaining m P G.units hz i).symm
    left e := by
      obtain ⟨p, rfl⟩ := (g.remaining m P G.units hz i).surjective e
      rw [Equiv.symm_apply_apply]
      exact congrArg (fun q => s.place q.1) (g.contact_contract m P G.units hz i p)
    right e := by
      obtain ⟨p, rfl⟩ := (g.remaining m P G.units hz i).surjective e
      rw [Equiv.symm_apply_apply, (surviving s g m i p.1).1]
      exact congrArg (fun q => s.place q.2) (g.contact_contract m P G.units hz i p) }
  past := G.carried (assignment s g m i)
  park := assignment s g m i ∘ G.park
  frozen := s.frozen
  N := s.N
  C := s.C
  ns := s.ns
  cs := s.cs
  sub := s.sub
  kept t := (keep s g m _ _ _).mpr (G.kept t)
  core e := by
    change ¬s.frozen (s.place (g.contact m _ e.val).1).1 ∧
      ¬s.frozen (s.place (g.contact m _ e.val).2).1
    rcases e with ⟨⟨e, j, t⟩ | ⟨e, t⟩, _⟩
    · exact ⟨active s g m _ e _, active s g m _ e _⟩
    · exact ⟨mt (keep s g m _ _ _).mp (G.core e.val).1,
        mt (keep s g m _ _ _).mp (G.core e.val).2⟩
  edge e := (surviving s g m i e).2
  tether q := by
    obtain ⟨hc, hi, he⟩ := G.tether q
    dsimp only
    rw [port_contract]
    refine ⟨mt (keep s g m _ _ _).mp hc, ?_⟩
    unfold assignment
    simp only [Function.comp_apply, ← hi]
    exact s.full _ _ (g.contact_full m G.cs G.sub G.edge G.ns hle _ he _)

theorem contracted_X : (contracted s g m hz hle i).X =
    Fintype.card (g.contract m P G.units hz i).E := by
  rw [← Fintype.card_congr (g.remaining m P G.units hz i), Fintype.card_prod, Fintype.card_fin]
  rfl

theorem choice_card :
    Fintype.card (g.Choice m P) ≤ (P.copies * P.shapes.card + 1) ^ (Fintype.card G.E) := by
  have hm : Fintype.card m.items ≤ Fintype.card G.E := Fintype.card_subtype_le _
  change Fintype.card (m.items → Fin P.copies × ↥P.shapes) ≤ _
  rw [Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) hm)

theorem contracted_load (hB : 0 ≤ B) (p : Site G.V h) :
    (contracted s g m hz hle i).load (s.place p).1 (s.place p).2 ≤
      9 * (near G.C Δ p).card * ((2 : ℝ) ^ k * B) := by
  let Q := contracted s g m hz hle i
  let c := g.layout m P i
  let r := assignment s g m i
  have outside := G.reassign Q r rfl (port_contract s g m hz i) rfl (s.place p)
  have hr : push r (Function.uncurry G.load) (s.place p) ≤
      (near G.C Δ p).card * ((2 : ℝ) ^ k * B) := by
    have he := g.route_load m G.cs G.sub G.edge G.load_nonneg hB c p
    simpa only [push, r, assignment, s.place.injective.eq_iff, c, Function.uncurry_def] using he
  let edge := g.contact (b := P.b) (f := g.profile m i) m c
  let emb : g.Survivors m P i ↪ g.Supply m P i := ⟨Subtype.val, Subtype.val_injective⟩
  have eqn : (Q.pair : g.Survivors m P i → _) =
      fun e => Prod.map s.place s.place ((edge ∘ emb) e) := by
    funext e
    apply Prod.ext
    · rfl
    · exact Prod.ext rfl (surviving s g m i e).1
  have hd : degree Q.pair (s.place p) ≤ degree edge p := by
    rw [eqn]
    change degree (fun e => Prod.map s.place s.place ((edge ∘ emb) e)) (s.place p) ≤ degree edge p
    rw [degree_map (edge ∘ emb) s.place]
    simpa only [s.place.injective.eq_iff, sum_ite_eq', mem_univ, ite_true] using degree_select edge emb p
  have hi (t : G.V × Cell h) : ((P.b * z : ℕ) : ℝ) * degree G.pair t ≤ G.load t.1 t.2 := by
    rw [mul_comm]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load t.1 t.2)
  have ht := g.contact_load m G.cs G.sub G.edge G.load_nonneg hB P.b P.pos (g.profile m i)
    (fun t => P.cost _ (i t).2.property) (P.b * z : ℕ) (Nat.cast_pos.mpr (Nat.mul_pos P.pos hz))
    hi c p
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr P.pos.ne')] at ht
  have cost := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hd) (Nat.cast_nonneg z)
  change Q.load _ _ ≤ _
  change z * (degree edge p : ℝ) ≤ _ at ht
  rw [mul_comm (z : ℝ)] at ht
  exact (outside.trans (add_le_add hr (cost.trans ht))).trans_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-!
# Simultaneous contraction of dyadic groups

Treat the group prefix as an extra host coordinate while packing.
Projection then returns that prefix to the block index. The resulting
host bounds are independent of the number of groups.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet

open Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h u z : ℕ}

omit [Field F] in
theorem outgoing (G : HostNet F L h u) (v : G.V) (i : Cell h) :
    (u : ℝ) * (univ.filter fun e => G.src e = v ∧ G.ix e = i).card ≤ G.load v i := by
  have count : (univ.filter fun e => G.src e = v ∧ G.ix e = i).card ≤ degree G.pair (v, i) := by
    unfold degree
    apply le_trans _ (Nat.le_add_right _ _)
    simp [Fintype.card_subtype, pair]
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (Nat.cast_nonneg _)).trans
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load v i))

omit [Field F] [Fintype T] in
theorem diagram_width (G : HostNet F L h u) : Fintype.card G.diagram.E = G.X := by
  simpa [X] using Fintype.card_congr G.units.bits

theorem projected_bounds (P : Gadget F) (G : HostNet F L h (P.b * z)) (hz : 0 < z)
    (a k Δ D : ℕ) (hΔ : 0 < Δ) (hle : Δ ≤ D) (ah : a ≤ h)
    (B σ : ℝ) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (bounds : G.Bounded Δ D B)
    (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B (G.regroup a ah).load)
    (m : Matching (g.ends (G.regroup a ah).src (G.regroup a ah).ix)
      (g.ends (G.regroup a ah).dst (G.regroup a ah).ix) (G.regroup a ah).ix)
    (matched : (G.X : ℝ) / 4 - (L.Z + σ) ≤ (P.b * z : ℕ) * (m.count : ℝ)) (i : g.Choice m P) :
    let q := contracted (G.project a ah Δ D hle) g m hz hle
    Fintype.card (q i).V ≤ 2 * 2 ^ (h - a) * Fintype.card G.V ∧
        (q i).Bounded ((4 * Δ) ^ 900) ((4 * D) ^ 900) (9 * ((4 * Δ) ^ 300 : ℕ) * ((2 : ℝ) ^ k * B)) ∧
        ((q i).X : ℝ) ≤ (1 - 1 / (8 * (P.b : ℝ))) * G.X + (L.Z + σ) ∧
        G.Preserves (q i) ∧ (q i).mass = G.mass + 2 * G.X ∧ G.Tracks (q i) ((Δ + 1) * 2) := by
  let H := G.regroup a ah
  have hb := G.regroup_bounded a ah bounds
  let s : H.Projection Δ D a := G.project a ah Δ D hle
  let q := contracted s g m hz hle
  refine ⟨Site.card _ _, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨cube_near_card G.C Δ hΔ bounds.1, cube_near_card G.N D (hΔ.trans_le hle) bounds.2.1,
      fun v x => ?_⟩
    obtain ⟨p, he⟩ := s.place.surjective (v, x)
    have ht := contracted_load s g m hz hle i hB p
    rw [he] at ht
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (near_card H.C Δ hΔ hb.1 p)) (by norm_num)
  · have ht := g.contraction m P H.units hz i (add_nonneg L.total_nonneg hσ) (by
      have he : Fintype.card (G.regroup a ah).E = Fintype.card G.E := rfl
      simpa only [X, Nat.cast_mul, he, mul_comm (Fintype.card G.E : ℝ)] using matched)
    erw [H.diagram_width, ← contracted_X s g m hz hle i] at ht
    exact ht
  · refine ⟨assignment s g m i ∘ splitAddr G.V a ah, rfl, port_contract s g m hz i,
      ⟨prefixMap ah, prefixMap_onto ah, ?_⟩,
      Σ d : Fin (h - a + 1), Cell d.val, inferInstance, Equiv.refl _, ?_⟩
    · intro q
      let t := splitAddr G.V a ah q
      have near := g.route_near m H.cs H.sub H.edge (g.layout m P i) t.1 t.2
      exact (split_near G.C Δ near).1.symm
    · intro j
      let t := H.park j
      change (g.route m (g.layout m P i) t.1 t.2).1.1 = _
      rcases g.route_cases m (g.layout m P i) t.1 t.2 with he | ⟨e, he, _⟩
      · rw [he]; rfl
      · exact ((H.core e.val).1 (he.symm ▸ H.kept j)).elim

  · have hc := H.carry_sum (assignment s g m i)
    rw [regroup_mass, regroup_X] at hc
    exact hc
  · let f : (q i).V ≃ G.V × (Σ j : Fin (h - a + 1), Cell j.val) := Equiv.refl _
    refine tracks_of_slots f (fun v => insert v (G.C v)) ?_ ?_ (by norm_num)
      (Site.card _ _) ?_
    · intro u v he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (G.cs _ _ he)
    · exact fun v => (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (bounds.1 v) _)
    · intro j
      let t := H.units.place (portEnd H.diagram j)
      have he := (mem_near _ _ _ _).mp (g.route_near m H.cs H.sub H.edge (g.layout m P i) t.1 t.2)
      unfold tip
      rw [show (q i).units.place (portEnd (q i).diagram j) = _ from port_contract s g m hz i j]
      change (g.route m (g.layout m P i) t.1 t.2).1.1 ∈ insert t.1.1 (G.C t.1.1)
      rcases he with he | he
      · rw [he]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((mem_inGroup _ _ _ _).mp he.1).1

theorem subround (P : Gadget F) (G : HostNet F L h (P.b * z)) (hz : 0 < z)
    (a k Δ D : ℕ) (hΔ : 0 < Δ) (hle : Δ ≤ D) (hk : 1 ≤ k) (ha : a + k ≤ h)
    (B σ : ℝ) (hB : 0 < B) (bounds : G.Bounded Δ D B)
    (hbins : 256 * (coreBins Δ + 1) ≤ 2 ^ k)
    (slack : (2 : ℝ) ^ k * B * (Fintype.card G.V * 2 ^ a : ℕ) ≤ σ) :
    ∃ (I : Type) (_ : Fintype I) (q : I → HostNet F L a z),
      Fintype.card I ≤ (P.copies * P.shapes.card + 1) ^ (Fintype.card G.E) ∧
      (∀ x y, ∑ i, (q i).diagram.eval x y = G.diagram.eval x y) ∧
      ∀ i, Fintype.card (q i).V ≤ 2 * 2 ^ (h - a) * Fintype.card G.V ∧
        (q i).Bounded ((4 * Δ) ^ 900) ((4 * D) ^ 900) (9 * ((4 * Δ) ^ 300 : ℕ) * ((2 : ℝ) ^ k * B)) ∧
        ((q i).X : ℝ) ≤ (1 - 1 / (8 * (P.b : ℝ))) * G.X + (L.Z + σ) ∧
        G.Preserves (q i) ∧ (q i).mass = G.mass + 2 * G.X ∧ G.Tracks (q i) ((Δ + 1) * 2) := by
  have ah : a ≤ h := by omega
  let H := G.regroup a ah
  have hb : H.Bounded Δ D B := G.regroup_bounded a ah bounds
  have hs : (2 : ℝ) ^ k * B * Fintype.card H.V ≤ σ := by
    change (2 : ℝ) ^ k * B * Fintype.card (G.V × Cell a) ≤ σ
    rwa [Fintype.card_prod, card_cell]
  have hm : (∑ v, ∑ i, H.load v i) ≤ 2 * ((P.b * z : ℕ) * (Fintype.card H.E : ℝ) + L.Z) := by
    simpa only [X, Nat.cast_mul, mul_add, mul_comm (Fintype.card H.E : ℝ)] using H.sum_load
  obtain ⟨g, m, matched⟩ := pack_subround H.N H.C Δ D hΔ (hΔ.trans_le hle)
    H.ns H.cs H.sub hb.2.1 hb.1 hk (by omega) B hB H.load
    (fun v i => ⟨H.load_nonneg v i, hb.2.2 v i⟩) H.src H.dst H.ix (P.b * z : ℕ)
    L.Z σ (Nat.cast_pos.mpr (Nat.mul_pos P.pos hz)) L.total_nonneg H.outgoing H.edge
    hbins hs hm
  let s : H.Projection Δ D a := G.project a ah Δ D hle
  let q := contracted s g m hz hle
  refine ⟨g.Choice m P, inferInstance, q, choice_card g m,
    g.eval_contract m P H.units hz, ?_⟩
  apply G.projected_bounds P hz a k Δ D hΔ hle ah B σ hB.le (le_trans (by positivity) hs) bounds g m
  have he : Fintype.card H.E = Fintype.card G.E := rfl
  simp only [he, X, Nat.cast_mul, mul_comm (Fintype.card G.E : ℝ)] at matched ⊢
  exact matched

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-! # Transporting a contraction and a reset to a larger field -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open HostNet

variable {F : Type} [Field F]

/-- Extend the local factors of a packet along a field homomorphism.
The supply graph and selector set are unchanged. -/
private theorem map_packet {S E I K : Type} {J : I → Type}
    [Fintype S] [Fintype E] [Fintype I] [∀ i, Fintype (J i)] [Field K]
    {D : E → S × S} {W : (i : I) → J i → S × S}
    (f : F →+* K) (h : Spectral.Packet F D W) : Spectral.Packet K D W := by
  classical
  obtain ⟨a, hl, he⟩ := h
  refine ⟨fun i v x y z => f (a i v x y z),
    fun i v x y z x' y' z' hx hy hz => congrArg f (hl i v x y z x' y' z' hx hy hz), ?_⟩
  intro x y
  simpa only [apply_ite, map_one, map_zero, map_sum, map_prod] using congrArg f (he x y)

abbrev Gadget.extend (P : Gadget F) (K : Type) [Field K] [Algebra F K] : Gadget K :=
  ⟨P.b, P.copies, P.shapes, P.pos, P.cost, fun z h => map_packet (algebraMap F K) (P.packet z h)⟩

abbrev Rotor.extend {Y w : ℕ} (R : Rotor F Y w) (K : Type) [Field K] [Algebra F K] :
    Rotor K Y w :=
  ⟨R.V, R.E, R.pos, R.degree, fun σ => map_packet (algebraMap F K) (R.packet σ)⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Packing.Beat -/
/-! # Quantitative reduction bounds for one subround and one reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open HostNet

variable {F : Type} [Field F]

def Gadget.ratio (P : Gadget F) : ℝ := 1 - 1 / (8 * (P.b : ℝ))

theorem Gadget.ratio_bounds (P : Gadget F) : 0 ≤ P.ratio ∧ P.ratio < 1 := by
  have hp : (1 : ℝ) ≤ P.b := by exact_mod_cast P.pos
  have hb : 1 ≤ 8 * (P.b : ℝ) := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr hb), sub_lt_self _ (by positivity)⟩

def degreePower : ℕ := 2700

namespace Reduction

/-- Each elementary step adds exactly the old bit incidences. -/
private theorem mass_step {m n K x : ℕ} {z : ℝ} (hn : n = m + 2 * x)
    (hK : 1 ≤ K) (hz : 0 ≤ z) : (n : ℝ) ≤ m + 2 * (K : ℝ) * (x + z) := by
  rw [hn]
  push_cast
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  exact add_le_add le_rfl
    (mul_le_mul (by linarith) (le_add_of_nonneg_right hz) (by positivity) (by positivity))

private theorem scale {h k K r a H : ℕ} {B σ : ℝ} (hb : 0 ≤ B) (hk : 2 ^ k ≤ K)
    (ha : a + 1 * r ≤ h) (hr : K ≤ 2 ^ r) (slack : (K : ℝ) * B * (H * 2 ^ h : ℕ) ≤ σ * (2 : ℝ) ^ r) :
    a + k ≤ h ∧ (2 : ℝ) ^ k * B * (H * 2 ^ a : ℕ) ≤ σ := by
  have hkr : k ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hk.trans hr)
  refine ⟨by omega, le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ r)⟩
  apply le_trans _ slack
  push_cast
  rw [mul_assoc, mul_assoc (H : ℝ), ← pow_add]
  gcongr
  · exact_mod_cast hk
  · norm_num
  · omega

private theorem cubic {D : ℕ} (h : 3 ≤ D) : 4 * D ≤ D ^ 3 := by
  have hs : 4 ≤ D ^ 2 := by nlinarith
  exact (Nat.mul_le_mul_right D hs).trans_eq (pow_succ _ _).symm

theorem power_growth {D : ℕ} (hd : 3 ≤ D) (n z : ℕ) (hz : z = 3 * n) : (4 * D) ^ n ≤ D ^ z := by
  subst z
  rw [pow_mul]
  exact Nat.pow_le_pow_left (cubic hd) _

theorem subround (P₀ : Gadget F) (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ K, ∀ (L : Type) [Field L] [Algebra F L],
      Reduction L Δ (Δ ^ degreePower) P₀.b 1 degreePower K P₀.ratio 1 := by
  let k := 256 * (coreBins Δ + 1)
  let T₀ := P₀.copies * P₀.shapes.card + 1
  let B₀ := 9 * (4 * Δ) ^ 300 * 2 ^ k
  let K := 2 * (Δ + 1) + 2 ^ k + T₀ + B₀
  have hpos : 1 ≤ k := by unfold k; omega
  have hk : 2 ^ k ≤ K := by unfold K; omega
  have : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
  have htwo : 2 ≤ K := by unfold K; omega
  have grow (D : ℕ) (hd : 3 ≤ D) : (4 * D) ^ 900 ≤ D ^ degreePower := power_growth hd 900 degreePower rfl
  refine ⟨K, fun L₀ _ _ => ?_⟩
  let P := P₀.extend L₀
  change Reduction L₀ Δ (Δ ^ degreePower) P.b 1 degreePower K P.ratio 1
  refine ⟨P.pos, by omega, fun D h => Nat.pow_le_pow_left h _, P.ratio_bounds.1, by norm_num, ?_⟩
  intro T _ x y L h u G z r a D M B σ hz hu huB hD hb hσ ha hr slack budget
  subst u
  have hzu : z ≤ P.b * z := Nat.le_mul_of_pos_left _ P.pos
  have hB : 0 < B := (Nat.cast_pos.mpr (hz.trans_le hzu)).trans_le huB
  obtain ⟨ha', hs⟩ := scale hB.le hk ha hr slack
  obtain ⟨I, _, q, hc, he, ho⟩ := G.subround P hz a k Δ D (by omega) hD hpos ha' B σ hB hb
    Nat.lt_two_pow_self.le hs
  refine ⟨I, inferInstance, q, hc.trans ?_, he, fun i => ?_⟩
  · have hE : Fintype.card G.E ≤ M := by
      have hx : (G.X : ℝ) ≤ (M : ℝ) * z := (le_add_of_nonneg_right (add_nonneg L.total_nonneg hσ)).trans budget
      have ht : G.X ≤ M * z := by exact_mod_cast hx
      exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hzu).trans ht) hz
    have ht : T₀ ≤ 2 ^ K := (show T₀ ≤ K by unfold K; omega).trans Nat.lt_two_pow_self.le
    rw [pow_mul]
    exact (Nat.pow_le_pow_left ht _).trans (Nat.pow_le_pow_right (by positivity) hE)
  · obtain ⟨hs, hb, hw, hp, hmass, tk⟩ := ho i
    refine ⟨hp, (G.seats_le (q i) (by omega) hs).trans (Nat.mul_le_mul_right _ htwo),
      hb.mono (grow _ hΔ) (grow _ (hΔ.trans hD)) ?_, by simpa only [Gadget.ratio, one_mul],
      mass_step hmass (by omega) (add_nonneg L.total_nonneg hσ), tk.mono (by unfold K; omega)⟩
    have ht : (B₀ : ℝ) ≤ K := Nat.cast_le.mpr (by unfold K; omega)
    simpa only [B₀, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_assoc] using
      mul_le_mul_of_nonneg_right ht hB.le

theorem degree_reset {D Y : ℕ} (hD : 3 ≤ D) :
    3 + terminalWidth D Y ≤ D ^ (900 + Y + 1) := by
  have a : (4 * D) ^ 300 ≤ D ^ 900 := power_growth hD 300 900 rfl
  have b : Y ≤ D ^ Y := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have c : 3 ≤ D ^ (900 + Y) := hD.trans (Nat.le_self_pow (by omega) _)
  have ht : terminalWidth D Y ≤ D ^ (900 + Y) := by
    rw [pow_add]
    exact Nat.mul_le_mul a b
  rw [pow_succ]
  exact (Nat.add_le_add c ht).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))

theorem reset {Y w Δ : ℕ} (R : Rotor F Y w) (hY : 0 < Y) (hw : 0 < w)
    (hΔ : 3 ≤ Δ) (enough : 4 * coreBins Δ ≤ Y)
    (c : ℝ) (hc : 0 ≤ c) (hR : (Fintype.card R.E : ℝ) ≤ c * Y * w) :
    ∃ K, ∀ (L : Type) [Field L] [Algebra F L],
      Reduction L Δ 3 1 1 (900 + Y + 1) K (2 * resetWidth c w) (2 * resetWidth c w) := by
  obtain ⟨k, step⟩ := HostNet.reset hY hw (by omega) enough c hc
  let K := resetPositions R Δ + 89 * 2 ^ k + 1
  have hk : 2 ^ k ≤ K := by unfold K; omega
  have hW : 0 ≤ resetWidth c w := by unfold resetWidth; positivity
  refine ⟨K, fun L₀ _ _ => ?_⟩
  refine ⟨by decide, by unfold K; omega,
    fun D hd => (hΔ.trans hd).trans (Nat.le_self_pow (by omega) _), by positivity, by positivity, ?_⟩
  intro T _ x y L h u G z r a D M B σ hz hu huB hD hb hσ ha hr slack _
  rw [one_mul] at hu
  subst z
  have hB := (Nat.cast_nonneg u).trans huB
  obtain ⟨ha', hs⟩ := scale hB hk ha hr slack
  obtain ⟨Q, he, hq, hd, hw, hp, hmass, tk⟩ := step L₀ (R.extend L₀) hR T x y L h a u D B σ G ha' hD hb hz huB hs
  change Fintype.card Q.V ≤ resetPositions R Δ * 2 ^ (h - a) * Fintype.card G.V at hq
  change G.Tracks Q (resetPositions R Δ + 1) at tk
  refine Expands.single Q he hp ⟨(G.seats_le Q (by omega) hq).trans ?_,
    hd.mono le_rfl (degree_reset (hΔ.trans hD)) ?_, hw.trans ?_,
    mass_step hmass (by unfold K; omega) (add_nonneg L.total_nonneg hσ),
    tk.mono (by unfold K; omega)⟩
  · exact Nat.mul_le_mul_right _ (by unfold K; omega)
  · apply mul_le_mul_of_nonneg_right _ hB
    exact_mod_cast (show 89 * 2 ^ k ≤ K by unfold K; omega)
  · linarith [mul_nonneg hW hσ]

end Reduction
end OAI.LinearAlgebra.MatrixExponent.Packing
end

section
/-!
# Choosing the number of subrounds and the rotor

Choose a sufficiently small tagged-permutation exponent, then let the
number of subrounds grow in fixed strides. The address length grows
exponentially in the number of strides. Its small power grows as
`2 ^ i`, which the contraction absorbs geometrically.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Filter

private theorem enough_rows (D k t : ℕ) (ht : 0 < t) (Δ : ℕ) (hΔ : Δ ≤ D ^ (k ^ t)) :
    4 * Δ * 2 ^ (64 * Nat.clog 2 (2 * Δ)) ≤ 2 ^ (2 ^ (131 * (D + 1) * (k + 1) * t)) := by
  let j := (D + 1) * (k + 1) ^ t
  have hj : 0 < j := by unfold j; positivity
  have hd : Δ ≤ 2 ^ j := calc
    _ ≤ D ^ (k ^ t) := hΔ
    _ ≤ (2 ^ D) ^ (k ^ t) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ 2 ^ j := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul (Nat.le_succ D) (Nat.pow_le_pow_left (Nat.le_succ k) _))
  have hl : Nat.clog 2 (2 * Δ) ≤ j + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  have hy : 131 * j ≤ 2 ^ (131 * (D + 1) * (k + 1) * t) := calc
    _ ≤ (131 * (D + 1) * (k + 1)) ^ t := by
      rw [mul_pow]
      simpa only [j, mul_assoc] using
        Nat.mul_le_mul_right ((k + 1) ^ t) (Nat.le_self_pow ht.ne' (131 * (D + 1)))
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  calc
    _ ≤ 2 ^ 2 * 2 ^ j * 2 ^ (64 * Nat.clog 2 (2 * Δ)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hd)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Either source of inexpensive rotors supplies arbitrarily large
address lengths with a polynomially bounded payload. -/
private theorem frequent_tag {F : Type} [Field F] (tag : Radix.WideTag F ∨ ¬Tagged.Hard F)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (A : ℕ) (C : ℝ), ∀ n : ℕ, ∃ y m : ℕ, 0 < y ∧ n ≤ y ∧ Radix.Tag F y (y ^ A) m ∧
      (m : ℝ) ≤ C * (2 : ℝ) ^ y * (y ^ A : ℕ) * (y : ℝ) ^ ζ := by
  rcases tag with h | h
  · obtain ⟨A, _, C, h⟩ := h ζ hζ
    refine ⟨A, C, fun n => ?_⟩
    obtain ⟨m, hm, hc⟩ := h (n + 1) _ (by omega) le_rfl
    exact ⟨n + 1, m, by omega, by omega, hm, hc⟩
  refine ⟨1, 1, fun n => ?_⟩
  simp only [pow_one, one_mul]
  by_contra! bad
  apply h
  refine ⟨ζ, hζ, ?_⟩
  filter_upwards [eventually_gt_atTop n] with y hy m hm
  exact (bad y m (by omega) hy.le hm).le

/-- Choose the contraction count from the available address length.
Even an arbitrarily sparse sequence of good lengths suffices. -/
theorem choose_rotor {F : Type} [Field F] (tag : Radix.WideTag F ∨ ¬Tagged.Hard F) (D k : ℕ)
    (ρ B : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hB : 0 ≤ B) :
    ∃ (t y w : ℕ) (R : Rotor F (2 ^ y) w) (c : ℝ),
      0 < t ∧ 0 < w ∧ 1 ≤ c ∧
      (Fintype.card R.V : ℝ) + Fintype.card R.E ≤ c * (2 : ℝ) ^ y * w ∧
      (∀ Δ ≤ D ^ (k ^ t), 4 * Δ * 2 ^ (64 * Nat.clog 2 (2 * Δ)) ≤ 2 ^ y) ∧
      B * (1 + c + Nat.clog 2 w) * ρ ^ t ≤ 1 / 2 := by
  let b := 131 * (D + 1) * (k + 1)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨p, hp, hsmall⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ').eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 4))).exists
  let ζ : ℝ := 1 / ((b : ℝ) * p)
  have hζ : 0 < ζ := by unfold ζ; positivity
  obtain ⟨A, C, htag⟩ := frequent_tag tag hζ
  let K := B * (2 + 6 * |C| + b * p * A)
  have tend := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 2 * ρ ^ p by positivity)
    (show 2 * ρ ^ p < 1 by linarith)
  have lim := tend.const_mul K
  rw [mul_zero] at lim
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (lim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)))
  let u := 2 ^ (b * p)
  have hu : 1 < u := one_lt_pow₀ (by decide) (Nat.mul_pos hb hp).ne'
  obtain ⟨y, m, hy, hlo, hnet, hs⟩ := htag (u ^ i₀)
  let i := Nat.log u y
  obtain ⟨hi, hdec⟩ := hi₀ i (Nat.le_log_of_pow_le hu hlo)
  let t := p * i
  have ht : 0 < t := Nat.mul_pos hp hi
  have low : 2 ^ (b * t) ≤ y := by
    rw [show b * t = (b * p) * i from (mul_assoc _ _ _).symm, pow_mul]
    exact Nat.pow_log_le_self u hy.ne'
  have up : y ≤ 2 ^ (b * p * (i + 1)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_of_log_lt hu (Nat.lt_succ_self i)).le
  have scale : (y : ℝ) ^ ζ ≤ 2 * (2 : ℝ) ^ i := calc
    _ ≤ ((2 : ℝ) ^ (b * p * (i + 1))) ^ ζ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast up) hζ.le
    _ = (2 : ℝ) ^ (i + 1) := by
      rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast 2 (i + 1)]
      congr 1
      simp only [ζ, Nat.cast_mul]
      field_simp
    _ = _ := pow_succ' _ _
  have clog : Nat.clog 2 (y ^ A) ≤ b * p * A * 2 ^ i := by
    apply Nat.clog_le_of_le_pow
    refine (Nat.pow_le_pow_left up A).trans ?_
    rw [← pow_mul, mul_right_comm (b * p)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
  obtain ⟨R, hv, he⟩ := Rotor.of_tag hnet
  let c := 1 + 6 * |C| * (2 : ℝ) ^ i
  refine ⟨t, y, y ^ A, R, c, ht, by positivity, le_add_of_nonneg_right (by positivity), ?_, ?_, ?_⟩
  · rw [hv]
    have hem : (Fintype.card R.E : ℝ) ≤ 2 * m := by
      exact_mod_cast (show Fintype.card R.E ≤ 2 * m by omega)
    calc
      _ ≤ 3 * (m : ℝ) := by linarith
      _ ≤ 3 * (|C| * (2 : ℝ) ^ y * (y ^ A : ℕ) * (2 * (2 : ℝ) ^ i)) := by
        apply mul_le_mul_of_nonneg_left (hs.trans ?_) (by norm_num)
        gcongr
        exact le_abs_self _
      _ ≤ _ := by unfold c; nlinarith [show 0 ≤ (2 : ℝ) ^ y * (y ^ A : ℕ) by positivity]
  · intro Δ hΔ
    exact (enough_rows D k t ht Δ hΔ).trans (Nat.pow_le_pow_right (by decide) low)
  · have ha : (Nat.clog 2 (y ^ A) : ℝ) ≤ (b : ℝ) * p * A * (2 : ℝ) ^ i := by exact_mod_cast clog
    have hfact : 1 + c + Nat.clog 2 (y ^ A) ≤ (2 + 6 * |C| + (b : ℝ) * p * A) * (2 : ℝ) ^ i := by
      unfold c
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := i)]
    calc
      _ ≤ B * ((2 + 6 * |C| + (b : ℝ) * p * A) * (2 : ℝ) ^ i) * ρ ^ t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfact hB) (by positivity)
      _ = K * (2 * ρ ^ p) ^ i := by simp only [t, K, mul_pow, pow_mul, mul_assoc]
      _ ≤ _ := hdec.le

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Reduction of core width

Use a fixed number of contracting subrounds followed by a degree
reset. Choose the rotor large enough for the degree at the last
subround and cheap enough for the contraction to absorb its cost.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open HostNet

variable {F : Type} [Field F]

namespace Reduction

theorem relax {Δ Δ' b n e K K' : ℕ} {ρ ρ' C C' : ℝ}
    (p : Reduction F Δ Δ' b n e K ρ C) (hK : K ≤ K') (hρ : ρ ≤ ρ') (hc : C ≤ C') :
    Reduction F Δ Δ' b n e K' ρ' C' := by
  refine ⟨p.unit, p.overhead.trans_le hK, p.degree, p.factor.trans hρ, p.loss.trans hc, ?_⟩
  intro T _ x y L h u G z r a D M B σ hz hu hub hd hb hs ha hr hsl hbud
  have hB := (Nat.cast_nonneg u).trans hub
  have hKB := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK) hB
  have he := p.run G z r a D M B σ hz hu hub hd hb hs ha (hK.trans hr)
    ((mul_le_mul_of_nonneg_right hKB (Nat.cast_nonneg _)).trans hsl) hbud
  refine he.mono (Nat.mul_le_mul_right _ hK) ?_
  rintro Q ⟨hs', hb', hw, hm, t⟩
  exact ⟨hs'.trans (Nat.mul_le_mul_right _ hK), hb'.mono le_rfl le_rfl hKB,
    hw.trans (add_le_add (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right hc (add_nonneg L.total_nonneg hs))),
    hm.trans (by have := L.total_nonneg; gcongr), t.mono hK⟩

theorem subrounds (P : Gadget F) (Δ : ℕ) (hΔ : 3 ≤ Δ) (t : ℕ) (ht : 0 < t) :
    ∃ K, ∀ (L : Type) [Field L] [Algebra F L],
      Reduction L Δ (Δ ^ (degreePower ^ t)) (P.b ^ t) t (degreePower ^ t) K (P.ratio ^ t) t := by
  have : 0 < degreePower := by decide
  induction t, ht using Nat.le_induction with
  | base => simpa only [pow_one, Nat.cast_one] using subround P Δ hΔ
  | succ t _ ih =>
    obtain ⟨K, p⟩ := ih
    obtain ⟨K', q⟩ := subround P (Δ ^ (degreePower ^ t)) (hΔ.trans (Nat.le_self_pow (by positivity) _))
    refine ⟨fee K (P.ratio ^ t) t * K', fun L _ _ => ?_⟩
    have h := (p L).comp (q L)
    rw [← pow_mul Δ (degreePower ^ t) degreePower, ← pow_succ degreePower, ← pow_succ P.b, ← pow_succ' P.ratio] at h
    refine h.relax le_rfl le_rfl ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (mul_le_of_le_one_left (Nat.cast_nonneg _) P.ratio_bounds.2.le) _

end Reduction

/-- Core width is halved up to the frozen charge and slack. The overheads
are uniform across field extensions and depend only on the incoming
core degree and the ground field. -/
theorem beat (tag : Radix.WideTag F ∨ ¬Tagged.Hard F) (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ (b n e K : ℕ) (C : ℝ), 0 < n ∧ 0 < e ∧
      ∀ (L : Type) [Field L] [Algebra F L], Reduction L Δ 3 b n e K (1 / 2) C := by
  obtain ⟨P⟩ := gadget_exists F
  obtain ⟨t, y, w, R, c, ht, hw, hc, hsize, en, hdecay⟩ :=
    choose_rotor tag Δ degreePower P.ratio 250 P.ratio_bounds.1 P.ratio_bounds.2 (by norm_num)
  obtain ⟨K, p⟩ := Reduction.subrounds P Δ hΔ t ht
  have : 0 < degreePower := by decide
  let D := Δ ^ (degreePower ^ t)
  have hd : 3 ≤ D := hΔ.trans (Nat.le_self_pow (by positivity) _)
  have enough : 4 * coreBins D ≤ 2 ^ y := by
    simpa only [coreBins, mul_assoc] using en D le_rfl
  have hR : (Fintype.card R.E : ℝ) ≤ c * (2 ^ y : ℕ) * w := by
    push_cast
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsize
  obtain ⟨K', q⟩ := Reduction.reset R (by positivity) hw hd enough c (by linarith) hR
  have bound : 2 * resetWidth c w ≤ 250 * (1 + c + Nat.clog 2 w) := by
    unfold resetWidth
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 w)]
  have decrease := (mul_le_mul_of_nonneg_right bound (pow_nonneg P.ratio_bounds.1 t)).trans hdecay
  exact ⟨_, _, _, _, _, by positivity, by positivity,
    fun L _ _ => ((p L).comp (q L)).relax le_rfl decrease le_rfl⟩

/-- Repeat a fixed beat while keeping both rates and the subdivision explicit. -/
theorem Reduction.iterate {Δ b n e K : ℕ} {C : ℝ} (p : Reduction F Δ 3 b n e K (1 / 2) C)
    (hΔ : 3 ≤ Δ) (he : 0 < e) (t : ℕ) (ht : 0 < t) :
    Reduction F Δ 3 (b ^ t) (n * t) (e ^ t) ((fee K (1 / 2) C) ^ t) ((1 / 2) ^ t) (2 * C) := by
  let H := Reduction.fee K (1 / 2) C
  have w : Reduction F Δ Δ b n e K (1 / 2) C := by
    refine ⟨p.unit, p.overhead, fun D hd => hd.trans (Nat.le_self_pow he.ne' D),
      p.factor, p.loss, ?_⟩
    intro T _ x y L h u G z r a D M B σ hz hu hub hd hb hs ha hr hsl hbud
    exact (p.run G z r a D M B σ hz hu hub hd hb hs ha hr hsl hbud).mono le_rfl
      (fun q hq => ⟨hq.1, hq.2.1.mono hΔ le_rfl le_rfl, hq.2.2⟩)
  have hk : K ≤ H := by unfold H Reduction.fee; omega
  have hit (t : ℕ) (ht : 0 < t) :
      Reduction F Δ 3 (b ^ t) (n * t) (e ^ t) (H ^ t) ((1 / 2) ^ t) (2 * C * (1 - (1 / 2) ^ t)) := by
    induction t, ht using Nat.le_induction with
    | base =>
      simp only [Nat.succ_eq_add_one, Nat.zero_add, pow_one, mul_one, show 2 * C * (1 - (1 / 2)) = C by ring]
      exact p.relax hk le_rfl le_rfl
    | succ t _ ih =>
      have h := w.comp ih
      rw [show Reduction.fee K (1 / 2) C = H from rfl,
        ← pow_succ' b, ← pow_succ' e, ← pow_succ' H, ← pow_succ (1 / 2 : ℝ),
        show n + n * t = n * (t + 1) by ring,
        show (1 / 2 : ℝ) ^ t * C + 2 * C * (1 - (1 / 2) ^ t) = 2 * C * (1 - (1 / 2) ^ (t + 1)) by rw [pow_succ]; ring] at h
      exact h
  refine (hit t ht).relax le_rfl le_rfl ?_
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) p.loss)
    (sub_le_self _ (by positivity))

/-- Iterate with a bounded additive loss and only exponential growth
of the subdivision, load and full-degree exponent. -/
theorem beats (tag : Radix.WideTag F ∨ ¬Tagged.Hard F) (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ (b n e H : ℕ) (C : ℝ), 0 < n ∧ 0 < e ∧ ∀ t : ℕ, 0 < t →
      ∀ (L : Type) [Field L] [Algebra F L], Reduction L Δ 3 (b ^ t) (n * t) (e ^ t) (H ^ t) ((1 / 2) ^ t) C := by
  obtain ⟨b, n, e, K, C, hn, he, step⟩ := beat tag Δ hΔ
  let H := Reduction.fee K (1 / 2) C
  refine ⟨b, n, e, H, 2 * C, hn, he, ?_⟩
  intro t ht L₀ _ _
  exact (step L₀).iterate hΔ he t ht

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Packing.Budget -/
/-! # Matching whole items in a linear stream of bins -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

variable {A I D : Type} (item : A → I) (bin : A → Option D)

/-- Keep exactly those items that fit entirely in a single bin. -/
def plan (i : A) : Option D :=
  if ∀ j, item j = item i → bin j = bin i then bin i else none

/-- Charge a split item to a bin whose run ends inside it. Two distinct
items cannot be charged to the same bin. -/
theorem straddles [Fintype A] [LinearOrder A] [DecidableEq I] [DecidableEq D]
    (hitem : ∀ i j k, i ≤ j → j ≤ k → item i = item k → item j = item i)
    (hbin : ∀ i j k, i ≤ j → j ≤ k → bin i = bin k → (bin i).isSome → bin j = bin i)
    (hprefix : ∀ i j, i ≤ j → item i = item j → (bin j).isSome → (bin i).isSome)
    (b : ℕ) (bound : ∀ t, (univ.filter fun i => item i = t).card ≤ b) :
    (univ.filter fun i => (bin i).isSome).card ≤
      (univ.filter fun i => (plan item bin i).isSome).card +
        b * ((univ.filter fun i => (bin i).isSome).image bin).card := by
  let eligible := univ.filter fun i => (bin i).isSome
  let matched := univ.filter fun i => (plan item bin i).isSome
  let bad := eligible \ matched
  have witness (i : A) : ∃ l r : A, i ∈ bad →
      l ≤ r ∧ item l = item i ∧ item r = item i ∧ (bin l).isSome ∧ bin r ≠ bin l := by
    by_cases hi : i ∈ bad
    · have ha := (mem_filter.mp (mem_sdiff.mp hi).1).2
      have hn : ¬ ∀ j, item j = item i → bin j = bin i := by
        intro h
        apply (mem_sdiff.mp hi).2
        exact mem_filter.mpr ⟨mem_univ _, by simpa only [plan, if_pos h] using ha⟩
      push Not at hn
      obtain ⟨j, hj, hne⟩ := hn
      rcases le_total i j with h | h
      · exact ⟨i, j, fun _ => ⟨h, rfl, hj, ha, hne⟩⟩
      · exact ⟨j, i, fun _ => ⟨h, hj, rfl, hprefix j i h hj ha, hne.symm⟩⟩
    · exact ⟨i, i, fun h => (hi h).elim⟩
  choose l r hr using witness
  have same (i j : A) (hi : i ∈ bad) (hj : j ∈ bad)
      (he : bin (l i) = bin (l j)) (hle : l i ≤ l j) : item i = item j := by
    obtain ⟨hil, hli, hri, hs, hne⟩ := hr i hi
    rcases le_total (l j) (r i) with h | h
    · have := hitem _ _ _ hle h (hli.trans hri.symm)
      exact hli.symm.trans (this.symm.trans (hr j hj).2.1)
    · exact (hne (hbin _ _ _ hil h he hs)).elim
  have maps : Set.MapsTo (fun i => bin (l i)) bad (eligible.image bin) := by
    intro i hi
    exact mem_image.mpr ⟨l i, mem_filter.mpr ⟨mem_univ _, (hr i hi).2.2.2.1⟩, rfl⟩
  have hb : bad.card ≤ b * (eligible.image bin).card := by
    rw [card_eq_sum_card_fiberwise maps]
    calc
      _ ≤ ∑ _d ∈ eligible.image bin, b := by
        apply sum_le_sum
        intro d _
        by_cases hd : (bad.filter fun i => bin (l i) = d).Nonempty
        · obtain ⟨j, hj⟩ := hd
          obtain ⟨hj, ej⟩ := mem_filter.mp hj
          refine le_trans (card_le_card ?_) (bound (item j))
          intro i hi
          obtain ⟨hi, ei⟩ := mem_filter.mp hi
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases le_total (l i) (l j) with h | h
          · exact same i j hi hj (ei.trans ej.symm) h
          · exact (same j i hj hi (ej.trans ei.symm) h).symm
        · simp only [not_nonempty_iff_eq_empty.mp hd, card_empty, Nat.zero_le]
      _ = _ := by simp [Nat.mul_comm]
  have h := card_sdiff_add_card_inter eligible matched
  have h' := card_le_card (inter_subset_right : eligible ∩ matched ⊆ matched)
  change eligible.card ≤ matched.card + b * (eligible.image bin).card
  unfold bad at hb
  omega

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Computing base depths from mean loads

Each neighbor update loses at least one level of influence. After
`b - a` updates the depths are stable. They are bounded pointwise by
every feasible choice, so the existing geometric count also applies.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

def requested (a : ℕ) (x : ℝ) := max a (Nat.clog 2 ⌈x⌉₊)

theorem requested_le (a k : ℕ) (x : ℝ) : requested a x ≤ k ↔ a ≤ k ∧ x ≤ (2 : ℝ) ^ k := by
  rw [requested, max_le_iff, Nat.clog_le_iff_le_pow (by decide), Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat]

variable {V : Type} (E : V → Finset V) (d : V → V → ℕ) (r : V → ℕ)

def iterateDepth : ℕ → V → ℕ
  | 0 => r
  | t + 1 => fun v => max (r v) ((E v).sup fun w => iterateDepth t w - 8 * d v w)

theorem depth_ge (t : ℕ) (v : V) : r v ≤ iterateDepth E d r t v := by
  cases t
  · exact le_rfl
  · exact le_max_left _ _

theorem depth_bounded (c : V → ℕ) (hc : ∀ v, r v ≤ c v)
    (h : ∀ v w, w ∈ E v → c w ≤ c v + 8 * d v w) (t : ℕ) (v : V) :
    iterateDepth E d r t v ≤ c v := by
  induction t generalizing v with
  | zero => exact hc v
  | succ t ih =>
    refine max_le (hc v) (Finset.sup_le fun w hw => ?_)
    exact Nat.sub_le_iff_le_add.mpr ((ih w).trans (h v w hw))

private theorem influence (b : ℕ) (hd : ∀ v w, w ∈ E v → 0 < d v w)
    (hr : ∀ v, r v ≤ b) (t : ℕ) (v : V) :
    iterateDepth E d r (t + 1) v ≤ max (iterateDepth E d r t v) (b - (t + 1)) := by
  induction t generalizing v with
  | zero =>
    refine max_le (le_max_left _ _) (Finset.sup_le fun w hw => le_max_of_le_right ?_)
    have h := hd _ _ hw
    have := hr w
    change r w - 8 * d v w ≤ _
    omega
  | succ t ih =>
    refine max_le ((depth_ge E d r _ v).trans (le_max_left _ _)) (Finset.sup_le fun w hw => ?_)
    have ha : iterateDepth E d r t w - 8 * d v w ≤ iterateDepth E d r (t + 1) v :=
      (le_sup (f := fun w => iterateDepth E d r t w - 8 * d v w) hw).trans (le_max_right _ _)
    have hm := ih w
    have hx := hd _ _ hw
    change iterateDepth E d r (t + 1) w - 8 * d v w ≤ _
    omega

theorem depth_drop (a b : ℕ) (hd : ∀ v w, w ∈ E v → 0 < d v w)
    (hr : ∀ v, a ≤ r v ∧ r v ≤ b) (v w : V) (hw : w ∈ E v) :
    iterateDepth E d r (b - a) w ≤ iterateDepth E d r (b - a) v + 8 * d v w := by
  have hi := influence E d r b hd (fun v => (hr v).2) (b - a) v
  have hl := (hr v).1.trans (depth_ge E d r (b - a) v)
  have hs : iterateDepth E d r (b - a) w - 8 * d v w ≤ iterateDepth E d r (b - a + 1) v :=
    (le_sup (f := fun w => iterateDepth E d r (b - a) w - 8 * d v w) hw).trans (le_max_right _ _)
  omega

def baseDepths (a b : ℕ) (l : V → ℝ) := iterateDepth E d (requested a ∘ l) (b - a)

theorem baseDepths_spec [Fintype V]
    (budget : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0) ≤ 1 / 2)
    (a b : ℕ) (hab : a ≤ b) (l : V → ℝ) (hl : ∀ v, 0 ≤ l v ∧ l v ≤ (2 : ℝ) ^ b) :
    let base := baseDepths E d a b l
    (∀ v, a ≤ base v ∧ base v ≤ b ∧ l v ≤ (2 : ℝ) ^ (base v)) ∧
    (∀ v u, u ∈ E v → base u ≤ base v + 8 * d v u) ∧
    (∑ v, (2 : ℝ) ^ (base v)) ≤ 2 * Fintype.card V * (2 : ℝ) ^ a + 4 * (∑ v, l v) := by
  intro base
  have hd v u (hu : u ∈ E v) : 0 < d v u := by
    let cost v := if u ∈ E v then 1 / (2 : ℝ) ^ (d v u) else 0
    have ht : cost v ≤ 1 / 2 := (single_le_sum (fun x _ => show 0 ≤ cost x by unfold cost; positivity)
      (mem_univ v)).trans (budget u)
    by_contra! bad
    norm_num [cost, hu, show d v u = 0 by omega] at ht
  obtain ⟨c, hc, he, hs⟩ := choose_bases E d budget a b hab l hl
  have demand v : requested a (l v) ≤ c v := (requested_le _ _ _).mpr ⟨(hc v).1, (hc v).2.2⟩
  have bound v : base v ≤ c v := depth_bounded E d _ c demand he _ _
  refine ⟨fun v => ?_, depth_drop E d _ a b hd (fun v => ⟨le_max_left _ _, (demand v).trans (hc v).2.1⟩),
    (sum_le_sum (fun v _ => pow_le_pow_right₀ (by norm_num) (bound v))).trans hs⟩
  have hx := (requested_le a (base v) (l v)).mp (depth_ge E d (requested a ∘ l) (b - a) v)
  exact ⟨hx.1, (bound v).trans (hc v).2.1, hx.2⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Reserving a separate budget for intermediate wire incidence histories -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset

variable {F T : Type} {x y : Wire} {h u : ℕ} {L : Fringe x y T}

def reserve (G : HostNet F L h u) (cap discount : ℕ) :
    HostNet F { L with cap, discount } h u :=
  { G with past := G.past }

theorem past_le_mass (G : HostNet F L h u) (p : G.V × Cell h) : G.past p ≤ G.mass :=
  Finset.single_le_sum (f := G.past) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)

theorem unpaid (G : HostNet F L h u) (hc : L.cap = 0) (p : G.V × Cell h) :
    G.rate * (G.past p : ℝ) = 0 := by
  by_cases h : G.mass ≤ L.cap
  · have hp := (G.past_le_mass p).trans h
    rw [show G.past p = 0 by omega, Nat.cast_zero, mul_zero]
  · rw [rate, if_neg h, zero_mul]

variable [Fintype T] (G : HostNet F L h u) {B : ℝ} {Δ D : ℕ}

theorem Bounded.start_budget (hG : G.Bounded Δ D B) (hg : G.mass = 0) (n r : ℕ) :
    (G.reserve n r).Bounded Δ D B := by
  refine ⟨hG.1, hG.2.1, fun v i => ?_⟩
  change G.V at v
  have hp : G.past (v, i) = 0 := Nat.eq_zero_of_le_zero ((G.past_le_mass _).trans_eq hg)
  have hb := hG.2.2 v i
  simp only [load, reserve, hp, Nat.cast_zero, mul_zero] at hb ⊢
  exact hb

theorem Bounded.drop_budget (hG : G.Bounded Δ D B) (r : ℕ) :
    (G.reserve 0 r).Bounded Δ D B := by
  refine ⟨hG.1, hG.2.1, fun v i => ?_⟩
  rw [load, unpaid _ rfl, add_zero]
  exact (le_add_of_nonneg_right (mul_nonneg G.rate_nonneg (Nat.cast_nonneg _))).trans (hG.2.2 v i)

theorem Bounded.past (hG : G.Bounded Δ D B) (hg : G.mass ≤ L.cap) (p : G.V × Cell h) :
    (G.past p : ℝ) ≤ B * 2 ^ L.discount := by
  apply (div_le_iff₀ (by positivity)).mp
  have h := hG.2.2 p.1 p.2
  rw [load, rate, if_pos hg, one_div_mul_eq_div] at h
  exact (le_add_of_nonneg_left
    (add_nonneg (by positivity) (mul_nonneg L.pos.le (push_nonneg _ _ L.nonneg _)))).trans h

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

/-!
# The actual local tables inserted by a matched subround

Only the basic six-site packet is chosen by existence. Its copies
are evaluated on their own selector and bit slices. Unmatched bits
are transported by equality constraints.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Grouping
open Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z)

theorem expansion_pair (i : g.Choice m P) (e : m.items) (j : Fin 6) (x y : G.E → Bool)
    (u : g.Supply m P i × Fin z → Bool) :
    (g.expansion m P s hz).entry i (.inl ⟨e, j⟩) x y u =
      (P.packet z hz).rule.entry (i e) j
        (fun p => x (s.bits.symm (m.pairEdge (e, p.1), p.2)))
        (fun p => y (s.bits.symm (m.pairEdge (e, p.1), p.2)))
        (fun p => u (.inl ⟨e, p.1, (finProdFinEquiv.symm p.2).1⟩,
          (finProdFinEquiv.symm p.2).2)) := rfl

theorem expansion_single (i : g.Choice m P) (v : V × Cell h) (x y : G.E → Bool)
    (u : g.Supply m P i × Fin z → Bool) :
    (g.expansion m P s hz).entry i (.inr v) x y u =
      Spectral.Packet.checkAt F (fun p : m.unpaired × Fin (P.b * z) => (src p.1, ix p.1)) v
        (fun p => x (s.bits.symm (p.1, p.2)))
        (fun p => u (.inr (p.1, (finProdFinEquiv.symm p.2).1), (finProdFinEquiv.symm p.2).2)) *
      Spectral.Packet.checkAt F (fun p : m.unpaired × Fin (P.b * z) => (dst p.1, ix p.1)) v
        (fun p => y (s.bits.symm (p.1, p.2)))
        (fun p => u (.inr (p.1, (finProdFinEquiv.symm p.2).1), (finProdFinEquiv.symm p.2).2)) := rfl

end OAI.LinearAlgebra.MatrixExponent.Packing.Grouping
end


