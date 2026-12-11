-- Prove2me | Definitions.hex_ea.hex_04.Def_SQChunk041
-- name    : SQChunk041
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:46:13.725947+00:00
-- url     : https://prove2.me/theorems/ea04311c-3c31-5fea-8361-d7d0951dc936
-- title:
--   SquareExp chunk 041
-- statement:
--   SquareExp chunk 041, the next block in the tensor-spectrum multiplicative theory, following the established staged handoff under handoffs/squareexp. Formalization note: staged handoff, sandbox lake build OK wall 30.2s; the chunk imports its declared predecessors incl. Def_SQChunk040 (L8).
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/squareexp/chunk_41.lean (gate run124).

import Definitions.hex_ec.hex_b3.Def_SQChunk001
import Definitions.hex_62.hex_98.Def_SQChunk002
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Definitions.hex_c7.hex_c8.Def_SQChunk013
import Definitions.hex_da.hex_47.Def_SQChunk014
import Definitions.hex_58.hex_bb.Def_SQChunk018
import Definitions.hex_42.hex_73.Def_SQChunk035
import Definitions.hex_cf.hex_6c.Def_SQChunk040
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Sigma.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Diagonal.AlphabetCode -/
section
/-! # Uniformity of the two group names of a packet -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

variable {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z] [DecidableEq Z]

/-- A product parametrization makes the number of points per label exact. -/
private theorem uniform (e : A ≃ Z × B) (z : Z) :
    multiplicity (fun a => (e a).1) z * Fintype.card Z = Fintype.card A := by
  have ht : multiplicity (fun a => (e a).1) z = Fintype.card B := by
    apply Fintype.card_congr
    exact {
      toFun := fun a => (e a.val).2
      invFun := fun b => ⟨e.symm (z, b), congrArg Prod.fst (e.apply_symm_apply (z, b))⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_eq.mpr (Prod.ext a.2.symm rfl))
      right_inv := by intro b; simp }
  rw [ht, Fintype.card_congr e, Fintype.card_prod, mul_comm]

variable {n r d : ℕ}


theorem label_uniform (i : Fin n) (g : Fin r) :
    multiplicity (fun a : Label n r => a i) g * r = r ^ n := by
  have H := uniform (Equiv.funSplitAt i (Fin r)) g
  change multiplicity (fun a : Label n r => a i) g * _ = _ at H
  simpa using H

/-- Each of the two labels has one independently variable symbol per coordinate. -/
abbrev Key (n : ℕ) := Fin n × Bool

def symbols (n r : ℕ) : Template n r ≃ (Key n → Fin r) where
  toFun p i := group p i.1 i.2
  invFun f := (fun i => f (i, false), fun i => f (i, true))
  left_inv _ := rfl
  right_inv _ := by funext ⟨i, b⟩; cases b <;> rfl

theorem group_uniform (i : Fin n) (b : Bool) (g : Fin r) :
    multiplicity (fun p : Packet n r d => group p.1 i b) g * r =
      Fintype.card (Packet n r d) := by
  let e := (symbols n r).trans (Equiv.funSplitAt (i, b) (Fin r))
  let t := (e.prodCongr (Equiv.refl (Fin d))).trans (Equiv.prodAssoc _ _ _)
  have H := uniform t g
  change multiplicity (fun p : Packet n r d => group p.1 i b) g * _ = _ at H
  simpa only [Fintype.card_fin] using H

theorem pair_uniform (i j : Key n) (hne : j ≠ i) (g g' : Fin r) :
    multiplicity (fun p : Packet n r d => (symbols n r p.1 i, symbols n r p.1 j)) (g, g') * r ^ 2 =
      Fintype.card (Packet n r d) := by
  let e := (symbols n r).trans (Equiv.funSplitAt i (Fin r))
  let a := Equiv.funSplitAt (⟨j, hne⟩ : {u : Key n // u ≠ i}) (Fin r)
  let f := (e.trans ((Equiv.refl _).prodCongr a)).trans (Equiv.prodAssoc _ _ _).symm
  let t := (f.prodCongr (Equiv.refl (Fin d))).trans (Equiv.prodAssoc _ _ _)
  have H := uniform t (g, g')
  change multiplicity (fun p : Packet n r d => (symbols n r p.1 i, symbols n r p.1 j))
    (g, g') * _ = _ at H
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using H

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-!
# Two coordinate assignments for overloaded groups

Keep light work at its group. Assign heavy work by a different
coordinate of its label. The bound below applies both to the reassigned
work and to each light group's contacts with heavy groups.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Finset

variable {n r d : ℕ}

/-- The packet touches a heavy group at the cut and a given group
at the worker coordinate. -/
def contact (i j : Fin n) (H : Finset (Fin r)) (g : Fin r) : Finset (Packet n r d) :=
  univ.filter (fun p => (∃ s, group p.1 i s ∈ H) ∧ (∃ s, group p.1 j s = g))

private theorem contact_pair (i j : Fin n) (g e : Fin r) (b c : Bool)
    (hne : i ≠ j ∨ g ≠ e) :
    (univ.filter (fun p : Packet n r d => group p.1 i b = g ∧ group p.1 j c = e)).card * r ^ 2 ≤
      Fintype.card (Packet n r d) := by
  by_cases hpair : (j, c) = (i, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hne' := hne.resolve_left (not_ne_iff.mpr rfl)
    have he (p : Packet n r d) : ¬ (group p.1 j c = g ∧ group p.1 j c = e) :=
      fun h => hne' (h.1.symm.trans h.2)
    simp [he]
  · have he := pair_uniform (d := d) (i, b) (j, c) hpair g e
    change multiplicity (fun p : Packet n r d => (group p.1 i b, group p.1 j c)) (g, e) * r ^ 2 = _ at he
    simpa [multiplicity, Fintype.card_subtype] using he.le

theorem contact_bound (i j : Fin n) (H : Finset (Fin r)) (g : Fin r) (h : i ≠ j ∨ g ∉ H) :
    (contact (d := d) i j H g).card * r ^ 2 ≤ 4 * H.card * Fintype.card (Packet n r d) := by
  let S := H ×ˢ (univ : Finset (Bool × Bool))
  let T (a : Fin r × Bool × Bool) := univ.filter (fun p : Packet n r d =>
    group p.1 i a.2.1 = a.1 ∧ group p.1 j a.2.2 = g)
  have sub : contact (d := d) i j H g ⊆ S.biUnion T := by
    intro p hp
    obtain ⟨_, ⟨b, hb⟩, ⟨c, hc⟩⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨(group p.1 i b, b, c), mem_product.mpr ⟨hb, mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, rfl, hc⟩⟩
  calc
    _ ≤ (∑ i ∈ S, (T i).card) * r ^ 2 :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ i ∈ S, (T i).card * r ^ 2 := sum_mul ..
    _ ≤ ∑ _ ∈ S, Fintype.card (Packet n r d) := sum_le_sum (fun u hu => by
      apply contact_pair
      rcases h with h | h
      · exact .inl h
      · exact .inr (fun he => h (he ▸ (mem_product.mp hu).1)))
    _ = _ := by simp [S, mul_comm]

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-!
# Bounding communication with two fixed pools of workers

A light home can afford the crossing bits of its light pairs. Packets
touching a heavy group are evaluated whole, assigning workers by a
second coordinate. Each such packet costs at most two full blocks of
slots at any one worker.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Finset

variable {n r d : ℕ}

/-- Count both incidences, even if they belong to the same group. -/
def charge (i : Fin n) (q : Packet n r d → ℕ) (g : Fin r) :=
  ∑ p, ((if group p.1 i false = g then q p else 0) + (if group p.1 i true = g then q p else 0))

theorem charge_total (i : Fin n) (q : Packet n r d → ℕ) :
    ∑ g, charge i q g = 2 * ∑ p, q p := by
  unfold charge
  rw [sum_comm]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, two_mul]

def heavy (T N : ℕ) (i : Fin n) (q : Packet n r d → ℕ) :=
  univ.filter (fun g => N < T * charge i q g)

private theorem heavy_bound {C L W T N : ℕ} (hN : 0 < N)
    (hw : Fintype.card (Packet n r d) * W ≤ C * r * N) (i : Fin n) (q : Packet n r d → ℕ)
    (hs : L * ∑ p, q p ≤ 2 * Fintype.card (Packet n r d) * W) :
    (heavy T N i q).card * L ≤ 4 * T * C * r := by
  let H := heavy T N i q
  have hb : H.card * N ≤ T * ∑ g, charge i q g := by
    calc
      _ = ∑ _ ∈ H, N := by simp
      _ ≤ ∑ g ∈ H, T * charge i q g := sum_le_sum (fun g hg => (mem_filter.mp hg).2.le)
      _ ≤ ∑ g, T * charge i q g := sum_le_sum_of_subset (subset_univ _)
      _ = _ := (mul_sum ..).symm
  rw [charge_total] at hb
  apply (Nat.mul_le_mul_right_iff hN).mp
  calc
    _ = (H.card * N) * L := by unfold H; ring
    _ ≤ (T * (2*∑ p, q p)) * L := Nat.mul_le_mul_right _ hb
    _ = (2 * T) * (L * ∑ p, q p) := by ring
    _ ≤ (2 * T) * (2 * Fintype.card (Packet n r d) * W) := Nat.mul_le_mul_left _ hs
    _ = 4 * T * (Fintype.card (Packet n r d) * W) := by ring
    _ ≤ 4 * T * (C * r * N) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

/-- Bound the entire workload of each reassigned worker (`i ≠ j`)
or the work sent to heavy partners by any light home (`g ∉ H`). -/
theorem workload {C L W T N : ℕ} (hN : 0 < N) (hL : 0 < L)
    (hsave : 32 * T ^ 2 * C ^ 2 ≤ L) (hw : Fintype.card (Packet n r d) * W ≤ C * r * N)
    (i j : Fin n) (q : Packet n r d → ℕ) (hs : L * ∑ p, q p ≤ 2 * Fintype.card (Packet n r d) * W)
    (g : Fin r) (hg : i ≠ j ∨ g ∉ heavy T N i q) :
    T * (2 * W * (contact (d := d) i j (heavy T N i q) g).card) ≤ N := by
  let H := heavy T N i q
  let K := (contact (d := d) i j H g).card
  have hH : H.card * L ≤ 4 * T * C * r := heavy_bound hN hw i q hs
  have hK : K * r ^ 2 ≤ 4 * H.card * Fintype.card (Packet n r d) := contact_bound i j H g hg
  have hr : 0 < r := g.isLt |> Nat.zero_lt_of_lt
  apply (Nat.mul_le_mul_right_iff (by positivity : 0 < L * r ^ 2)).mp
  change (T * (2 * W * K)) * (L * r ^ 2) ≤ N * (L * r ^ 2)
  calc
    _ = (2 * T * W * L) * (K * r ^ 2) := by ring
    _ ≤ (2 * T * W * L) * (4 * H.card * Fintype.card (Packet n r d)) := Nat.mul_le_mul_left _ hK
    _ = 8 * T * (H.card * L) * (Fintype.card (Packet n r d) * W) := by ring
    _ ≤ 8 * T * (4 * T * C * r) * (C * r * N) := by gcongr
    _ = 32 * T ^ 2 * C ^ 2 * (N * r ^ 2) := by ring
    _ ≤ L * (N * r ^ 2) := Nat.mul_le_mul_right _ hsave
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-!
# Assigning each virtual bit to two processors

Two pools indexed by the auxiliary coordinate handle the heavy groups.
This makes the locations of the workers independent of the internal
wiring of the batch. Self-links may remain private.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Spectral
variable {n r d h : ℕ}

inductive Worker (r : ℕ) where
  | home (g : Fin r)
  | station (g : Fin r)
  | packet (g : Fin r)
  deriving DecidableEq, Fintype

structure Plan (n r d : ℕ) where
  cut : Fin n
  aux : Fin n
  groups : Finset (Fin r)
  q : Packet n r d → ℕ

namespace Plan
variable (π : Plan n r d)

def base (x : Label n r) : Worker r :=
  if x π.cut ∈ π.groups then .station (x π.aux) else .home (x π.cut)

def marked (p : Packet n r d) : Prop := ∃ s, group p.1 π.cut s ∈ π.groups
  deriving Decidable

/-- Heavy packets share both blocks of slots. Light packets share
the selector and the wire bits at the chosen cut. -/
abbrev Message (h : ℕ) (p : Packet n r d) :=
  { _m : Bool × Cube n × Fin h // π.marked p } ⊕ { _m : Fin (π.q p) // ¬π.marked p }

def sender (p : Packet n r d) : π.Message h p → Worker r
  | .inl m => π.base (corner p.1 (if m.1.1 then Cube.flip Finset.univ m.1.2.1 else m.1.2.1))
  | .inr _ => .home (group p.1 π.cut false)

def receiver (p : Packet n r d) : π.Message h p → Worker r
  | .inl _ => .packet (group p.1 π.aux false)
  | .inr _ => .home (group p.1 π.cut true)

def slotsAt (h : ℕ) (u : Worker r) (p : Packet n r d) :=
  Fintype.card {m : π.Message h p // π.sender p m = u ∨ π.receiver p m = u}

def eligible (u : Worker r) : Finset (Packet n r d) :=
  match u with
  | .home g => if g ∈ π.groups then ∅ else contact π.cut π.cut π.groups g
  | .station g | .packet g => contact π.cut π.aux π.groups g

private theorem base_mem (p : Packet n r d) (hm : π.marked p) (x : Cube n) :
    p ∈ π.eligible (π.base (corner p.1 x)) := by
  unfold base
  split_ifs with h
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ⟨x π.aux, rfl⟩⟩
  · simp only [eligible, h, ite_false]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ⟨x π.cut, rfl⟩⟩

private theorem receiver_mem (p : Packet n r d) (hm : π.marked p) :
    p ∈ π.eligible (.packet (group p.1 π.aux false)) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ⟨false, rfl⟩⟩

private def light (p : Packet n r d) : Worker r → ℕ
  | .home g => if g ∈ π.groups then 0 else
      (if group p.1 π.cut false = g then π.q p else 0) +
      (if group p.1 π.cut true = g then π.q p else 0)
  | _ => 0

private theorem light_le (p : Packet n r d) (hm : ¬π.marked p) (b : Bool) :
    π.q p ≤ π.light p (.home (group p.1 π.cut b)) := by
  have he : group p.1 π.cut b ∉ π.groups := fun h => hm ⟨b, h⟩
  simp only [light, he, ite_false]
  cases b <;> simp

private theorem slotsAt_le (u : Worker r) (p : Packet n r d) :
    π.slotsAt h u p ≤ π.light p u +
      if p ∈ π.eligible u then 2 * (Fintype.card (Cube n) * h) else 0 := by
  classical
  by_cases hz : π.slotsAt h u p = 0
  · rw [hz]; exact Nat.zero_le _
  have hc : π.slotsAt h u p ≤ Fintype.card (π.Message h p) := Fintype.card_subtype_le _
  obtain ⟨⟨m, hs⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hz)
  rcases m with m|m
  · have he : p ∈ π.eligible u := by
      rcases hs with rfl | rfl
      · exact π.base_mem p m.2 _
      · exact π.receiver_mem p m.2
    rw [if_pos he]
    refine hc.trans (le_trans ?_ (Nat.le_add_left _ _))
    simp [Message, m.2]
  · have he : π.q p ≤ π.light p u := by
      rcases hs with rfl | rfl
      · exact π.light_le p m.2 false
      · exact π.light_le p m.2 true
    refine hc.trans (le_trans ?_ (he.trans (Nat.le_add_right _ _)))
    simp [Message, m.2]

/-- The endpoint budget for all packets, including every padded position. -/
theorem capacity {C L T N : ℕ} (hN : 0 < N) (hL : 0 < L) (hsave : 32 * T ^ 2 * C ^ 2 ≤ L)
    (hw : Fintype.card (Position n r d h) ≤ C * r * N) (hne : π.cut ≠ π.aux)
    (hH : π.groups = heavy T N π.cut π.q)
    (hs : L * ∑ p, π.q p ≤ 2 * Fintype.card (Position n r d h)) (u : Worker r) :
    T * ∑ p, π.slotsAt h u p ≤ 2 * N := by
  let W := Fintype.card (Cube n) * h
  have size : Fintype.card (Position n r d h) = Fintype.card (Packet n r d) * W := by
    simp only [Position, Fintype.card_prod, Fintype.card_fin, W]
  rw [size] at hw
  rw [size, ← mul_assoc] at hs
  have hl : T * ∑ p, π.light p u ≤ N := by
    cases u with
    | station g | packet g => simp [light]
    | home g =>
      by_cases hg : g ∈ π.groups
      · simp [light, hg]
      · simp only [light, hg, ite_false]
        change T * charge π.cut π.q g ≤ N
        simpa only [hH, heavy, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hg
  have he : T * (2 * W * (π.eligible u).card) ≤ N := by
    cases u with
    | station g | packet g =>
      simp only [eligible, hH]
      exact workload hN hL hsave hw _ _ _ hs _ (.inl hne)
    | home g =>
      simp only [eligible, hH]
      split_ifs with hg
      · simp
      · exact workload hN hL hsave hw _ _ _ hs _ (.inr hg)
  calc
    _ ≤ T * ∑ p, (π.light p u + if p ∈ π.eligible u then 2 * W else 0) :=
      Nat.mul_le_mul_left T (Finset.sum_le_sum (fun p _ => π.slotsAt_le u p))
    _ = T * (∑ p, π.light p u) + T * (2 * W * (π.eligible u).card) := by
      simp [Finset.sum_add_distrib, mul_add, mul_comm]
    _ ≤ _ := by omega

end Plan
end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-! # Adaptive packet expansion for independent copies of a diagram -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical

variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b} {n r h B : ℕ}
variable (L : Layout G n r h)

/-- Keep the cube template and combine the batch and repetition indices. -/
def batchLoad (x : Fin B → G.End → Bool) (p : Packet n r (B * L.d)) : Block n h :=
  L.load (x (finProdFinEquiv.symm p.2).1) (p.1, (finProdFinEquiv.symm p.2).2)

theorem batchLoad_injective : Function.Injective (L.batchLoad (B := B)) := by
  intro x y he
  funext j
  apply L.load_injective
  funext p
  simpa only [batchLoad, Equiv.symm_apply_apply] using
    congrFun he (p.1, finProdFinEquiv (j, p.2))

/-- All copies may share a single coordinate choice based on all selectors.
Station and junction bits remain separate until the packet sum restores their
equality. -/
theorem eval_batch (A : Expansion F n h) (x : Fin B → Val a) (y : Fin B → Val b)
    (cut : (Packet n r (B * L.d) → A.I) → Fin n)
    (split : (Packet n r (B * L.d) → A.I) → Packet n r (B * L.d) → Bool) :
    ∏ j, G.eval (x j) (y j) =
      ∑ u : Fin B → G.End → Bool, ∑ v : Fin B → G.End → Bool,
        (∏ j, ∏ i : G.V, G.normalized.vertex (x j) (y j) (u j) (.inl i)) *
        (∏ j, ∏ i : G.Joint, G.normalized.vertex (x j) (y j) (v j) (.inr i)) *
        ∑ s, ∑ z : A.Wires s (cut s) (split s), ∏ p,
          A.value (s p) (cut s) (L.batchLoad u p) (L.batchLoad v p) (split s p) (z p) := by
  simp only [A.adaptive, L.batchLoad_injective.eq_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.prod_mul_distrib]
  simp_rw [L.eval A, A.full_product, L.load_injective.eq_iff, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Fintype.prod_sum _

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

/-!
# Cutting a packet across one cube coordinate

Partition the supply edges into crossing edges and two sets of internal
edges. Fixing the crossing bits leaves independent contractions on the
two sides. Each supply edge is charged at exactly one coordinate.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Classical Spectral
variable {F J : Type} [Field F] [Fintype J]

namespace Cut

private abbrev Shared (κ : J → Option Bool) := {e // κ e = none}
private abbrev Own (κ : J → Option Bool) (b : Bool) := {e // κ e = some b}

private def combine (κ : J → Option Bool) :
    (Shared κ → Bool) × (Own κ false → Bool) × (Own κ true → Bool) ≃ (J → Bool) where
  toFun u e := if h : κ e = none then u.1 ⟨e, h⟩ else
    if g : κ e = some false then u.2.1 ⟨e, g⟩ else u.2.2 ⟨e, by
      cases he : κ e with
      | none => contradiction
      | some b => cases b <;> simp_all⟩
  invFun p := (fun e => p e, fun e => p e, fun e => p e)
  left_inv u := by
    ext ⟨e, he⟩ <;> simp [he]
  right_inv p := by funext e; simp

private def patch (κ : J → Option Bool) (b : Bool) (u : Shared κ → Bool)
    (v : Own κ b → Bool) (e : J) : Bool :=
  if h : κ e = none then u ⟨e, h⟩ else if h : κ e = some b then v ⟨e, h⟩ else false

def part (κ : J → Option Bool) (φ : Bool → (J → Bool) → F) (b : Bool)
    (u : Fin (Fintype.card (Shared κ)) → Bool) : F :=
  ∑ v, φ b (patch κ b (u ∘ Fintype.equivFin (Shared κ)) v)

theorem split (κ : J → Option Bool) (φ : Bool → (J → Bool) → F)
    (h : ∀ b u v, (∀ e, κ e = none ∨ κ e = some b → u e = v e) → φ b u = φ b v) :
    (∑ u, φ false u * φ true u) = ∑ z, part κ φ false z * part κ φ true z := by
  have hf (u v w) : φ false (combine κ (u, v, w)) = φ false (patch κ false u v) :=
    h _ _ _ (fun e he => by rcases he with he | he <;> simp [combine, patch, he])
  have ht (u v w) : φ true (combine κ (u, v, w)) = φ true (patch κ true u w) :=
    h _ _ _ (fun e he => by rcases he with he | he <;> simp [combine, patch, he])
  rw [← (combine κ).sum_comp, Fintype.sum_prod_type]
  let E := Equiv.arrowCongr (Fintype.equivFin (Shared κ)).symm (Equiv.refl Bool)
  rw [← E.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  simp only [hf, ht, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

end Cut

variable {n h : ℕ}

/-- Charge each supply bit to the unique coordinate changed by its edge. -/
private def region (p : Cube n × Fin n) (i : Fin n) : Option Bool :=
  if p.2 = i then none else some (p.1 i)

private theorem region_card (t : J → Cube n × Fin n) :
    ∑ i, Fintype.card {e // region (t e) i = none} = Fintype.card J := by
  simp [region, Fintype.card_subtype, Finset.sum_card_fiberwise_eq_card_filter]

private def half (i : Fin n) (g : Cube n → F) (b : Bool) : F :=
  ∏ v, if v i = b then g v else 1

private theorem prod_half (i : Fin n) (g : Cube n → F) :
    (∏ v, g v) = half i g false * half i g true := by
  rw [half, half, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  cases v i <;> simp

private theorem half_congr {i : Fin n} {g g' : Cube n → F} {b : Bool}
    (he : ∀ v, v i = b → g v = g' v) : half i g b = half i g' b := by
  apply Finset.prod_congr rfl
  intro v _
  split
  · apply he; assumption
  · rfl

theorem expand_packet {I : Type} {A : I → Type} [Fintype I] [∀ s, Fintype (A s)]
    (edges : (s : I) → A s → Cube n × Fin n)
    (packet : Spectral.Packet F (fun p : Cube n × Fin h => (p.1, Cube.flip Finset.univ p.1))
      (fun s e => ((edges s e).1, Cube.flip {(edges s e).2} (edges s e).1))) :
    ∃ E : Expansion F n h, Fintype.card E.I = Fintype.card I ∧
      ∀ s, ∃ t : I, ∑ i, E.cross s i = Fintype.card (A t) := by
  obtain ⟨f, hf, full⟩ := packet
  let κ (s : I) (i : Fin n) (e : A s) := region (edges s e) i
  let φ (s : I) (i : Fin n) (x y : Block n h) (b : Bool) (u : A s → Bool) :=
    half i (fun v => f s v x y u) b
  let E : Expansion F n h := {
    I := I
    weight := fun s x y => ∑ u, ∏ v, f s v x y u
    cross := fun s i => Fintype.card {e // κ s i e = none}
    side := fun s i b x y z => Cut.part (κ s i) (φ s i x y) b z
    full := fun x y => (full x y).symm
    split := by
      intro s i x y
      simp_rw [prod_half i]
      apply Cut.split (κ s i) (φ s i x y)
      intro b u u' he
      apply half_congr
      intro v hv
      refine hf _ _ _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun e hh => he e ?_)
      by_cases hc : (edges s e).2 = i
      · exact .inl (by simp [κ, region, hc])
      · right
        rcases hh with h₁ | h₂
        · change (edges s e).1 = v at h₁
          simp [κ, region, hc, h₁, hv]
        · have h₃ := (congrFun h₂ i).trans hv
          simpa [κ, region, Cube.flip, hc, Ne.symm hc] using h₃
    depends := by
      intro s i b x x' y y' z hx hy
      apply Finset.sum_congr rfl
      intro u _
      apply half_congr
      intro v hv
      apply hf
      · intro e he
        exact hx e ((congrFun he i).trans hv)
      · intro e he
        apply hy
        have h₁ := (congrFun he i).trans hv
        simp [Cube.flip] at h₁
        grind
      · intro e _; rfl
  }
  exact ⟨E, rfl, fun s => ⟨s, region_card (edges s)⟩⟩

/-- A cube of arbitrarily large dimension with a packet expansion.
The average crossing cost and the selector length can both be made
arbitrarily small compared with the number of demanded bits. -/
theorem expansion (F : Type) [Field F] (L n₀ : ℕ) (hL : 0 < L) :
    ∃ n ≥ n₀, ∃ h : ℕ, ∃ E : Expansion F n h, 0 < h ∧
      L * Nat.clog 2 (Fintype.card E.I) ≤ h ∧
      ∀ s, L * ∑ i, E.cross s i < n * Fintype.card (Cube n) * h := by
  obtain ⟨n, hn, b, C, H, hb, hc, hp⟩ := Spectral.Tensor.cube_packets F L n₀ hL
  let z := L * Nat.clog 2 (Fintype.card (Fin C × ↥H)) + 1
  have hz : 0 < z := Nat.zero_lt_succ _
  let edges (s : Fin C × ↥H) (e : Σ j : Cube n × Fin n, Fin (s.2.val j * z)) := e.1
  obtain ⟨E, he, hcost⟩ := expand_packet edges (hp z hz)
  refine ⟨n, hn, b * z, E, Nat.mul_pos hb hz, ?_, ?_⟩
  · rw [he]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left z hb)
  · intro s
    obtain ⟨t, ht⟩ := hcost s
    rw [ht, Fintype.card_sigma]
    simp only [Fintype.card_fin, ← Finset.sum_mul, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (hc t.2.val t.2.property) hz

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-! # Uniform communication plans for exact packet expansions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Spectral
variable {F : Type} [Field F] {n h d r : ℕ}

private theorem exists_first (hn : 2 ≤ n) (c : Fin n → ℕ) :
    ∃ i, ∀ j, c i < c j ∨ c i = c j ∧ i ≤ j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun j => toLex (c j, j))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact ⟨i, fun j => Prod.Lex.toLex_le_toLex.mp (hi j (Finset.mem_univ _))⟩

def first (hn : 2 ≤ n) (c : Fin n → ℕ) : Fin n := (exists_first hn c).choose

theorem first_spec (hn : 2 ≤ n) (c : Fin n → ℕ) (j : Fin n) :
    c (first hn c) < c j ∨ c (first hn c) = c j ∧ first hn c ≤ j :=
  (exists_first hn c).choose_spec j

def other (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem other_ne (hn : 2 ≤ n) (i : Fin n) : i ≠ other hn i := by
  unfold other
  split_ifs <;> intro h <;> have := congrArg Fin.val h <;> simp_all

namespace Expansion

variable (A : Expansion F n h)

def plan (hn : 2 ≤ n) (N : ℕ) (s : Packet n r d → A.I) : Plan n r d :=
  let i := first hn (fun j => ∑ p, A.cross (s p) j)
  let q := fun p => A.cross (s p) i + Nat.clog 2 (Fintype.card A.I)
  ⟨i, other hn i, heavy 256 N i q, q⟩

def splitPacket (hn : 2 ≤ n) (N : ℕ) (s : Packet n r d → A.I) (p : Packet n r d) : Bool :=
  decide (¬(A.plan hn N s).marked p)

private theorem plan_bound (hn : 2 ≤ n) (N C L : ℕ) (s : Packet n r d → A.I)
    (hN : 0 < N) (hL : 0 < L) (hsave : 32 * 256 ^ 2 * C ^ 2 ≤ L)
    (hw : Fintype.card (Position n r d h) ≤ C * r * N)
    (hc : ∀ s, L * ∑ i, A.cross s i ≤ n * Fintype.card (Cube n) * h)
    (hl : L * Nat.clog 2 (Fintype.card A.I) ≤ h) (u : Worker r) :
    128 * ∑ p, (A.plan hn N s).slotsAt h u p ≤ N := by
  let π := A.plan hn N s
  obtain ⟨i, hi, hm⟩ := A.coordinate (by omega) L hc hl s
  have he : ∑ p, A.cross (s p) π.cut = ∑ p, A.cross (s p) i := by
    refine le_antisymm ?_ (hi _)
    exact (first_spec hn (fun j => ∑ p, A.cross (s p) j) i).elim
      (fun h => h.le) (fun h => h.1.le)
  have hb : L * ∑ p, π.q p ≤ 2 * Fintype.card (Position n r d h) := by
    change L * (∑ p, (A.cross (s p) π.cut + Nat.clog 2 (Fintype.card A.I))) ≤ _
    rw [Finset.sum_add_distrib, he, ← Finset.sum_add_distrib]
    simpa only [Position, Fintype.card_prod, Fintype.card_fin, mul_assoc] using hm
  have := π.capacity hN hL hsave hw (other_ne hn π.cut) rfl hb u
  change 128 * ∑ p, π.slotsAt h u p ≤ N
  omega

end Expansion

/-- One exact cube identity works for every problem size and every tuple
of selectors. The packet links consume at most half of each worker's
virtual bit budget, leaving room for the literal pins. -/
theorem bounded_expansion (F : Type) [Field F] (C : ℕ) :
    ∃ n, ∃ hn : 2 ≤ n, ∃ h, ∃ A : Expansion F n h, 0 < h ∧
      ∀ (r d N : ℕ), 0 < N → Fintype.card (Position n r d h) ≤ C * r * N →
        ∀ (s : Packet n r d → A.I) (u : Worker r),
          128 * ∑ p, (A.plan hn N s).slotsAt h u p ≤ N := by
  let L := 32 * 256 ^ 2 * C ^ 2 + 1
  have hl : 0 < L := Nat.zero_lt_succ _
  obtain ⟨n, hn, h, A, hh, hs, hc⟩ := expansion F L 2 hl
  exact ⟨n, hn, h, A, hh, fun _ _ N hN hw s u =>
    A.plan_bound hn N C L s hN hl (Nat.le_succ _) hw (fun t => (hc t).le) hs u⟩

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-!
# A public report for the adaptive plan

Packets in one class have the same pair of homes and the same packet
worker. Report selector counts by class. A report gives the costs at
all candidate cuts, so one can check the minimizing rule even though
the partition into classes itself depends on the proposed cut.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Finset Classical
variable {F : Type} [Field F] {n h d r : ℕ}

abbrev Class (r : ℕ) := Fin r × Fin r × Fin r

def packetClass (hn : 2 ≤ n) (i : Fin n) (p : Packet n r d) : Class r :=
  (group p.1 i false, group p.1 i true, group p.1 (other hn i) false)

namespace Expansion

variable (A : Expansion F n h) (hn : 2 ≤ n)

/-- A class can report at most the total number of packets. -/
abbrev Report (r d : ℕ) :=
  Fin n × (Class r × A.I → Fin (Fintype.card (Packet n r d) + 1))

def counts (s : Packet n r d → A.I) (i : Fin n)
    (z : Class r × A.I) : Fin (Fintype.card (Packet n r d) + 1) :=
  ⟨multiplicity (fun p => (packetClass hn i p, s p)) z,
    Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩

def total (R : A.Report r d) (f : Class r → A.I → ℕ) :=
  ∑ z, (R.2 z).val * f z.1 z.2

theorem total_counts (s : Packet n r d → A.I) (i : Fin n) (f : Class r → A.I → ℕ) :
    A.total (i, A.counts hn s i) f = ∑ p, f (packetClass hn i p) (s p) := by
  simp only [total, counts, multiplicity, Fintype.card_subtype]
  have he (p : Packet n r d → Prop) [DecidablePred p] : (univ.filter p).card = ∑ i, if p i then 1 else 0 := by
    simp

  simp_rw [he, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]

def report (s : Packet n r d → A.I) : A.Report r d :=
  let i := first hn (fun j => ∑ p, A.cross (s p) j)
  (i, A.counts hn s i)

def checks (R : A.Report r d) (s : Packet n r d → A.I) : Prop :=
  R.1 = first hn (fun j => A.total R (fun _ t => A.cross t j)) ∧
    ∀ c, R.2 c = A.counts hn s R.1 c

/-- Every selector assignment has exactly one valid report. -/
theorem checks_iff (R : A.Report r d) (s : Packet n r d → A.I) :
    A.checks hn R s ↔ R = A.report hn s := by
  constructor
  · rcases R with ⟨i, N⟩
    rintro ⟨hi, hs⟩
    have he : N = A.counts hn s i := funext hs
    subst N
    simp only [total_counts] at hi
    exact congrArg (fun i => (i, A.counts hn s i)) hi
  · rintro rfl
    unfold checks report
    simp only [total_counts, implies_true, and_self]

def reportGroups (N : ℕ) (R : A.Report r d) : Finset (Fin r) :=
  univ.filter (fun g => N < 256 * A.total R (fun c t =>
    let w := A.cross t R.1 + Nat.clog 2 (Fintype.card A.I)
    (if c.1 = g then w else 0) + (if c.2.1 = g then w else 0)))

theorem report_groups (N : ℕ) (s : Packet n r d → A.I) :
    A.reportGroups N (A.report hn s) = (A.plan hn N s).groups := by
  simp only [reportGroups, report, total_counts, packetClass, plan, heavy, charge]
  rfl

/-- The public report has polynomially many count fields, each of
logarithmic bit length, at fixed cube and coefficient field. -/
theorem report_size :
    Fintype.card (A.Report r d) ≤
      2 ^ (Nat.clog 2 n + r ^ 3 * Fintype.card A.I * Nat.clog 2 (Fintype.card (Packet n r d) + 1)) := by
  change Fintype.card (Fin n × (Class r × A.I → Fin (Fintype.card (Packet n r d) + 1))) ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod (Class r) A.I]
  have he : Fintype.card (Class r) = r ^ 3 := by simp [Class]; ring
  rw [he, pow_add, mul_comm (r ^ 3 * Fintype.card A.I), pow_mul (2 : ℕ)]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) n)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)

end Expansion
end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-!
# Encoding the choices of one packet class

Once the report is fixed the total crossing width is independent of the
assignment of selectors in a class. The selectors and their crossing
bits therefore fit in a single bit string of the reported length.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Finset Classical
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)

abbrev Members (hn : 2 ≤ n) (R : A.Report r d) (c : Class r) :=
  {p : Packet n r d // packetClass hn R.1 p = c}

abbrev Selectors (hn : 2 ≤ n) (R : A.Report r d) (c : Class r) :=
  {s : A.Members hn R c → A.I // ∀ z, multiplicity s z = (R.2 (c, z)).val}

def shared (N : ℕ) (R : A.Report r d) (c : Class r) : Bool :=
  decide (c.1 ∉ A.reportGroups N R ∧ c.2.1 ∉ A.reportGroups N R)

abbrev Alphabet (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d) (c : Class r) :=
  Σ s : A.Selectors hn R c, A.Wires s.val R.1 (fun _ => A.shared N R c)

def classWidth (R : A.Report r d) (c : Class r) :=
  ∑ z, (R.2 (c, z)).val * (A.cross z R.1 + Nat.clog 2 (Fintype.card A.I))

variable {hn : 2 ≤ n} {R : A.Report r d} {c : Class r}

instance selectorFintype : Fintype (A.Selectors hn R c) := by
  unfold Selectors
  infer_instance

instance wiresFintype {N : ℕ} (s : A.Selectors hn R c) :
    Fintype (A.Wires s.val R.1 (fun _ => A.shared N R c)) := by
  unfold Wires
  infer_instance

instance alphabetFintype {N : ℕ} : Fintype (A.Alphabet hn N R c) := by
  unfold Alphabet
  infer_instance

theorem classWidth_spec (s : A.Selectors hn R c) :
    A.classWidth R c = ∑ p, (A.cross (s.val p) R.1 + Nat.clog 2 (Fintype.card A.I)) := by
  unfold classWidth
  simp_rw [← s.property, multiplicity, Fintype.card_subtype]
  have he (p : A.Members hn R c → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ i, if p i then 1 else 0 := by
    simp
  simp_rw [he, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

/-! # Packing one selector class in packet order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
open Finset Classical

section Pack
variable {P : Type} [LinearOrder P] [Fintype P] (f : P → ℕ)

def packOrder : Fin (∑ p, f p) ≃o Lex (Σ p, Fin (f p)) :=
  Fintype.orderIsoFinOfCardEq _ (by simp)

variable {l : ℕ} (hl : ∑ p, f p ≤ l)

/-- Concatenate blocks in packet order, padding with zero when necessary. -/
def pack : ((p : P) → Fin (f p) → Bool) ↪ (Fin l → Bool) := by
  let e := (packOrder f).symm.toEquiv.toEmbedding.trans (Fin.castLEEmb hl)
  refine ⟨fun x => Function.extend e (fun z => x z.1 z.2) (fun _ => false), ?_⟩
  intro x y he
  funext p i
  have hh := congrFun he (e ⟨p, i⟩)
  exact ((e.injective.extend_apply (fun z => x z.1 z.2) _ ⟨p, i⟩).symm.trans hh).trans
    (e.injective.extend_apply (fun z => y z.1 z.2) _ ⟨p, i⟩)

theorem pack_at (x : (p : P) → Fin (f p) → Bool) (z : Lex (Σ p, Fin (f p))) :
    pack f hl x (Fin.castLE hl ((packOrder f).symm z)) = x z.1 z.2 := by
  let e := (packOrder f).symm.toEquiv.toEmbedding.trans (Fin.castLEEmb hl)
  exact e.injective.extend_apply (fun y => x y.1 y.2) (fun _ => false) z

end Pack

variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)

def selectorCode : A.I ↪ (Fin (Nat.clog 2 (Fintype.card A.I)) → Bool) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card A.I)))

variable (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d) (c : Class r)

@[instance_reducible] def memberOrder : LinearOrder (A.Members hn R c) := by
  letI : LinearOrder (Packet n r d) :=
    inferInstanceAs (LinearOrder (Lex (Lex (Lex (Label n r) × Lex (Label n r)) × Fin d)))
  exact LinearOrder.lift' Subtype.val Subtype.val_injective

attribute [local instance] memberOrder

def selectorWidth := ∑ _ : A.Members hn R c, Nat.clog 2 (Fintype.card A.I)

variable {hn R c}

theorem classWidth_split (s : A.Selectors hn R c) :
    A.classWidth R c = A.selectorWidth hn R c + ∑ p, A.cross (s.val p) R.1 := by
  rw [A.classWidth_spec s, sum_add_distrib, add_comm]
  rfl

theorem tail_bound (s : A.Selectors hn R c) :
    ∑ p, A.width (s.val p) R.1 (A.shared N R c) ≤ A.classWidth R c - A.selectorWidth hn R c := by
  rw [A.classWidth_split s, Nat.add_sub_cancel_left]
  apply sum_le_sum
  intro p _
  unfold width
  split_ifs <;> omega

def selectorPrefix (s : A.Selectors hn R c) : Fin (A.selectorWidth hn R c) → Bool :=
  pack (fun _ : A.Members hn R c => Nat.clog 2 (Fintype.card A.I)) le_rfl
    (fun p => A.selectorCode (s.val p))

def crossingSuffix (z : A.Alphabet hn N R c) : Fin (A.classWidth R c - A.selectorWidth hn R c) → Bool :=
  pack _ (A.tail_bound N z.1) z.2

def codeSplit (s : A.Selectors hn R c) :
    Fin (A.classWidth R c) ≃ Fin (A.selectorWidth hn R c + (A.classWidth R c - A.selectorWidth hn R c)) :=
  finCongr (by have := A.classWidth_split s; omega)

/-- The fixed prefix determines the lengths of the crossing blocks. -/
def alphabetCode (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d) (c : Class r) :
    A.Alphabet hn N R c ↪ (Fin (A.classWidth R c) → Bool) where
  toFun z i := Fin.append (A.selectorPrefix z.1) (A.crossingSuffix N z) (A.codeSplit z.1 i)
  inj' := by
    rintro ⟨s, x⟩ ⟨s', y⟩ he
    have he' (i) :
        Fin.append (A.selectorPrefix s) (A.crossingSuffix N ⟨s, x⟩) i =
        Fin.append (A.selectorPrefix s') (A.crossingSuffix N ⟨s', y⟩) i := by
      have hi : A.codeSplit s' = A.codeSplit s := rfl
      simpa only [hi, Equiv.apply_symm_apply] using congrFun he ((A.codeSplit s).symm i)
    have hs : A.selectorPrefix s = A.selectorPrefix s' := funext fun i => by
      simpa only [Fin.append_left] using he' (Fin.castAdd _ i)
    unfold selectorPrefix at hs
    have hs' := (pack _ le_rfl).injective hs
    have : s = s' := Subtype.ext (funext fun p => A.selectorCode.injective (congrFun hs' p))
    subst s'
    have ht : A.crossingSuffix N ⟨s, x⟩ = A.crossingSuffix N ⟨s, y⟩ := funext fun i => by
      simpa only [Fin.append_right] using he' (Fin.natAdd _ i)
    have : x = y := (pack _ (A.tail_bound N s)).injective ht
    rw [this]

theorem alphabetCode_eq (z : A.Alphabet hn N R c) :
    A.alphabetCode hn N R c z =
      Fin.append (A.selectorPrefix z.1) (A.crossingSuffix N z) ∘ A.codeSplit z.1 := rfl

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Diagonal.TemplateSize -/
section
/-! # Locality at stations and junctions of a subdivided graph -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b)
  {x x' : Val a} {y y' : Val b} {s s' : G.End → Bool}

theorem station_local (v : G.V) (hs : ∀ e, G.station e = v → s e = s' e) :
    G.normalized.vertex x y s (.inl v) = G.normalized.vertex x' y' s' (.inl v) := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2
  · apply congrArg (bits (G.table v).1).symm
    funext i
    exact hs (.inl (G.src ⟨v, i⟩)) (congrArg Sigma.fst (G.src.symm_apply_apply _))
  · apply congrArg (bits (G.table v).2.1).symm
    funext i
    exact hs (.inr (G.dst ⟨v, i⟩)) (congrArg Sigma.fst (G.dst.symm_apply_apply _))

theorem junction_local (v : G.Joint)
    (hx : ∀ i, Sum.inl i = v → bits a x i = bits a x' i)
    (hy : ∀ j, Sum.inr (.inl j) = v → bits b y j = bits b y' j)
    (hs : ∀ e, G.junction e = v → s e = s' e) :
    G.normalized.vertex x y s (.inr v) = G.normalized.vertex x' y' s' (.inr v) := by
  let f (a b : Bool) : F := if a = b then 1 else 0
  rcases v with i|j|e
  · exact congrArg₂ f (hx i rfl) (hs (.inl (.inl i)) rfl)
  · exact congrArg₂ f (hs (.inr (.inl j)) rfl) (hy j rfl)
  · exact congrArg₂ f (hs (.inr (.inr e)) rfl) (hs (.inl (.inr e)) rfl)

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

/-! # Shared and private symbols of a reported contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Spectral
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d)

abbrev Edge (n r d h : ℕ) := (Position n r d h × Bool) ⊕ Class r

def owner (x : Label n r) : Worker r :=
  if x R.1 ∈ A.reportGroups N R then .station (x (other hn R.1)) else .home (x R.1)

def endpoint (p : Position n r d h) (b : Bool) : Label n r :=
  corner p.1.1 (if b then Cube.flip Finset.univ p.2.1 else p.2.1)

def src : Edge n r d h → Worker r
  | .inl (p, b) => A.owner hn N R (endpoint p b)
  | .inr c => if A.shared N R c then .home c.1 else .packet c.2.2

def dst : Edge n r d h → Worker r
  | .inl (p, b) =>
    let c := packetClass hn R.1 p.1
    if A.shared N R c then A.owner hn N R (endpoint p b) else .packet c.2.2
  | .inr c => if A.shared N R c then .home c.2.1 else .packet c.2.2

def size : Edge n r d h → ℕ
  | .inl _ => 1
  | .inr c => A.classWidth R c

abbrev symbol : Edge n r d h → Type
  | .inl _ => Bool
  | .inr c => A.Alphabet hn N R c

open Classical in
instance symbolFintype : (e : Edge n r d h) → Fintype (A.symbol hn N R e)
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr c => inferInstanceAs (Fintype (A.Alphabet hn N R c))

abbrev Assignment := (e : Edge n r d h) → A.symbol hn N R e

def rows {hn : 2 ≤ n} {N : ℕ} {R : A.Report r d} (a : A.Assignment hn N R) (b : Bool) :
    Packet n r d → Block n h := fun p i => a (.inl ((p, i), b))

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

section
/-!
# Sizes of worker templates

Projecting the vertex labels to any one coordinate preserves the
density bound. The two endpoints of the padded slots are exactly
uniform in each coordinate, so the same estimate covers padding pins.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Finset Spectral
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r d h M : ℕ} (L : Layout G n r h)

theorem project_bound {V : Type} [Fintype V] (f : V → Label n r)
    (hv : ∀ z, multiplicity f z * r ^ n ≤ M)
    (i : Fin n) (g : Fin r) :
    multiplicity (fun v => f v i) g * r ≤ M := by
  classical
  let Z := {z : Label n r // z i = g}
  let e : {v // f v i = g} ≃ (Σ z : Z, {v // f v = z.val}) :=
    { toFun := fun v => ⟨⟨f v.val, v.property⟩, v.val, rfl⟩
      invFun := fun p => ⟨p.2.val, by rw [p.2.property, p.1.property]⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨z, hz⟩, v, hv⟩; change f v = z at hv; subst z; rfl }
  have he : multiplicity (fun v => f v i) g = ∑ z : Z, multiplicity f z.val := by
    unfold multiplicity
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have hz : Fintype.card Z * r = r ^ n := label_uniform i g
  apply Nat.le_of_mul_le_mul_right (c := r ^ n) _ (pow_pos (Fin.pos g) _)
  calc
    _ = (∑ z : Z, multiplicity f z.val * r ^ n) * r := by rw [he, ← sum_mul, mul_right_comm]
    _ ≤ (∑ _z : Z, M) * r := Nat.mul_le_mul_right r (sum_le_sum fun z _ => hv z.val)
    _ = M * r ^ n := by simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]; rw [← hz]; ring

theorem Layout.vertex_bound (hv : ∀ z, multiplicity L.color z * r ^ n ≤ 16 * M)
    (i : Fin n) (g : Fin r) :
    multiplicity (fun v => L.color v i) g * r ≤ 16 * M := project_bound L.color hv i g

/-- In particular this counts every location of an input padding pin. -/
theorem endpoint_uniform (b : Bool) (i : Fin n) (g : Fin r) :
    multiplicity (fun p : Position n r d h => Expansion.endpoint p b i) g * r =
      Fintype.card (Position n r d h) := by
  let f (j : Cube n × Fin h) := if b then !(j.1 i) else j.1 i
  have he (p : Packet n r d) (j : Cube n × Fin h) :
      Expansion.endpoint (p, j) b i = group p.1 i (f j) := by
    cases b <;> simp [Expansion.endpoint, corner, group, Cube.flip, f]
  have hm : multiplicity (fun p : Position n r d h => Expansion.endpoint p b i) g =
      ∑ j : Cube n × Fin h, multiplicity (fun p : Packet n r d => group p.1 i (f j)) g := by
    simp only [multiplicity, Fintype.card_subtype]
    have hcard (p : Position n r d h → Prop) [DecidablePred p] :
        (univ.filter p).card = ∑ i, if p i then 1 else 0 := by simp
    rw [hcard, Fintype.sum_prod_type, sum_comm]
    simp only [he, sum_boole, Nat.cast_id]
  rw [hm, sum_mul]
  simp only [group_uniform, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
    Position, Fintype.card_prod]
  ring

theorem Layout.end_bound (hv : Fintype.card (Position n r L.d h) ≤ 13 * M)
    (i : Fin n) (g : Fin r) :
    (multiplicity (fun e => L.color (.inl (G.station e)) i) g +
      multiplicity (fun e => L.color (.inr (G.junction e)) i) g) * r ≤ 26 * M := by
  have bound (b : Bool) (f : G.End → Fin r)
      (hf : ∀ e, Expansion.endpoint (L.assign e) b i = f e) :
      multiplicity f g * r ≤ 13 * M := by
    have he : multiplicity f g ≤
        multiplicity (fun p : Position n r L.d h => Expansion.endpoint p b i) g := by
      let lift : {e // f e = g} → {p // Expansion.endpoint p b i = g} :=
        fun e => ⟨L.assign e.val, (hf e.val).trans e.property⟩
      apply Fintype.card_le_of_injective lift
      intro x y hxy
      exact Subtype.ext (L.assign.injective (congrArg Subtype.val hxy))
    exact (Nat.mul_le_mul_right r he).trans ((endpoint_uniform b i g).le.trans hv)
  have h₀ := bound false (fun e => L.color (.inl (G.station e)) i)
    (fun e => congrArg (fun t => t.1 i) (L.follows e))
  have h₁ := bound true (fun e => L.color (.inr (G.junction e)) i)
    (fun e => congrArg (fun t => t.2 i) (L.follows e))
  rw [add_mul]
  omega

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Diagonal.Physical -/
section
/-!
# Routing virtual bits over complete physical links

Bit number `i` of a pair passes through processor `i % R`. If that
processor is an endpoint, the path is direct. The two orientations of
each physical link use even and odd positions. At a given endpoint,
each other endpoint is allotted a disjoint interval of quotients `i/R`.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

open Finset
variable {R n : ℕ}

abbrev Link (R : ℕ) := {p : Fin R × Fin R // p.1 < p.2}
abbrev Slot (R n : ℕ) := Link R × Fin (n / (4 * R))

/-- The sum of the two processor indices modulo R gives at most R
matchings. Both endpoints use the very same address for a shared bit. -/
def address (s : Slot R n) : Fin (n / 4) :=
  Fin.castLE (by rw [← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le _ _)
    (finProdFinEquiv (s.1.val.1 + s.1.val.2, s.2))

theorem address_injective {s t : Slot R n} (u : Fin R)
    (hs : u = s.1.val.1 ∨ u = s.1.val.2) (ht : u = t.1.val.1 ∨ u = t.1.val.2)
    (h : address s = address t) : s = t := by
  have he : (s.1.val.1 + s.1.val.2, s.2) = (t.1.val.1 + t.1.val.2, t.2) :=
    finProdFinEquiv.injective (Fin.ext (congrArg (fun i : Fin (n / 4) => i.val) h))
  obtain ⟨he, hp⟩ := Prod.mk.inj he
  refine Prod.ext (Subtype.ext ?_) hp
  have h₁ := s.1.property
  have h₂ := t.1.property
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [← hs, ← ht, add_comm] at he <;> apply Prod.ext <;> omega

abbrev Virtual (q : Fin R → Fin R → ℕ) := Σ p : Link R, Fin (q p.val.1 p.val.2)

variable {q : Fin R → Fin R → ℕ}

def via (b : Virtual q) : Fin R :=
  ⟨b.2.val % R, Nat.mod_lt _ b.1.val.1.pos⟩

/-- There is a leg from each endpoint to the intermediate processor,
except when they coincide. -/
abbrev Leg (q : Fin R → Fin R → ℕ) :=
  Σ b : Virtual q, {u : Fin R // (u = b.1.val.1 ∨ u = b.1.val.2) ∧ u ≠ via b}

def other (l : Leg q) : Fin R :=
  if l.2.val = l.1.1.val.1 then l.1.1.val.2 else l.1.1.val.1

theorem has_leg (b : Virtual q) : ∃ l : Leg q, l.1 = b := by
  by_cases h : b.1.val.1 = via b
  · exact ⟨⟨b, b.1.val.2, .inr rfl, h ▸ b.1.property.ne'⟩, rfl⟩
  · exact ⟨⟨b, b.1.val.1, .inl rfl, h⟩, rfl⟩

private theorem endpoints (l : Leg q) :
    (l.2.val = l.1.1.val.1 ∧ other l = l.1.1.val.2) ∨
    (l.2.val = l.1.1.val.2 ∧ other l = l.1.1.val.1) := by
  unfold other
  split
  · exact .inl ⟨by assumption, rfl⟩
  · exact .inr ⟨l.2.property.1.resolve_left (by assumption), rfl⟩

private theorem index_lt (hs : ∀ u v, q u v = q v u) (l : Leg q) :
    l.1.2.val < q l.2.val (other l) := by
  rcases endpoints l with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, h']; exact l.1.2.isLt
  · rw [h, h']; exact l.1.2.isLt.trans_eq (hs _ _)

private def offset (p : Fin R → ℕ) (v : Fin R) : ℕ :=
  ∑ z ∈ Iio v, (p z / R + 1)

private theorem offset_le (p : Fin R → ℕ) (v : Fin R) (s : Finset (Fin R))
    (hs : ∀ z ≤ v, z ∈ s) :
    offset p v + p v / R + 1 ≤ ∑ z ∈ s, (p z / R + 1) := by
  have h : insert v (Iio v) ⊆ s := by
    intro z hz
    simp only [mem_insert, mem_Iio] at hz
    exact hs z (by omega)
  have hb := sum_le_sum_of_subset (f := fun z => p z / R + 1) h
  rw [sum_insert (by simp)] at hb
  unfold offset
  omega

private theorem offset_unique (p : Fin R → ℕ) {v z : Fin R} {i j : ℕ}
    (hi : i < p v) (hj : j < p z)
    (h : offset p v + i / R = offset p z + j / R) : v = z ∧ i / R = j / R := by
  have before (a b : Fin R) (hab : a < b) : offset p a + p a / R + 1 ≤ offset p b :=
    offset_le p a (Iio b) (fun _ hx => mem_Iio.mpr (lt_of_le_of_lt hx hab))
  have := Nat.zero_le (i / R)
  have := Nat.zero_le (j / R)
  rcases lt_trichotomy v z with hv | rfl | hv
  · have := before v z hv
    have := Nat.div_le_div_right (c := R) hi.le
    omega
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  · have := before z v hv
    have := Nat.div_le_div_right (c := R) hj.le
    omega

private theorem capacity (p : Fin R → ℕ) (hp : ∑ v, p v ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)
    (v : Fin R) {i : ℕ} (hi : i < p v) :
    2 * (offset p v + i / R) + 1 < n / (4 * R) := by
  have hb : offset p v + i / R + 1 ≤ ∑ z, (p z / R + 1) := by
    have := offset_le p v univ (fun z _ => mem_univ z)
    have := Nat.div_le_div_right (c := R) hi.le
    omega
  have hd : (offset p v + i / R + 1) * R ≤ n / 64 + R ^ 2 := by
    calc
      _ ≤ (∑ z, (p z / R + 1)) * R := Nat.mul_le_mul_right R hb
      _ ≤ ∑ z, (p z + R) := by
        rw [sum_mul]
        apply sum_le_sum
        intro z _
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      _ ≤ n / 64 + R ^ 2 := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two]
        exact Nat.add_le_add_right hp _
  have hr := v.pos
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  nlinarith only [hd, hn, Nat.div_mul_le_self n 64]

/-- The actual unordered processor pair carrying a leg. -/
def link (l : Leg q) : Link R :=
  if h : l.2.val < via l.1 then ⟨(l.2.val, via l.1), h⟩
  else ⟨(via l.1, l.2.val), lt_of_le_of_ne (le_of_not_gt h) l.2.property.2.symm⟩

theorem incident (l : Leg q) (u : Fin R) :
    (u = (link l).val.1 ∨ u = (link l).val.2) ↔ (u = l.2.val ∨ u = via l.1) := by
  unfold link
  split
  · rfl
  · exact or_comm

/-- Both endpoints can read the bit, including on a direct path. -/
theorem at_endpoint (b : Virtual q) (u : Fin R) (h : u = b.1.val.1 ∨ u = b.1.val.2) :
    ∃ l : Leg q, l.1 = b ∧ (u = (link l).val.1 ∨ u = (link l).val.2) := by
  by_cases he : u = via b
  · obtain ⟨l, hl⟩ := has_leg b
    exact ⟨l, hl, (incident l u).mpr (.inr (by rw [hl, he]))⟩
  · let l : Leg q := ⟨b, u, h, he⟩
    exact ⟨l, rfl, (incident l u).mpr (.inl rfl)⟩

def position (l : Leg q) : ℕ :=
  2 * (offset (q l.2.val) (other l) + l.1.2.val / R) + if l.2.val < via l.1 then 0 else 1

private theorem leg_ext {l k : Leg q} (hu : l.2.val = k.2.val) (hv : other l = other k)
    (hi : l.1.2.val = k.1.2.val) : l = k := by
  have he : l.1.1 = k.1.1 := by
    apply Subtype.ext
    have h₁ := l.1.1.property
    have h₂ := k.1.1.property
    rcases endpoints l with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      rcases endpoints k with ⟨g, g'⟩ | ⟨g, g'⟩ <;> apply Prod.ext <;> omega
  rcases l with ⟨⟨a, i⟩, u⟩
  rcases k with ⟨⟨b, j⟩, v⟩
  change a = b at he
  subst b
  have hh : i = j := Fin.ext hi
  subst j
  have : u = v := Subtype.ext hu
  subst v
  rfl

variable (hs : ∀ u v, q u v = q v u) (hq : ∀ u, ∑ v, q u v ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)

def slot (l : Leg q) : Slot R n :=
  (link l, ⟨position l, by
    have hb := capacity _ (hq l.2.val) hn _ (index_lt hs l)
    unfold position
    split <;> omega⟩)

theorem injective : Function.Injective (slot hs hq hn) := by
  intro l k h
  have he : (link l).val = (link k).val := congrArg (fun s => s.1.val) h
  have hp : position l = position k := congrArg (fun s => s.2.val) h
  have hh : l.2.val = k.2.val ∧ via l.1 = via k.1 ∧
      offset (q l.2.val) (other l) + l.1.2.val / R =
        offset (q k.2.val) (other k) + k.1.2.val / R := by
    unfold link at he
    unfold position at hp
    split_ifs at he hp <;> simp only [Prod.mk.injEq] at he <;> omega
  obtain ⟨hu, hm, ho⟩ := hh
  have ha := index_lt hs k
  rw [← hu] at ho ha
  obtain ⟨hv, hd⟩ := offset_unique _ (index_lt hs l) ha ho
  apply leg_ext hu hv
  have hr : l.1.2.val % R = k.1.2.val % R := congrArg Fin.val hm
  calc
    _ = l.1.2.val % R + R * (l.1.2.val / R) := (Nat.mod_add_div ..).symm
    _ = _ := by rw [hr, hd, Nat.mod_add_div]

/-- Fixing unused slots to zero makes the physical encoding unique. -/
theorem encode (x : Virtual q → Bool) :
    ∃! y : Slot R n → Bool, (∀ l, y (slot hs hq hn l) = x l.1) ∧
      (∀ s ∉ Set.range (slot hs hq hn), y s = false) := by
  let y := Function.extend (slot hs hq hn) (fun l => x l.1) (fun _ => false)
  have hy (l : Leg q) : y (slot hs hq hn l) = x l.1 :=
    (injective hs hq hn).extend_apply _ _ _
  have hz (s : Slot R n) (h : s ∉ Set.range (slot hs hq hn)) : y s = false :=
    Function.extend_apply' _ _ _ h
  refine ⟨y, ⟨hy, hz⟩, fun z h => ?_⟩
  funext s
  by_cases hr : s ∈ Set.range (slot hs hq hn)
  · obtain ⟨l, rfl⟩ := hr
    rw [hy, h.1]
  · rw [hz s hr, h.2 s hr]

/-- When the two legs agree at their shared intermediate processor,
they determine a unique virtual bit assignment. -/
theorem decode (y : Slot R n → Bool)
    (h : ∀ l k, l.1 = k.1 → y (slot hs hq hn l) = y (slot hs hq hn k)) :
    ∃! x : Virtual q → Bool, ∀ l, y (slot hs hq hn l) = x l.1 := by
  choose g hg using (has_leg (q := q))
  refine ⟨fun b => y (slot hs hq hn (g b)), fun l => h _ _ (hg _).symm, ?_⟩
  intro x hx
  funext b
  exact (congrArg x (hg b)).symm.trans (hx (g b)).symm

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Links
end

/-!
# Contracting local tables over physical links

A processor sees the shared positions of its incident links. It tests
equality at every relay and pins unused positions to zero. Each virtual
assignment then contributes exactly once, in any characteristic.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

open Classical
variable {R n : ℕ} {q : Fin R → Fin R → ℕ}

def sees (u : Fin R) (p : Link R) : Prop := u = p.val.1 ∨ u = p.val.2

/-- Read the incident bits at synchronized addresses. Other positions
in the reserved link interval contain zero. -/
def view (u : Fin R) (y : Slot R n → Bool) : Fin (n / 4) → Bool :=
  Function.extend (fun s : {s : Slot R n // sees u s.1} => address s.val)
    (fun s => y s.val) (fun _ => false)

theorem view_address (u : Fin R) (y : Slot R n → Bool) (s : Slot R n) (h : sees u s.1) :
    view u y (address s) = y s := by
  have hi : Function.Injective (fun t : {s : Slot R n // sees u s.1} => address t.val) :=
    fun a b he => Subtype.ext (address_injective u a.2 b.2 he)
  exact hi.extend_apply _ _ ⟨s, h⟩

variable (hs : ∀ u v, q u v = q v u) (hq : ∀ u, ∑ v, q u v ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)

def valid (u : Fin R) (t : Fin (n / 4) → Bool) : Prop :=
  (∀ l k, l.1 = k.1 → via l.1 = u →
    t (address (slot hs hq hn l)) = t (address (slot hs hq hn k))) ∧
  (∀ s ∉ Set.range (slot hs hq hn), u = s.1.val.1 → t (address s) = false)

def receive (u : Fin R) (t : Fin (n / 4) → Bool) (b : Virtual q) : Bool :=
  if h : sees u b.1 then t (address (slot hs hq hn (at_endpoint b u h).choose)) else false

private def Tied (x : Virtual q → Bool) (y : Slot R n → Bool) : Prop :=
  (∀ l, y (slot hs hq hn l) = x l.1) ∧ ∀ s ∉ Set.range (slot hs hq hn), y s = false

private theorem via_sees (l : Leg q) : sees (via l.1) (slot hs hq hn l).1 :=
  (incident l _).mpr (.inr rfl)

private theorem valid_of_tied {x y} (h : Tied hs hq hn x y) (u : Fin R) :
    valid hs hq hn u (view u y) := by
  constructor
  · intro l k hl hu
    subst u
    have hk : sees (via l.1) (slot hs hq hn k).1 := hl ▸ via_sees hs hq hn k
    rw [view_address _ _ _ (via_sees hs hq hn l), view_address _ _ _ hk, h.1, h.1, hl]
  · intro s he hu
    rw [view_address _ _ _ (.inl hu), h.2 s he]

private theorem tied_of_valid (y : Slot R n → Bool)
    (hy : ∀ u, valid hs hq hn u (view u y)) : ∃! x, Tied hs hq hn x y := by
  have he (l k : Leg q) (h : l.1 = k.1) : y (slot hs hq hn l) = y (slot hs hq hn k) := by
    have hh := (hy (via l.1)).1 l k h rfl
    have hk : sees (via l.1) (slot hs hq hn k).1 := h ▸ via_sees hs hq hn k
    rwa [view_address _ _ _ (via_sees hs hq hn l), view_address _ _ _ hk] at hh
  obtain ⟨x, hx, hu⟩ := decode hs hq hn y he
  refine ⟨x, ⟨hx, ?_⟩, fun z hz => hu z hz.1⟩
  intro s h
  have := (hy s.1.val.1).2 s h rfl
  rwa [view_address _ _ _ (.inl rfl)] at this

variable {F : Type} [Field F]

/-- A table whose input is only the processor's reserved interval. -/
def site (g : Fin R → (Virtual q → Bool) → F) (u : Fin R) (t : Fin (n / 4) → Bool) : F :=
  if valid hs hq hn u t then g u (receive hs hq hn u t) else 0

theorem eval (g : Fin R → (Virtual q → Bool) → F)
    (hg : ∀ u x x', (∀ b, sees u b.1 → x b = x' b) → g u x = g u x') :
    (∑ x, ∏ u, g u x) = ∑ y, ∏ u, site hs hq hn g u (view u y) := by
  have heq (x y) (h : Tied hs hq hn x y) (u : Fin R) :
      site hs hq hn g u (view u y) = g u x := by
    rw [site, if_pos (valid_of_tied hs hq hn h u)]
    apply hg
    intro b hb
    rw [receive, dif_pos hb]
    obtain ⟨he, hl⟩ := (at_endpoint b u hb).choose_spec
    rw [view_address u y (slot hs hq hn _) hl, h.1, he]
  calc
    _ = ∑ x, ∑ y, if Tied hs hq hn x y then ∏ u, g u x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      obtain ⟨y, hy, hu⟩ : ∃! y, Tied hs hq hn x y := encode hs hq hn x
      rw [Fintype.sum_eq_single y (fun z hz => if_neg (fun h => hz (hu z h))), if_pos hy]
    _ = ∑ y, ∑ x, if Tied hs hq hn x y then ∏ u, g u x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : ∀ u, valid hs hq hn u (view u y)
      · obtain ⟨x, hx, hu⟩ := tied_of_valid hs hq hn y h
        rw [Fintype.sum_eq_single x (fun z hz => if_neg (fun h => hz (hu z h))), if_pos hx]
        simp_rw [heq x y hx]
      · obtain ⟨u, hu⟩ := not_forall.mp h
        have hb (x) : ¬ Tied hs hq hn x y := fun h => hu (valid_of_tied hs hq hn h u)
        simp only [hb, ite_false, Finset.sum_const_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ u) (if_neg hu)).symm

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Links
end

/-!
# Local contraction with arbitrary virtual links

Parallel edges may be numbered in any prescribed order. Loops are
summed privately so they consume no physical links.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

open Classical
variable {R n : ℕ} {M : Type} [Fintype M] (src dst : M → Fin R)

abbrev Between (u v : Fin R) :=
  {e // (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)}

def count (u v : Fin R) : ℕ := Fintype.card (Between src dst u v)

abbrev Numbering := ∀ u v, Fin (count src dst u v) ≃ Between src dst u v

theorem count_symm (u v : Fin R) : count src dst u v = count src dst v u := by
  simp only [count, Between, or_comm]

theorem count_le (u : Fin R) :
    ∑ v, count src dst u v ≤ Fintype.card {e // src e = u ∨ dst e = u} := by
  let f : (Σ v, Between src dst u v) → {e // src e = u ∨ dst e = u} :=
    fun t => ⟨t.2.val, by rcases t.2.property with h | h <;> grind⟩
  have hi : Function.Injective f := by
    rintro ⟨v, e⟩ ⟨w, k⟩ he
    have eqn : e.val = k.val := congrArg Subtype.val he
    have h₁ := e.property
    have h₂ := k.property
    have : v = w := by grind
    subst w
    rw [Subtype.ext eqn]
  simpa only [Fintype.card_sigma, count] using Fintype.card_le_of_injective f hi

variable (serial : Numbering src dst)

abbrev Private (u : Fin R) := Fin (count src dst u u)
abbrev Edges := Virtual (count src dst) ⊕ Σ u, Private src dst u

def edge : Edges src dst → M
  | .inl ⟨p, i⟩ => (serial p.val.1 p.val.2 i).val
  | .inr ⟨u, i⟩ => (serial u u i).val

private theorem edge_injective : Function.Injective (edge src dst serial) := by
  have distinct (p : Link R) (u : Fin R) i j :
      (serial p.val.1 p.val.2 i).val ≠ (serial u u j).val := by
    have hi := (serial p.val.1 p.val.2 i).property
    have hj := (serial u u j).property
    have hp := p.property
    grind
  rintro (⟨p, i⟩ | ⟨u, i⟩) (⟨q, j⟩ | ⟨v, j⟩) he <;> dsimp only [edge] at he
  · have hi := (serial p.val.1 p.val.2 i).property
    have hj := (serial q.val.1 q.val.2 j).property
    have hp := p.property
    have hq := q.property
    have : p = q := Subtype.ext (Prod.ext (by grind) (by grind))
    subst q
    rw [(serial _ _).injective (Subtype.ext he)]
  · exact (distinct p v i j he).elim
  · exact (distinct q u j i he.symm).elim
  · have hi := (serial u u i).property
    have hj := (serial v v j).property
    have : u = v := by grind
    subst v
    rw [(serial _ _).injective (Subtype.ext he)]

private theorem edge_surjective : Function.Surjective (edge src dst serial) := by
  intro e
  have h (u v : Fin R) (huv : u < v)
      (he : (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) :
      ∃ i, edge src dst serial i = e := by
    obtain ⟨i, hi⟩ := (serial u v).surjective ⟨e, he⟩
    exact ⟨.inl ⟨⟨(u, v), huv⟩, i⟩, congrArg Subtype.val hi⟩
  rcases lt_trichotomy (src e) (dst e) with hl | he | hl
  · exact h _ _ hl (.inl ⟨rfl, rfl⟩)
  · obtain ⟨i, hi⟩ := (serial (src e) (src e)).surjective ⟨e, .inl ⟨rfl, he.symm⟩⟩
    exact ⟨.inr ⟨src e, i⟩, congrArg Subtype.val hi⟩
  · exact h _ _ hl (.inr ⟨rfl, rfl⟩)

def ports : Edges src dst ≃ M :=
  Equiv.ofBijective (edge src dst serial) ⟨edge_injective src dst serial, edge_surjective src dst serial⟩

def assignments :
    (Virtual (count src dst) → Bool) × ((u : Fin R) → Private src dst u → Bool) ≃ (M → Bool) :=
  ((Equiv.refl _).prodCongr (Equiv.piCurry (fun _ _ => Bool)).symm).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      ((ports src dst serial).arrowCongr (.refl _)))

private theorem assignments_at (x z) (e : Edges src dst) :
    assignments src dst serial (x, z) (ports src dst serial e) =
      Sum.elim x (fun p => z p.1 p.2) e := by
  unfold assignments
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Equiv.refl_apply]
  cases e <;> rfl

private theorem assignments_local (u : Fin R) (x x' z z')
    (hx : ∀ b, sees u b.1 → x b = x' b) (hz : z u = z' u)
    (e : M) (he : src e = u ∨ dst e = u) :
    assignments src dst serial (x, z) e = assignments src dst serial (x', z') e := by
  obtain ⟨k, rfl⟩ := (ports src dst serial).surjective e
  rw [assignments_at, assignments_at]
  rcases k with ⟨p, i⟩ | ⟨v, i⟩
  · apply hx
    have h := (serial p.val.1 p.val.2 i).property
    change src (serial p.val.1 p.val.2 i).val = u ∨ dst (serial p.val.1 p.val.2 i).val = u at he
    change u = p.val.1 ∨ u = p.val.2
    grind
  · have h := (serial v v i).property
    change src (serial v v i).val = u ∨ dst (serial v v i).val = u at he
    have hv : v = u := by grind
    subst v
    exact congrFun hz i

variable (hd : ∀ u, Fintype.card {e // src e = u ∨ dst e = u} ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)
variable {F : Type} [Field F] (g : Fin R → (M → Bool) → F)

def tally (u : Fin R) (x : Virtual (count src dst) → Bool) : F :=
  ∑ z : Private src dst u → Bool,
    g u (assignments src dst serial (x, Function.update (fun _ _ => false) u z))

def worker (u : Fin R) (t : Fin (n / 4) → Bool) : F :=
  site (count_symm src dst) (fun u => (count_le src dst u).trans (hd u)) hn
    (tally src dst serial g) u t

theorem contract [DecidableEq M]
    (hg : ∀ u x y, (∀ e, src e = u ∨ dst e = u → x e = y e) → g u x = g u y) :
    (∑ x, ∏ u, g u x) = ∑ y, ∏ u, worker src dst serial hd hn g u (view u y) := by
  have ht (u : Fin R) (x x' : Virtual (count src dst) → Bool)
      (hx : ∀ b, sees u b.1 → x b = x' b) :
      tally src dst serial g u x = tally src dst serial g u x' := by
    apply Finset.sum_congr rfl
    intro z _
    exact hg _ _ _ (assignments_local src dst serial u _ _ _ _ hx rfl)
  unfold worker
  rw [← eval _ _ _ _ ht, ← (assignments src dst serial).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  unfold tally
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.prod_congr rfl
  intro u _
  exact hg _ _ _ (assignments_local src dst serial u _ _ _ _ (fun _ _ => rfl)
    (by simp))

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Links
end

/-!
# Routing finite alphabets

At each endpoint, privately sum over the incident symbols and require
their encodings to match the shared bits. An injective code forces the
same symbol at both ends. A loop needs no shared bits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Encoded

open Classical
variable {R n : ℕ} {M : Type} (src dst : M → Fin R)
variable (alph : M → Type) (w : M → ℕ) (code : ∀ e, alph e ↪ (Fin (w e) → Bool))

abbrev Shared := {e // src e ≠ dst e}
abbrev Bits := Σ e : Shared src dst, Fin (w e.val)
abbrev Local (u : Fin R) := (e : {e // src e = u ∨ dst e = u}) → alph e.val

abbrev left (b : Bits src dst w) := src b.1.val
abbrev right (b : Bits src dst w) := dst b.1.val

def restrict (u : Fin R) (x : ∀ e, alph e) : Local src dst alph u :=
  fun e => x e.val

def agrees (u : Fin R) (b : Bits src dst w → Bool) (t : Local src dst alph u) : Prop :=
  ∀ (e : Shared src dst) (he : src e.val = u ∨ dst e.val = u) (j : Fin (w e.val)),
    code e.val (t ⟨e.val, he⟩) j = b ⟨e, j⟩

private abbrev State := (Bits src dst w → Bool) × ((u : Fin R) → Local src dst alph u)

private def encode (x : ∀ e, alph e) : State src dst alph w :=
  (fun b => code b.1.val (x b.1.val) b.2, fun u => restrict src dst alph u x)

private theorem injective : Function.Injective (encode src dst alph w code) := by
  intro x y he
  funext e
  exact congrArg (fun s : State src dst alph w => s.2 (src e) ⟨e, .inl rfl⟩) he

private theorem coherent (s : State src dst alph w) :
    (∀ u, agrees src dst alph w code u s.1 (s.2 u)) ↔
      ∃ x, encode src dst alph w code x = s := by
  constructor
  · intro ok
    let x (e : M) := s.2 (src e) ⟨e, .inl rfl⟩
    refine ⟨x, Prod.ext ?_ ?_⟩
    · funext ⟨e, j⟩
      exact ok (src e.val) e (.inl rfl) j
    · funext u ⟨e, he⟩
      by_cases h : src e = u
      · subst u; rfl
      · have hne : src e ≠ dst e := fun heq => h (heq.trans (he.resolve_left h))
        apply (code e).injective
        funext j
        exact (ok (src e) ⟨e, hne⟩ (.inl rfl) j).trans (ok u ⟨e, hne⟩ he j).symm
  · rintro ⟨x, rfl⟩ _ _ _ _
    rfl

variable [Fintype M] [∀ e, Fintype (alph e)]

theorem load (u : Fin R) :
    Fintype.card {b : Bits src dst w // left src dst w b = u ∨ right src dst w b = u} =
      ∑ e ∈ Finset.univ.filter (fun e => src e ≠ dst e ∧ (src e = u ∨ dst e = u)), w e := by
  let T := {e // src e ≠ dst e ∧ (src e = u ∨ dst e = u)}
  let E : {b : Bits src dst w // left src dst w b = u ∨ right src dst w b = u} ≃
      (Σ e : T, Fin (w e.val)) := {
    toFun := fun b => ⟨⟨b.1.1.val, b.1.1.property, b.2⟩, b.1.2⟩
    invFun := fun s => ⟨⟨⟨s.1.val, s.1.property.1⟩, s.2⟩, s.1.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype _ (by simp) w).symm

variable [DecidableEq M]
variable (hd : ∀ u, ∑ e ∈ Finset.univ.filter
  (fun e => src e ≠ dst e ∧ (src e = u ∨ dst e = u)), w e ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)

variable {F : Type} [Field F] (g : Fin R → (∀ e, alph e) → F)

def localize (u : Fin R) (t : Local src dst alph u) : F :=
  if h : Nonempty (∀ e, alph e) then
    g u (fun e => if he : src e = u ∨ dst e = u then t ⟨e, he⟩ else (choice h) e)
  else 0

def bitSite (u : Fin R) (b : Bits src dst w → Bool) : F :=
  ∑ t, if agrees src dst alph w code u b t then localize src dst alph g u t else 0

private theorem bitSite_local (u : Fin R) (x y : Bits src dst w → Bool)
    (he : ∀ e, left src dst w e = u ∨ right src dst w e = u → x e = y e) :
    bitSite src dst alph w code g u x = bitSite src dst alph w code g u y := by
  have ho (t) : agrees src dst alph w code u x t ↔ agrees src dst alph w code u y t :=
    ⟨fun h e h' j => (h e h' j).trans (he ⟨e, j⟩ h'),
      fun h e h' j => (h e h' j).trans (he ⟨e, j⟩ h').symm⟩
  simp only [bitSite, ho]

private theorem bit_sum
    (hg : ∀ u x y, (∀ e, src e = u ∨ dst e = u → x e = y e) → g u x = g u y) :
    (∑ x, ∏ u, g u x) = ∑ b, ∏ u, bitSite src dst alph w code g u b := by
  let enc := encode src dst alph w code
  let ok := agrees src dst alph w code
  let v := localize src dst alph g
  have hv (u) (x) : v u ((enc x).2 u) = g u x := by
    unfold v localize
    rw [dif_pos (show Nonempty (∀ e, alph e) from ⟨x⟩)]
    exact hg _ _ _ (fun e he => by rw [dif_pos he]; rfl)
  have heq (s : State src dst alph w) :
      (∑ x, if enc x = s then ∏ u, g u x else 0) =
        ∏ u, if ok u s.1 (s.2 u) then v u (s.2 u) else 0 := by
    by_cases h : ∀ u, ok u s.1 (s.2 u)
    · obtain ⟨x, hx⟩ := (coherent src dst alph w code s).mp h
      change enc x = s at hx
      simp only [h, ite_true]
      rw [← hx]
      have hi : Function.Injective enc := injective src dst alph w code
      simp only [hi.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hv]
    · have hn (x) : enc x ≠ s :=
        fun e => h ((coherent src dst alph w code s).mpr ⟨x, e⟩)
      obtain ⟨u, hu⟩ := not_forall.mp h
      simp only [hn, ite_false, Finset.sum_const_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ u) (if_neg hu)).symm
  calc
    _ = ∑ x, ∑ s, if enc x = s then ∏ u, g u x else 0 := by simp
    _ = ∑ s, ∑ x, if enc x = s then ∏ u, g u x else 0 := Finset.sum_comm
    _ = _ := by
      simp_rw [heq]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      unfold bitSite
      rw [Fintype.prod_sum]

def worker (serial : Links.Numbering (left src dst w) (right src dst w)) :
    Fin R → (Fin (n / 4) → Bool) → F :=
  Links.worker _ _ serial (fun u => (load src dst w u).le.trans (hd u)) hn
    (bitSite src dst alph w code g)

/-- The alphabet on each edge may be empty. Only edges joining distinct
processors contribute to the bandwidth condition. -/
theorem contract
    (hg : ∀ u x y, (∀ e, src e = u ∨ dst e = u → x e = y e) → g u x = g u y)
    (serial : Links.Numbering (left src dst w) (right src dst w) :=
      fun _ _ => (Fintype.equivFin _).symm) :
    (∑ x, ∏ u, g u x) =
      ∑ y, ∏ u, worker src dst alph w code hd hn g serial u (Links.view u y) := by
  rw [bit_sum src dst alph w code g hg]
  exact Links.contract _ _ serial _ hn _ (bitSite_local src dst alph w code g)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Encoded
end

/-!
# Link usage under a valid report

A shared class transmits its selector and crossing bits. Other classes
transmit the individual packet positions. Loops consume no bandwidth.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Spectral Finset
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (s : Packet n r d → A.I) (u : Worker r)

private theorem owner_plan (x : Label n r) :
    A.owner hn N (A.report hn s) x = (A.plan hn N s).base x := by
  rw [owner, report_groups]
  rfl

private theorem shared_plan (p : Packet n r d) :
    A.shared N (A.report hn s) (packetClass hn (A.report hn s).1 p) = true ↔
      ¬(A.plan hn N s).marked p := by
  rw [shared, decide_eq_true_eq, report_groups]
  change (_ ∉ _ ∧ _ ∉ _) ↔ ¬ ∃ b, group p.1 (A.report hn s).1 b ∈ _
  simp only [packetClass, Bool.exists_bool, not_or]

private def bill (R : A.Report r d) (e : Edge n r d h) (k : ℕ) : ℕ :=
  if A.src hn N R e ≠ A.dst hn N R e ∧ (A.src hn N R e = u ∨ A.dst hn N R e = u)
    then k else 0

private theorem class_sumFromSiteBound :
    let R := A.report hn s
    ∑ c, A.bill hn N u R (.inr c) (A.classWidth R c) =
      ∑ p, A.bill hn N u R (.inr (packetClass hn R.1 p)) ((A.plan hn N s).q p) := by
  intro R
  let f (c : Class r) (z : A.I) := A.bill hn N u R (.inr c)
    (A.cross z R.1 + Nat.clog 2 (Fintype.card A.I))
  calc
    _ = A.total R f := by
      unfold total
      conv_rhs => rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro c _
      unfold f bill classWidth
      split <;> simp_all
    _ = _ := A.total_counts hn s R.1 f

private abbrev Index (n h : ℕ) := Bool × Cube n × Fin h

private def positionPair : Packet n r d × Index n h ≃ Position n r d h × Bool where
  toFun t := ((t.1, t.2.2), t.2.1)
  invFun t := (t.1.1, t.2, t.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem packet_bill (p : Packet n r d) :
    let R := A.report hn s
    let π := A.plan hn N s
    (∑ k, A.bill hn N u R (.inl (positionPair (p, k))) 1) +
      A.bill hn N u R (.inr (packetClass hn R.1 p)) (π.q p) ≤ π.slotsAt h u p := by
  intro R π
  let c := packetClass hn R.1 p
  let e (k : Index n h) : Edge n r d h := .inl (positionPair (p, k))
  let T := {m : π.Message h p // π.sender p m = u ∨ π.receiver p m = u}
  change (∑ k, A.bill hn N u R (e k) 1) + A.bill hn N u R (.inr c) (π.q p) ≤ Fintype.card T
  have hm : A.shared N R c = true ↔ ¬π.marked p := A.shared_plan hn N s p
  have hd (k) : A.dst hn N R (e k) = if A.shared N R c then A.src hn N R (e k)
      else .packet c.2.2 := rfl
  by_cases hs : A.shared N R c = true
  · have hb (k) : A.bill hn N u R (e k) 1 = 0 := by simp [bill, hd, hs]
    simp only [hb, sum_const_zero, zero_add]
    simp only [bill, src, dst, hs, ite_true]
    split
    · rename_i hu
      let f : Fin (π.q p) → T := fun i => ⟨.inr ⟨i, hm.mp hs⟩, hu.2⟩
      have hf : Function.Injective f := by
        intro i j he
        exact congrArg Subtype.val (Sum.inr.inj (congrArg Subtype.val he))
      simpa using Fintype.card_le_of_injective f hf
    · exact Nat.zero_le _
  · have hb : A.bill hn N u R (.inr c) (π.q p) = 0 := by simp [bill, src, dst, hs]
    rw [hb, add_zero]
    let P (k : Index n h) := A.src hn N R (e k) = u ∨ Worker.packet c.2.2 = u
    have he (k) : A.bill hn N u R (e k) 1 ≤ if P k then 1 else 0 := by
      simp only [bill, hd, if_neg hs, P]
      split_ifs <;> grind
    refine (sum_le_sum (fun k _ => he k)).trans ?_
    rw [sum_boole, ← Fintype.card_subtype]
    have marked : π.marked p := by tauto
    have hu (k : Index n h) : A.src hn N R (e k) = π.sender p (.inl ⟨k, marked⟩) :=
      owner_plan A hn N s _
    let f : {k // P k} → T := fun k =>
      ⟨.inl ⟨k.val, marked⟩, k.2.imp (fun h => (hu _).symm.trans h) id⟩
    apply Fintype.card_le_of_injective f
    intro i j he
    apply Subtype.ext
    have e := Sum.inl.inj (congrArg Subtype.val he)
    exact congrArg (fun x : {_k : Index n h // π.marked p} => x.val) e

theorem site_bound (hb : 128 * ∑ p, (A.plan hn N s).slotsAt h u p ≤ N) :
    let R := A.report hn s
    128 * ∑ e ∈ univ.filter (fun e => A.src hn N R e ≠ A.dst hn N R e ∧
      (A.src hn N R e = u ∨ A.dst hn N R e = u)), A.size R e ≤ N := by
  intro R
  apply le_trans _ hb
  apply Nat.mul_le_mul_left
  rw [sum_filter]
  change (∑ e, A.bill hn N u R e (A.size R e)) ≤ _
  rw [Fintype.sum_sum_type]
  simp only [size]
  rw [← positionPair.sum_comp, Fintype.sum_prod_type, class_sumFromSiteBound, ← sum_add_distrib]
  exact sum_le_sum (fun p _ => A.packet_bill hn N s u p)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

/-! # Assignments of a reported network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Classical
variable {F : Type} [Field F] {n h r d : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d)

def symbolCode (e : Edge n r d h) : A.symbol hn N R e ↪ (Fin (A.size R e) → Bool) :=
  match e with
  | .inl _ => ⟨fun b _ => b, fun _ _ he => congrFun he (0 : Fin 1)⟩
  | .inr c => A.alphabetCode hn N R c

private def coordinates : A.Assignment hn N R ≃
    (Packet n r d → Block n h) × (Packet n r d → Block n h) ×
      ((c : Class r) → A.Alphabet hn N R c) where
  toFun a := (A.rows a false, A.rows a true, fun c => a (.inr c))
  invFun z
    | .inl ((p, i), false) => z.1 p i
    | .inl ((p, i), true) => z.2.1 p i
    | .inr c => z.2.2 c
  left_inv a := by
    funext e
    rcases e with ⟨⟨p, i⟩, b⟩ | c
    · cases b <;> rfl
    · rfl
  right_inv _ := rfl

theorem sum_assignment (f : (Packet n r d → Block n h) → (Packet n r d → Block n h) →
    ((c : Class r) → A.Alphabet hn N R c) → F) :
    (∑ a : A.Assignment hn N R, f (A.rows a false) (A.rows a true) (fun c => a (.inr c))) =
      ∑ x, ∑ y, ∑ z, f x y z := by
  let _ : Fintype (Packet n r d → Block n h) := inferInstance
  let _ : Fintype ((c : Class r) → A.Alphabet hn N R c) := inferInstance
  rw [← (A.coordinates hn N R).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

/-! # Physical links for a reported packet network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

private def pools (r : ℕ) : Worker r ≃ Fin 3 × Fin r where
  toFun
    | .home i => (0, i)
    | .station i => (1, i)
    | .packet i => (2, i)
  invFun v := if v.1 = 0 then .home v.2 else if v.1 = 1 then .station v.2 else .packet v.2
  left_inv w := by cases w <;> rfl
  right_inv v := by obtain ⟨i, j⟩ := v; fin_cases i <;> rfl

/-- Number homes first, then station workers and finally packet workers. -/
def Worker.index (r : ℕ) : Worker r ≃ Fin (3 * r) :=
  (pools r).trans finProdFinEquiv

namespace Expansion

open Classical
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d)

/-- Only links between distinct workers use the communication budget. -/
def budget : Prop :=
  ∀ u : Worker r, 128 * ∑ e ∈ Finset.univ.filter (fun e => A.src hn N R e ≠ A.dst hn N R e ∧
    (A.src hn N R e = u ∨ A.dst hn N R e = u)), A.size R e ≤ N

theorem report_budget (s : Packet n r d → A.I)
    (hb : ∀ u, 128 * ∑ p, (A.plan hn N s).slotsAt h u p ≤ N) :
    A.budget hn N (A.report hn s) := fun u => A.site_bound hn N s u (hb u)

variable (idx : Worker r ≃ Fin (3 * r))

private theorem indexed (hb : A.budget hn N R) (i : Fin (3 * r)) :
    ∑ e ∈ Finset.univ.filter (fun e => idx (A.src hn N R e) ≠ idx (A.dst hn N R e) ∧
      (idx (A.src hn N R e) = i ∨ idx (A.dst hn N R e) = i)), A.size R e ≤ N / 64 := by
  obtain ⟨u, rfl⟩ := idx.surjective i
  have hb' := hb u
  simp only [ne_eq, idx.injective.eq_iff] at hb' ⊢
  omega

abbrev Serial :=
  Links.Numbering (Encoded.left (idx ∘ A.src hn N R) (idx ∘ A.dst hn N R) (A.size R))
    (Encoded.right (idx ∘ A.src hn N R) (idx ∘ A.dst hn N R) (A.size R))

variable (hb : A.budget hn N R) (hN : 64 * (3 * r) ^ 2 ≤ N)
  (g : Worker r → A.Assignment hn N R → F)

/-- The processor table acts on its own input interval. Simultaneous
numbering of the parallel wires is specified by the caller. -/
def processor (serial : A.Serial hn N R idx) : Fin (3 * r) → (Fin (N / 4) → Bool) → F :=
  Encoded.worker (idx ∘ A.src hn N R) (idx ∘ A.dst hn N R) (A.symbol hn N R) (A.size R)
    (A.symbolCode hn N R) (A.indexed hn N R idx hb) hN (g ∘ idx.symm) serial

theorem physical
    (hg : ∀ u x y, (∀ e, A.src hn N R e = u ∨ A.dst hn N R e = u → x e = y e) → g u x = g u y)
    (serial : A.Serial hn N R idx := fun _ _ => (Fintype.equivFin _).symm) :
    (∑ a, ∏ u, g u a) =
      ∑ y, ∏ u, A.processor hn N R idx hb hN g serial u (Links.view u y) := by
  calc
    _ = ∑ a, ∏ i, g (idx.symm i) a := by
      apply Finset.sum_congr rfl
      intro a _
      exact (idx.symm.prod_comp (fun u => g u a)).symm
    _ = _ := by
      apply Encoded.contract (idx ∘ A.src hn N R) (idx ∘ A.dst hn N R) (A.symbol hn N R)
        (A.size R) (A.symbolCode hn N R) (A.indexed hn N R idx hb) hN (g ∘ idx.symm) _ serial
      intro i x y he
      apply hg
      intro e h
      exact he e (h.imp idx.eq_symm_apply.mp idx.eq_symm_apply.mp)

end Expansion
end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Diagonal.Fixing -/
/-!
# Reconnecting processor inputs

Copies at the same input position have the same label. Consequently
all occurrences of a broadcast or physical bit are colocated at a
single worker. Only literal bits may require additional communication.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

abbrev Pin (N l b r : ℕ) := (Fin (3 * r) × Fin l) ⊕ Fin b ⊕ Links.Slot (3 * r) N

namespace Pin

variable {N l b r : ℕ}

def position : Pin N l b r → Fin l ⊕ Fin b ⊕ Fin (N / 4)
  | .inl (_, i) => .inl i
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr i) => .inr (.inr (Links.address i))

def literal (y : Pin N l b r → Bool) (u : Fin (3 * r)) (i : Fin l) := y (.inl (u, i))

def broadcast (y : Pin N l b r → Bool) (i : Fin b) := y (.inr (.inl i))

def link (y : Pin N l b r → Bool) (i : Links.Slot (3 * r) N) := y (.inr (.inr i))

variable (f : Fin l ⊕ Fin b ⊕ Fin (N / 4) → Worker r)

def dst (e : Pin N l b r) : Worker r := f e.position

def src (e : Pin N l b r) : Worker r :=
  match e with
  | .inl (u, _) => (Worker.index r).symm u
  | .inr _ => dst f e

end Pin
end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-! # Summing over copies of the literal bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Pin

open Finset
variable {F : Type} [Field F] {N l b r : ℕ}

/-- Each worker imposes only its own literal, without knowing the
program or wiring information provided to any other processor. -/
def mask (F : Type) [Field F] (u : Worker r) (s : Fin l → Bool) (y : Pin N l b r → Bool) : F :=
  if literal y (Worker.index r u) = s then 1 else 0

theorem mask_local (u : Worker r) (s : Fin l → Bool) (y z : Pin N l b r → Bool)
    (f : Fin l ⊕ Fin b ⊕ Fin (N / 4) → Worker r) (he : ∀ e, src f e = u → y e = z e) :
    mask F u s y = mask F u s z := by
  have h : literal y (Worker.index r u) = literal z (Worker.index r u) :=
    funext (fun i => he (.inl (Worker.index r u, i)) ((Worker.index r).symm_apply_apply u))
  rw [mask, mask, h]

private theorem masks (ξ : Fin (3 * r) → Fin l → Bool) (y : Pin N l b r → Bool) :
    (∏ u, mask F u (ξ (Worker.index r u)) y) = if literal y = ξ then 1 else 0 := by
  by_cases h : literal y = ξ
  · simp [mask, h]
  · rw [if_neg h]
    obtain ⟨u, hu⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ ((Worker.index r).symm u)) ?_
    simp [mask, hu]

private def coordinates (N l b r : ℕ) :
    (Pin N l b r → Bool) ≃ (Fin (3 * r) → Fin l → Bool) × (Fin b → Bool) × (Links.Slot (3 * r) N → Bool) :=
  (Equiv.sumPiEquivProdPi (fun _ => Bool)).trans
    ((Equiv.curry _ _ _).prodCongr (Equiv.sumPiEquivProdPi (fun _ => Bool)))

theorem sum_masks (ξ : Fin (3 * r) → Fin l → Bool)
    (g : (Fin (3 * r) → Fin l → Bool) → (Fin b → Bool) → (Links.Slot (3 * r) N → Bool) → F) :
    (∑ y : Pin N l b r → Bool, (∏ u, mask F u (ξ (Worker.index r u)) y) *
      g (literal y) (broadcast y) (link y)) = ∑ z, ∑ t, g ξ z t := by
  simp only [masks]
  rw [← (coordinates N l b r).symm.sum_comp, Fintype.sum_prod_type]
  change (∑ a, ∑ x : (Fin b → Bool) × (Links.Slot (3 * r) N → Bool),
    (if a = ξ then (1 : F) else 0) * g a x.1 x.2) = _
  rw [sum_comm]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rw [Fintype.sum_prod_type]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Pin
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Diagonal.Replay -/
/-!
# Substitution in a closed network of processors

Each processor sees its own literals, the same broadcast and its
incident link bits. Pad incomplete batches with a fixed input of weight
one before substituting a diagram that realizes a batch exactly.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Machine

abbrev Ports (N l b : ℕ) := Fin l ⊕ Fin b ⊕ Fin (N / 4)
abbrev tape (N l b : ℕ) := word (l + b + N / 4)

def address (N l b : ℕ) : slots (tape N l b) ≃ Ports N l b :=
  Fintype.equivOfCardEq (by simp [tape, Ports, Nat.add_assoc])

variable {N l b R B d : ℕ}

def feed (ξ : Fin l → Bool) (z : Fin b → Bool) (s : Fin (N / 4) → Bool) : Val (tape N l b) :=
  (bits (tape N l b)).symm (Sum.elim ξ (Sum.elim z s) ∘ address N l b)

theorem bits_feed (ξ : Fin l → Bool) (z : Fin b → Bool) (s : Fin (N / 4) → Bool)
    (i : slots (tape N l b)) :
    bits (tape N l b) (feed ξ z s) i = Sum.elim ξ (Sum.elim z s) (address N l b i) :=
  congrFun ((bits _).apply_symm_apply _) i

def padded (x : Val (tape N l b)) (ξ : Fin R → Fin l → Bool) (z : Fin b → Bool)
    (y : Links.Slot R N → Bool) (u : Fin (B * d)) : Val (tape N l b) :=
  if h : u.val < R then feed (ξ ⟨u.val, h⟩) z (Links.view ⟨u.val, h⟩ y) else x

def inputs (x : Val (tape N l b)) (ξ : Fin R → Fin l → Bool) (z : Fin b → Bool)
    (y : Links.Slot R N → Bool) (j : Fin B) : Val (copies (tape N l b) d) :=
  bundle _ d (fun i => padded x ξ z y (finProdFinEquiv (j, i)))

variable {F : Type} [Field F] (U : Val (tape N l b) → Val .unit → F) (ξ : Fin R → Fin l → Bool)

def scalar : F :=
  ∑ z : Fin b → Bool, ∑ y : Links.Slot R N → Bool, ∏ u, U (feed (ξ u) z (Links.view u y)) ()

private theorem product_pad {K : ℕ} (h : R ≤ K) (f : Fin R → F) :
    (∏ u : Fin K, if hp : u.val < R then f ⟨u.val, hp⟩ else 1) = ∏ u, f u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.prod_univ_add]
  simp

/-- Replacing each complete batch preserves the scalar for all literal
settings, including literal settings depending on the replacement diagram. -/
theorem substitute (x : Val (tape N l b))
    (G : Diagram F (copies (tape N l b) d) (copies .unit d))
    (hR : R ≤ B * d) (hx : U x () = 1) (hG : G.eval = power U d) :
    scalar U ξ = ∑ z, ∑ y, ∏ j : Fin B, G.eval (inputs x ξ z y j) (unitCopies d) := by
  unfold scalar
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  let f (u : Fin R) := U (feed (ξ u) z (Links.view u y)) ()
  have he (u : Fin (B * d)) : U (padded x ξ z y u) () =
      if hp : u.val < R then f ⟨u.val, hp⟩ else 1 := by
    unfold padded
    split <;> simp_all [f]
  symm
  rw [hG, ← eq_unitCopies d (bundle .unit d (fun _ => ()))]
  simp_rw [inputs, power_bundle]
  rw [← Fintype.prod_prod_type (fun ji => U (padded x ξ z y (finProdFinEquiv ji)) ()),
    Equiv.prod_comp finProdFinEquiv (fun u => U (padded x ξ z y u) ())]
  simp_rw [he]
  exact product_pad hR f

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Machine
end

/-! # The unit branch in the diagonal computation -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Machine

open Finset Classical
variable {F : Type} [Field F] {N R b : ℕ} {Q : Type} [Fintype Q]

private theorem view_zero (u : Fin R) :
    Links.view u (fun _ : Links.Slot R N => false) = fun _ => false := by
  funext i
  by_cases hi : ∃ s : {s : Links.Slot R N // Links.sees u s.1}, Links.address s.1 = i
  · obtain ⟨s, rfl⟩ := hi
    exact Links.view_address u _ s.val s.2
  · simp [Links.view, Function.extend_apply' _ _ _ hi]

private theorem zero_iff (y : Links.Slot R N → Bool) :
    (∀ u, Links.view u y = fun _ => false) ↔ y = fun _ => false := by
  constructor
  · intro hv
    funext e
    rw [← Links.view_address e.1.1.1 y e (.inl rfl), hv]
  · rintro rfl u
    exact view_zero u

/-- A broadcast code chooses a report or the extra unit. Unused
codes reject. The unit branch pins all physical links. -/
def branch (code : Option Q ↪ (Fin b → Bool)) (run : Q → (Fin (N / 4) → Bool) → F)
    (z : Fin b → Bool) (y : Fin (N / 4) → Bool) : F :=
  Function.extend code (fun q => q.elim (if y = (fun _ => false) then 1 else 0) (fun t => run t y))
    (fun _ => 0) z

theorem branch_sum (hR : 0 < R) (code : Option Q ↪ (Fin b → Bool))
    (run : Fin R → Q → (Fin (N / 4) → Bool) → F) :
    (∑ z, ∑ y, ∏ u, branch code (run u) z (Links.view u y)) =
      1 + ∑ q, ∑ y, ∏ u, run u q (Links.view u y) := by
  rw [← sum_subset (subset_univ (univ.map code)), sum_map]
  · simp only [branch, code.injective.extend_apply]
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, prod_ite_zero, mem_univ, forall_const,
      prod_const_one, zero_iff, sum_ite_eq', ite_true]
  · intro z _ h
    have hz : ¬∃ q, code q = z := by
      rintro ⟨q, rfl⟩
      exact h (mem_map.mpr ⟨q, mem_univ q, rfl⟩)
    apply sum_eq_zero
    intro y _
    apply prod_eq_zero (mem_univ (⟨0, hR⟩ : Fin R))
    exact Function.extend_apply' _ _ _ hz

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Machine
end

/-! # Independent restrictions on classes of variables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Finset Classical

variable {P C I F : Type} [Fintype P] [Fintype C] [Fintype I] [Field F]
  [DecidableEq P] [DecidableEq C] [DecidableEq I]

omit [Fintype C] [Fintype I] [DecidableEq P] in
theorem count_in_class (key : P → C) (s : P → I) (c : C) (i : I) :
    multiplicity (fun p : {p // key p = c} => s p.1) i =
      multiplicity (fun p => (key p, s p)) (c, i) := by
  refine Fintype.card_congr ?_
  exact (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun p => s p = i)).trans
    (Equiv.subtypeEquivRight (fun _ => by simp))

omit [DecidableEq P] in
theorem prod_class (key : P → C) (w : P → F) :
    ∏ c, ∏ p : {p // key p = c}, w p.val = ∏ p, w p := by
  let e := Equiv.sigmaFiberEquiv key
  rw [← e.prod_comp, Fintype.prod_sigma]
  rfl

private theorem sum_condition {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] [Fintype {x // p x}] (w : A → F) :
    ∑ a : {a // p a}, w a.1 = ∑ a, if p a then w a else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) _).symm

omit [DecidableEq I] in
/-- An independent constraint on each class can be tested on the
corresponding restriction of a single global assignment. -/
theorem sum_classes (key : P → C) (p : (c : C) → ({u // key u = c} → I) → Prop)
    [∀ c, DecidablePred (p c)] [∀ c, Fintype {s // p c s}] (w : P → I → F) :
    (∏ c, ∑ s : {s // p c s}, ∏ i : {u // key u = c}, w i.1 (s.1 i)) =
      ∑ s : P → I, if ∀ c, p c (fun i => s i.val) then ∏ i, w i (s i) else 0 := by
  let e := ((Equiv.sigmaFiberEquiv key).symm.arrowCongr (Equiv.refl I)).trans
    (Equiv.piCurry (fun _ _ => I))
  have h (c : C) :
      (∑ s : {s // p c s}, ∏ i : {u // key u = c}, w i.1 (s.1 i)) =
        ∑ s, if p c s then ∏ i : {u // key u = c}, w i.1 (s i) else 0 :=
    sum_condition (p c) (fun s => ∏ i, w i.1 (s i))
  simp_rw [h]
  rw [Fintype.prod_sum, ← e.sum_comp]
  apply sum_congr rfl
  intro s _
  change (∏ c, if p c (fun i => s i.val) then
    ∏ i : {u // key u = c}, w i.1 (s i.val) else 0) = _
  rw [prod_ite_zero, prod_class key (fun i => w i (s i))]
  simp only [mem_univ, forall_const]

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-!
# Evaluation on padded slot assignments

Unoccupied positions are pinned on the station side. On the junction
side equality in the sum over all selectors forces the same padding.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Finset
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h)

abbrev Slots (B : ℕ) := Packet n r (B * L.d) → Block n h

def pos (j : Fin B) (e : G.End) : Position n r (B * L.d) h :=
  let s := L.assign e
  ((s.1.1, finProdFinEquiv (j, s.1.2)), s.2)

def read (u : L.Slots B) (j : Fin B) (e : G.End) := u (L.pos j e).1 (L.pos j e).2

theorem read_load (u : Fin B → G.End → Bool) : L.read (L.batchLoad u) = u := by
  funext j e
  simp only [read, pos, batchLoad, Equiv.symm_apply_apply]
  exact L.load_assign _ _

def pin (u : L.Slots B) (s : Position n r (B * L.d) h) : F :=
  if u s.1 s.2 = false ∨ ∃ (j : Fin B) (e : G.End), L.pos j e = s then 1 else 0

private theorem unoccupied (v : Fin B → G.End → Bool) (s : Position n r (B * L.d) h)
    (hs : ¬ ∃ (j : Fin B) (e : G.End), L.pos j e = s) : L.batchLoad v s.1 s.2 = false := by
  unfold batchLoad load
  apply Function.extend_apply'
  rintro ⟨e, he⟩
  apply hs
  refine ⟨(finProdFinEquiv.symm s.1.2).1, e, ?_⟩
  simp only [pos, he, Prod.mk.eta, Equiv.apply_symm_apply]

theorem pin_load (v : Fin B → G.End → Bool) (s : Position n r (B * L.d) h) :
    L.pin (L.batchLoad v) s = 1 := by
  unfold pin
  by_cases he : ∃ (j : Fin B) (e : G.End), L.pos j e = s
  · exact if_pos (.inr he)
  · exact if_pos (.inl (L.unoccupied v s he))

private theorem restore (u : L.Slots B) (hpin : ∏ s, L.pin u s ≠ 0) :
    L.batchLoad (L.read u) = u := by
  funext p i
  let s := (p, i)
  change L.batchLoad (L.read u) s.1 s.2 = u s.1 s.2
  by_cases he : ∃ (j : Fin B) (e : G.End), L.pos j e = s
  · obtain ⟨j, e, he⟩ := he
    rw [← he]
    exact congrFun (congrFun (L.read_load (L.read u)) j) e
  · have hp := prod_ne_zero_iff.mp hpin s (mem_univ _)
    rw [L.unoccupied _ _ he]
    by_contra hh
    exact hp (if_neg (not_or.mpr ⟨Ne.symm hh, he⟩))

def ground (x : Fin B → Val a) (y : Fin B → Val b) (u v : L.Slots B) : F :=
  (∏ j, ∏ q : G.V, G.normalized.vertex (x j) (y j) (L.read u j) (.inl q)) *
  (∏ j, ∏ q : G.Joint, G.normalized.vertex (x j) (y j) (L.read v j) (.inr q)) *
    ∏ s, L.pin u s

theorem ground_sum (x : Fin B → Val a) (y : Fin B → Val b) :
    ∑ u : L.Slots B, L.ground x y u u = ∏ j, G.eval (x j) (y j) := by
  let e : (Fin B → G.End → Bool) ↪ L.Slots B := ⟨L.batchLoad, L.batchLoad_injective⟩
  rw [← sum_subset (subset_univ (univ.map e)), sum_map]
  · change (∑ u, L.ground x y (L.batchLoad u) (L.batchLoad u)) = _
    simp only [ground, read_load, pin_load, prod_const_one, mul_one, ← prod_mul_distrib]
    have he (j : Fin B) : G.eval (x j) (y j) = ∑ s : G.End → Bool,
        (∏ q : G.V, G.normalized.vertex (x j) (y j) s (.inl q)) *
        (∏ q : G.Joint, G.normalized.vertex (x j) (y j) s (.inr q)) := by
      rw [← G.eval_normalized]
      unfold Diagram.eval
      apply sum_congr
      · ext; simp
      · exact fun _ _ => Fintype.prod_sum_type _
    simp_rw [he]
    rw [Fintype.prod_sum]
  · intro u _ hu
    have hpin : ∏ s, L.pin u s = 0 := by
      by_contra hn
      exact hu (mem_map.mpr ⟨_, mem_univ _, L.restore u hn⟩)
    simp only [ground, hpin, mul_zero]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

/-!
# Independent selector alphabets after fixing the public report

Every assignment occurs with multiplicity one. In particular,
reports for which a class has no possible selector contribute zero.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Finset Classical
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d)

def classFactor (x y : Packet n r d → Block n h) (c : Class r)
    (z : A.Alphabet hn N R c) : F :=
  ∏ p, A.value (z.1.val p) R.1 (x p.val) (y p.val) (A.shared N R c) (z.2 p)

theorem class_sum (x y : Packet n r d → Block n h) (c : Class r) :
    ∑ z, A.classFactor hn N R x y c z =
      ∑ s : A.Selectors hn R c, ∏ p, A.weight (s.val p) (x p.val) (y p.val) := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro s _
  exact A.sum_wires _ _ _ _ _

theorem counts_match (s : Packet n r d → A.I) :
    (∀ c z, multiplicity (fun p : A.Members hn R c => s p.1) z = (R.2 (c, z)).val) ↔
      ∀ c, R.2 c = A.counts hn s R.1 c := by
  constructor
  · rintro h ⟨c, z⟩
    apply Fin.ext
    exact (h c z).symm.trans (count_in_class (packetClass hn R.1) s c z)
  · intro h c z
    rw [h (c, z)]
    exact count_in_class _ s c z

def valid : Prop := R.1 = first hn (fun j => A.total R (fun _ t => A.cross t j))

theorem report_sum (x y : Packet n r d → Block n h) :
    (if A.valid hn R then ∏ c, ∑ z, A.classFactor hn N R x y c z else 0) =
      ∑ s, if R = A.report hn s then ∏ p, A.weight (s p) (x p) (y p) else 0 := by
  have eq (s) : A.checks hn R s ↔ A.valid hn R ∧ ∀ c, R.2 c = A.counts hn s R.1 c := Iff.rfl
  simp_rw [← checks_iff, eq]
  by_cases hv : A.valid hn R
  · rw [if_pos hv]
    simp only [hv, true_and]
    simp_rw [class_sum]
    have he := sum_classes (packetClass hn R.1)
      (fun c s => ∀ z, multiplicity s z = (R.2 (c, z)).val)
      (fun p t => A.weight t (x p) (y p))
    simp only [← A.counts_match hn R]
    exact he
  · rw [if_neg hv]
    simp only [hv, false_and, ite_false, sum_const_zero]

theorem partitioned (x y : Packet n r d → Block n h) :
    (∑ R, if A.valid hn R then ∏ c, ∑ z, A.classFactor hn N R x y c z else 0) =
      if x = y then 1 else 0 := by
  simp_rw [A.report_sum hn N]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, A.full_product]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

/-!
# Local factors of a reported contraction

Light classes contribute one factor at each home. For a heavy class
the packet worker alone evaluates the entire packet weight. If two
homes coincide their factors are multiplied at the same worker.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Finset Spectral
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)

def piece (s : A.I) (i : Fin n) (x y : Block n h) (b : Bool) :
    (l : Bool) → (Fin (A.width s i l) → Bool) → F
  | true, z => A.side s i b x y z
  | false, _ => if b then 1 else A.weight s x y

private theorem prod_piece (s : A.I) (i : Fin n) (x y : Block n h)
    (l : Bool) (z : Fin (A.width s i l) → Bool) :
    (∏ b, A.piece s i x y b l z) = A.value s i x y l z := by
  cases l <;> simp [piece, value, mul_comm]

theorem piece_local (s : A.I) (i : Fin n) (x x' y y' : Block n h)
    (b l : Bool) (z : Fin (A.width s i l) → Bool)
    (hx : ∀ p, (l = true → p.1 i = b) → x p = x' p)
    (hy : ∀ p, (l = true → p.1 i ≠ b) → y p = y' p) :
    A.piece s i x y b l z = A.piece s i x' y' b l z := by
  cases l
  · have : x = x' := funext (fun p => hx p (by simp))
    have : y = y' := funext (fun p => hy p (by simp))
    subst x'
    subst y'
    rfl
  · exact A.depends s i b x x' y y' z (fun p h => hx p (fun _ => h))
      (fun p h => hy p (fun _ => h))

variable (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d)

def worker (c : Class r) (b : Bool) :=
  if b then A.dst hn N R (.inr c) else A.src hn N R (.inr c)

theorem row_dst (c : Class r) (p : A.Members hn R c)
    (i : Cube n × Fin h) (v b : Bool) (hi : A.shared N R c = true →
      (if v then !(i.1 R.1) else i.1 R.1) = b) :
    A.dst hn N R (.inl ((p.val, i), v)) = A.worker hn N R c b := by
  simp only [worker, dst, src, p.property]
  by_cases hl : A.shared N R c = true
  · have hg : c.1 ∉ A.reportGroups N R ∧ c.2.1 ∉ A.reportGroups N R :=
      of_decide_eq_true hl
    have he : endpoint (p.val, i) v R.1 = group p.val.1 R.1 b := by
      rw [← hi hl]
      cases v <;> simp [endpoint, corner, group, Cube.flip]
    have h₀ : group p.val.1 R.1 false = c.1 := congrArg Prod.fst p.property
    have h₁ : group p.val.1 R.1 true = c.2.1 := congrArg (fun c => c.2.1) p.property
    cases b <;> simp [hl, owner, he, h₀, h₁, hg]
  · simp [hl]

variable {hn N R}

def half (a : A.Assignment hn N R) (c : Class r) (b : Bool) :=
  let z := a (.inr c)
  ∏ p, A.piece (z.1.val p) R.1 (A.rows a false p.val) (A.rows a true p.val) b
    (A.shared N R c) (z.2 p)

/-- Product of the packet factors assigned to this worker. -/
def factor (a : A.Assignment hn N R) (u : Worker r) :=
  ∏ c, ∏ b, if A.worker hn N R c b = u then A.half a c b else 1

theorem prod_factor (a : A.Assignment hn N R) :
    (∏ u, A.factor a u) =
      ∏ c, A.classFactor hn N R (A.rows a false) (A.rows a true) c (a (.inr c)) := by
  unfold factor
  rw [prod_comm]
  apply prod_congr rfl
  intro c _
  rw [prod_comm]
  simp only [prod_ite_eq, mem_univ, ite_true, half, classFactor]
  rw [prod_comm]
  exact prod_congr rfl fun p _ => A.prod_piece _ _ _ _ _ _

theorem factor_local (a a' : A.Assignment hn N R) (u : Worker r)
    (ha : ∀ e, A.src hn N R e = u ∨ A.dst hn N R e = u → a e = a' e) :
    A.factor a u = A.factor a' u := by
  unfold factor
  apply prod_congr rfl
  intro c _
  apply prod_congr rfl
  intro b _
  by_cases he : A.worker hn N R c b = u
  · simp only [if_pos he, half]
    have hz : a (.inr c) = a' (.inr c) := ha _ (by
      cases b
      · exact .inl he
      · exact .inr he)
    rw [hz]
    apply prod_congr rfl
    intro p _
    apply A.piece_local
    · intro i hi
      exact ha _ (.inr ((A.row_dst hn N R c p i false b hi).trans he))
    · intro i hi
      have hj : A.shared N R c = true → (!(i.1 R.1)) = b := by
        intro hl
        exact (show ∀ x y : Bool, x ≠ y → (!x) = y by decide) _ _ (hi hl)
      exact ha _ (.inr ((A.row_dst hn N R c p i true b hj).trans he))
  · simp [he]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

/-! # Assigning original station weights and padding pins to workers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
open Finset Classical

variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h)

private abbrev Atom (B : ℕ) := (Fin B × G.normalized.V) ⊕ Position n r (B * L.d) h

private def loc : L.Atom B → Label n r
  | .inl q => L.color q.2
  | .inr p => Expansion.endpoint p false

private def atom (x : Fin B → Val a) (y : Fin B → Val b) (s t : L.Slots B) : L.Atom B → F
  | .inl (j, .inl v) => G.normalized.vertex (x j) (y j) (L.read s j) (.inl v)
  | .inl (j, .inr v) => G.normalized.vertex (x j) (y j) (L.read t j) (.inr v)
  | .inr p => L.pin s p

private theorem atom_prod (x : Fin B → Val a) (y : Fin B → Val b) (s t : L.Slots B) :
    ∏ v, L.atom x y s t v = L.ground x y s t := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  have H (j : Fin B) :
      (∏ v, L.atom x y s t (.inl (j, v))) =
        (∏ v : G.V, G.normalized.vertex (x j) (y j) (L.read s j) (.inl v)) *
        (∏ v : G.Joint, G.normalized.vertex (x j) (y j) (L.read t j) (.inr v)) :=
    Fintype.prod_sum_type _
  simp_rw [H, prod_mul_distrib]
  rfl

theorem endpoint_false (j : Fin B) (e : G.End) :
    Expansion.endpoint (L.pos j e) false = L.color (.inl (G.station e)) :=
  congrArg Prod.fst (L.follows e)

theorem endpoint_true (j : Fin B) (e : G.End) :
    Expansion.endpoint (L.pos j e) true = L.color (.inr (G.junction e)) :=
  congrArg Prod.snd (L.follows e)

variable (A : Expansion F n h) {hn : 2 ≤ n} {N : ℕ} {R : A.Report r (B * L.d)}

def base (x : Fin B → Val a) (y : Fin B → Val b) (s : A.Assignment hn N R) (u : Worker r) : F :=
  ∏ q : L.Atom B, if A.owner hn N R (L.loc q) = u then
    L.atom x y (A.rows s false) (A.rows s true) q else 1

theorem prod_base (x : Fin B → Val a) (y : Fin B → Val b) (s : A.Assignment hn N R) :
    ∏ u, L.base A x y s u = L.ground x y (A.rows s false) (A.rows s true) := by
  unfold base
  rw [prod_comm]
  simpa only [prod_ite_eq, mem_univ, ite_true] using L.atom_prod x y (A.rows s false) (A.rows s true)

theorem base_local {x x' : Fin B → Val a} {y y' : Fin B → Val b}
    {s t : A.Assignment hn N R} (u : Worker r)
    (hx : ∀ j i, A.owner hn N R (L.color (.inr (.inl i))) = u → bits a (x j) i = bits a (x' j) i)
    (hy : ∀ j i, A.owner hn N R (L.color (.inr (.inr (.inl i)))) = u →
      bits b (y j) i = bits b (y' j) i)
    (he : ∀ e, A.src hn N R e = u → s e = t e) :
    L.base A x y s u = L.base A x' y' t u := by
  apply prod_congr rfl
  intro q _
  split_ifs with hq
  · rcases q with ⟨j, v|v⟩|p
    · apply G.station_local
      intro e h
      apply he (.inl (L.pos j e, false))
      simpa only [loc, Expansion.src, endpoint_false, h] using hq
    · apply G.junction_local
      · intro i hi
        exact hx j i (by rw [hi]; exact hq)
      · intro i hi
        exact hy j i (by rw [hi]; exact hq)
      · intro e h
        apply he (.inl (L.pos j e, true))
        simpa only [loc, Expansion.src, endpoint_true, h] using hq
    · have hp : A.rows s false p.1 p.2 = A.rows t false p.1 p.2 := he (.inl (p, false)) hq
      simp only [atom, pin, hp]
  · rfl

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

/-!
# A distributed contraction on the virtual links

For a fixed report all communication is along a fixed graph. The
local factors depend only on their incident symbols and exterior bits.
Any additional filter accepting every honest report preserves the sum.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Finset Classical

variable {F : Type} [Field F] {n h d r : ℕ}

namespace Expansion
variable (A : Expansion F n h) (hn : 2 ≤ n) (N : ℕ)

abbrev Accepted (ok : A.Report r d → Prop) := {R // A.valid hn R ∧ ok R}

theorem partitioned_filter (ok : A.Report r d → Prop)
    (ho : ∀ s, ok (A.report hn s)) (x y : Packet n r d → Block n h) :
    (∑ R : A.Accepted hn ok, ∏ c, ∑ z, A.classFactor hn N R.1 x y c z) =
      if x = y then 1 else 0 := by
  let f (R : A.Report r d) := ∏ c, ∑ z, A.classFactor hn N R x y c z
  have he (R : A.Report r d) (hv : A.valid hn R) (hbad : ¬ok R) : f R = 0 := by
    have h := A.report_sum hn N R x y
    rw [if_pos hv] at h
    refine h.trans (sum_eq_zero ?_)
    intro s _
    have he : R ≠ A.report hn s := fun hs => hbad (hs.symm ▸ ho s)
    exact if_neg he
  have hi := sum_subtype (F := inferInstanceAs (Fintype (A.Accepted hn ok))) (univ.filter (fun R => A.valid hn R ∧ ok R))
    (p := fun R => A.valid hn R ∧ ok R) (by simp) f
  change (∑ R : A.Accepted hn ok, f R.1) = _
  rw [← hi, sum_filter, ← A.partitioned hn N]
  apply sum_congr rfl
  intro R _
  change (if A.valid hn R ∧ ok R then f R else 0) = if A.valid hn R then f R else 0
  by_cases hv : A.valid hn R
  · by_cases hg : ok R
    · simp [hv, hg]
    · simp [hv, hg, he R hv hg]
  · simp [hv]

end Expansion

namespace Layout

variable {a b : Wire} {G : Diagram F a b} {B : ℕ} (L : Layout G n r h)
  (A : Expansion F n h) {hn : 2 ≤ n} {N : ℕ} {R : A.Report r (B * L.d)}

def localWeight (x : Fin B → Val a) (y : Fin B → Val b) (u : Worker r)
    (s : A.Assignment hn N R) : F := L.base A x y s u * A.factor s u

theorem localWeight_depends {x x' : Fin B → Val a} {y y' : Fin B → Val b}
    (u : Worker r) (s t : A.Assignment hn N R)
    (hx : ∀ j i, A.owner hn N R (L.color (.inr (.inl i))) = u → bits a (x j) i = bits a (x' j) i)
    (hy : ∀ j i, A.owner hn N R (L.color (.inr (.inr (.inl i)))) = u →
      bits b (y j) i = bits b (y' j) i)
    (he : ∀ e, A.src hn N R e = u ∨ A.dst hn N R e = u → s e = t e) :
    L.localWeight A x y u s = L.localWeight A x' y' u t :=
  congrArg₂ (· * ·) (L.base_local A u hx hy (fun e h => he e (.inl h))) (A.factor_local s t u he)

private theorem localWeight_sum (x : Fin B → Val a) (y : Fin B → Val b) :
    (∑ s : A.Assignment hn N R, ∏ u, L.localWeight A x y u s) =
      ∑ v, ∑ w, L.ground x y v w * ∏ c, ∑ z, A.classFactor hn N R v w c z := by
  simp only [localWeight, prod_mul_distrib, prod_base, Expansion.prod_factor]
  rw [A.sum_assignment hn N R
    (fun v w z => L.ground x y v w * ∏ c, A.classFactor hn N R v w c (z c))]
  simp only [← mul_sum, ← Fintype.prod_sum]

/-- The public information is summed once, including any reports with
impossible histograms. Those reports have no symbol assignments. -/
theorem virtual (hn : 2 ≤ n) (N : ℕ) (ok : A.Report r (B * L.d) → Prop)
    (ho : ∀ s, ok (A.report hn s)) (x : Fin B → Val a) (y : Fin B → Val b) :
    (∏ j, G.eval (x j) (y j)) =
      ∑ R : A.Accepted hn ok, ∑ s : A.Assignment hn N R.1, ∏ u, L.localWeight A x y u s := by
  rw [← L.ground_sum]
  simp_rw [localWeight_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  simp only [← mul_sum, A.partitioned_filter hn N ok ho, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true]

end Layout
end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-!
# Additional links for literal pins and exterior values

A reported contraction uses at most half of each worker's virtual
bandwidth. The other half can carry arbitrary additional bits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Classical Finset
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d) (idx : Worker r ≃ Fin (3 * r))
  (hb : A.budget hn N R) (hN : 64 * (3 * r) ^ 2 ≤ N) {T : Type} [Fintype T]
  (s t : T → Worker r)

def extraSrc := idx ∘ Sum.elim s (A.src hn N R)
def extraDst := idx ∘ Sum.elim t (A.dst hn N R)
def extraSize := Sum.elim (fun _ : T => 1) (A.size R)
abbrev ExtraSymbol := Sum.elim (fun _ : T => Bool) (A.symbol hn N R)

instance extraFintype : (e : T ⊕ Edge n r d h) → Fintype (A.ExtraSymbol hn N R e)
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr e => inferInstanceAs (Fintype (A.symbol hn N R e))

def extraCode (e : T ⊕ Edge n r d h) : A.ExtraSymbol hn N R e ↪ (Fin (A.extraSize R e) → Bool) :=
  match e with
  | .inl _ => ⟨fun b _ => b, fun _ _ he => congrFun he (0 : Fin 1)⟩
  | .inr e => A.symbolCode hn N R e

variable (ht : ∀ u, 128 * Fintype.card {e // s e ≠ t e ∧ (s e = u ∨ t e = u)} ≤ N)

include hb ht in
theorem extra_bound (i : Fin (3 * r)) :
    ∑ e ∈ univ.filter (fun e => A.extraSrc hn N R idx s e ≠ A.extraDst hn N R idx t e ∧
      (A.extraSrc hn N R idx s e = i ∨ A.extraDst hn N R idx t e = i)), A.extraSize R e ≤ N / 64 := by
  obtain ⟨u, rfl⟩ := idx.surjective i
  have hb' := hb u
  have ht' := ht u
  rw [sum_filter, Fintype.sum_sum_type]
  simp only [extraSrc, extraDst, extraSize, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    ne_eq, idx.injective.eq_iff, sum_boole, Nat.cast_id]
  simp only [ne_eq, sum_filter, Fintype.card_subtype] at hb' ht'
  omega

abbrev ExtraSerial :=
  Links.Numbering (Encoded.left (A.extraSrc hn N R idx s) (A.extraDst hn N R idx t) (A.extraSize R))
    (Encoded.right (A.extraSrc hn N R idx s) (A.extraDst hn N R idx t) (A.extraSize R))

variable [DecidableEq T] (g : Worker r → (T → Bool) → A.Assignment hn N R → F)

private def joint (i : Fin (3 * r)) (x : (e : T ⊕ Edge n r d h) → A.ExtraSymbol hn N R e) : F :=
  g (idx.symm i) (fun e => x (.inl e)) (fun e => x (.inr e))

def extraProcessor (serial : A.ExtraSerial hn N R idx s t) : Fin (3 * r) → (Fin (N / 4) → Bool) → F :=
  Encoded.worker (A.extraSrc hn N R idx s) (A.extraDst hn N R idx t) (A.ExtraSymbol hn N R)
    (A.extraSize R) (A.extraCode hn N R) (A.extra_bound hn N R idx hb s t ht) hN
    (A.joint hn N R idx g) serial

theorem extraProcessor_congr {g g' : Worker r → (T → Bool) → A.Assignment hn N R → F}
    (serial : A.ExtraSerial hn N R idx s t) (u : Fin (3 * r)) (he : g (idx.symm u) = g' (idx.symm u)) :
    A.extraProcessor hn N R idx hb hN s t ht g serial u =
      A.extraProcessor hn N R idx hb hN s t ht g' serial u := by
  funext v
  simp only [extraProcessor, Encoded.worker, Links.worker, Links.site, Links.tally,
    Encoded.bitSite, Encoded.localize, joint, he]

theorem physical_extra
    (hg : ∀ u y y' a a', (∀ e, s e = u ∨ t e = u → y e = y' e) →
      (∀ e, A.src hn N R e = u ∨ A.dst hn N R e = u → a e = a' e) → g u y a = g u y' a')
    (serial : A.ExtraSerial hn N R idx s t := fun _ _ => (Fintype.equivFin _).symm) :
    (∑ y, ∑ a, ∏ u, g u y a) =
      ∑ z, ∏ i, A.extraProcessor hn N R idx hb hN s t ht g serial i (Links.view i z) := by
  calc
    _ = ∑ x, ∏ i, A.joint hn N R idx g i x := by
      let e := Equiv.sumPiEquivProdPi (A.ExtraSymbol (T := T) hn N R)
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro a _
      exact (idx.symm.prod_comp (fun u => g u y a)).symm
    _ = _ := by
      apply Encoded.contract (A.extraSrc hn N R idx s) (A.extraDst hn N R idx t)
        (A.ExtraSymbol hn N R) (A.extraSize R) (A.extraCode hn N R)
        (A.extra_bound hn N R idx hb s t ht) hN (A.joint hn N R idx g) _ serial
      intro i x y he
      apply hg
      · intro e h
        exact he (.inl e) (h.imp idx.eq_symm_apply.mp idx.eq_symm_apply.mp)
      · intro e h
        exact he (.inr e) (h.imp idx.eq_symm_apply.mp idx.eq_symm_apply.mp)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

/-! # Every processor sees shared bits at the same tape position -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Pin

open Machine
variable {N l b r B d : ℕ} (pad : Val (tape N l b))

def input (y : Pin N l b r → Bool) (j : Fin B) : Val (copies (tape N l b) d) :=
  inputs pad (literal y) (broadcast y) (link y) j

private theorem view_local {R : ℕ} (x y : Links.Slot R N → Bool) (u : Fin R)
    (i : Fin (N / 4)) (he : ∀ e, Links.address e = i → x e = y e) :
    Links.view u x i = Links.view u y i := by
  by_cases h : ∃ s : {s : Links.Slot R N // Links.sees u s.1}, Links.address s.1 = i
  · obtain ⟨s, rfl⟩ := h
    rw [Links.view_address _ _ _ s.2, Links.view_address _ _ _ s.2]
    exact he s.1 rfl
  · simp [Links.view, Function.extend_apply' _ _ _ h]

/-- The old literals, broadcasts, and links are visible wherever the same
position is requested, including when the last batch uses padding. -/
theorem input_local (x y : Pin N l b r → Bool) (j : Fin B)
    (i : slots (copies (tape N l b) d))
    (he : ∀ e, position e = address N l b (port (tape N l b) d i).2 → x e = y e) :
    bits (copies (tape N l b) d) (input pad x j) i = bits (copies (tape N l b) d) (input pad y j) i := by
  rw [input, input, inputs, inputs, bits_bundle, bits_bundle]
  unfold padded
  split
  · rw [bits_feed, bits_feed]
    generalize address N l b (port (tape N l b) d i).2 = t at he ⊢
    rcases t with k|k|k
    · exact he (.inl (_, k)) rfl
    · exact he (.inr (.inl k)) rfl
    · apply view_local
      exact fun e h => he (.inr (.inr e)) (congrArg (fun s => (.inr (.inr s) : Ports N l b)) h)
  · rfl

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Pin
end

/-!
# Distributing a substituted block

The processor count is fixed before the number of copies in a batch
is known. Extra copies may be fed an accepting constant input.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Classical Machine
variable {F : Type} [Field F] {N l b n h d B r : ℕ}

abbrev MachineDiagram (F : Type) (N l b d : ℕ) :=
  Diagram F (copies (tape N l b) d) (copies .unit d)

structure Scheme (A : Expansion F n h) (hn : 2 ≤ n) (G : MachineDiagram F N l b d) (r B : ℕ) where
  links : 64 * (3 * r) ^ 2 ≤ N
  layout : Layout G n r h
  colors : Ports N l b → Label n r
  exterior : ∀ i, layout.color (.inr (.inl i)) = colors (address N l b (port (tape N l b) d i).2)
  packets : ∀ s : Packet n r (B * layout.d) → A.I, A.budget hn N (A.report hn s)
  pins : ∀ (R : A.Report r (B * layout.d)) (u : Worker r),
    let f := A.owner hn N R ∘ colors
    128 * Fintype.card {e : Pin N l b r // Pin.src f e ≠ Pin.dst f e ∧
      (Pin.src f e = u ∨ Pin.dst f e = u)} ≤ N

namespace Scheme

variable {A : Expansion F n h} {hn : 2 ≤ n} {G : MachineDiagram F N l b d}
  (S : Scheme A hn G r B)

abbrev Report := A.Accepted (r := r) (d := B * S.layout.d) hn (A.budget hn N)

def toSite (R : S.Report) := A.owner hn N R.1 ∘ S.colors

abbrev Serial (R : S.Report) :=
  A.ExtraSerial hn N R.1 (Worker.index r) (Pin.src (S.toSite R)) (Pin.dst (S.toSite R))

variable (pad : Val (tape N l b)) (R : S.Report)

/-- The supplied literal at a site is used only there. Other literal
bits are transmitted as part of the virtual assignment. -/
def joint (ξ : Fin l → Bool) (u : Worker r) (y : Pin N l b r → Bool)
    (z : A.Assignment hn N R.1) : F :=
  Pin.mask F u ξ y * S.layout.localWeight A (Pin.input pad y) (fun _ => unitCopies d) u z

theorem joint_local (ξ : Fin l → Bool) (u : Worker r) (y y' : Pin N l b r → Bool)
    (s t : A.Assignment hn N R.1)
    (hy : ∀ e, Pin.src (S.toSite R) e = u ∨ Pin.dst (S.toSite R) e = u → y e = y' e)
    (hs : ∀ e, A.src hn N R.1 e = u ∨ A.dst hn N R.1 e = u → s e = t e) :
    S.joint pad R ξ u y s = S.joint pad R ξ u y' t := by
  unfold joint
  apply congrArg₂ (· * ·) (Pin.mask_local u ξ y y' _ (fun e h => hy e (.inl h)))
  apply S.layout.localWeight_depends A u s t _ (fun _ _ _ => rfl) hs
  intro j i hi
  apply Pin.input_local
  intro e he
  apply hy e
  right
  unfold Pin.dst toSite Function.comp
  rw [he, ← S.exterior]
  exact hi

def simulate (serial : S.Serial R) (u : Fin (3 * r)) (ξ : Fin l → Bool) (bits : Fin (N / 4) → Bool) : F :=
  A.extraProcessor hn N R.1 (Worker.index r) R.2.2 S.links
    (Pin.src (S.toSite R)) (Pin.dst (S.toSite R)) (S.pins R.1) (S.joint pad R ξ) serial u bits

end Scheme
end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-!
# Scalar equality for the physical simulation

The literal strings may depend on the entire replacement graph.
At run time each processor sees only its own string.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Scheme

open Finset Classical Machine
variable {F : Type} [Field F] {N l b n h d B r : ℕ} {A : Expansion F n h}
  {hn : 2 ≤ n} {G : MachineDiagram F N l b d} (S : Scheme A hn G r B)
  (pad : Val (tape N l b)) (ξ : Fin (3 * r) → Fin l → Bool)

private theorem route (R : S.Report) (serial : S.Serial R) :
    (∑ y, ∑ a : A.Assignment hn N R.1, ∏ u, S.joint pad R (ξ (Worker.index r u)) u y a) =
      ∑ t, ∏ i, S.simulate pad R serial i (ξ i) (Links.view i t) := by
  let g := fun u => S.joint pad R (ξ (Worker.index r u)) u
  have he := A.physical_extra hn N R.1 (Worker.index r) R.2.2 S.links
    (Pin.src (S.toSite R)) (Pin.dst (S.toSite R)) (S.pins R.1) g
    (fun u => S.joint_local pad R _ u) serial
  refine he.trans (sum_congr rfl (fun t _ => prod_congr rfl (fun i _ => ?_)))
  unfold simulate
  apply congrFun
  apply A.extraProcessor_congr
  simp only [g, Equiv.apply_symm_apply]

private theorem unpinned (serial : (R : S.Report) → S.Serial R) :
    (∑ z, ∑ y, ∏ j : Fin B, G.eval (inputs pad ξ z y j) (unitCopies d)) =
      ∑ R, ∑ t, ∏ i, S.simulate pad R (serial R) i (ξ i) (Links.view i t) := by
  rw [← Pin.sum_masks ξ (fun s z y => ∏ j : Fin B, G.eval (inputs pad s z y j) (unitCopies d))]
  have he (y : Pin N l b r → Bool) :=
    S.layout.virtual A hn N (A.budget hn N) S.packets (Pin.input pad y) (fun _ => unitCopies d)
  simp only [Pin.input] at he
  simp_rw [he, mul_sum, ← prod_mul_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  exact S.route pad ξ R (serial R)

/-- All sums in the simulation are over assignments with multiplicity
one. The width of a physical processor's view is only `N / 4`. -/
theorem replay (U : Val (tape N l b) → Val .unit → F) (serial : (R : S.Report) → S.Serial R)
    (hR : 3 * r ≤ B * d) (hx : U pad () = 1) (hG : G.eval = power U d) :
    scalar U ξ = ∑ R, ∑ t, ∏ i, S.simulate pad R (serial R) i (ξ i) (Links.view i t) :=
  (substitute U ξ pad G hR hx hG).trans (S.unpinned pad ξ serial)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Scheme
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Diagonal.Broadcast -/
section
/-! # Choosing processor, batch, and broadcast lengths -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Filter

/-- Simultaneous bounds for the cube layout, packet budget, and processor tape. -/
structure Scales (C k h I N r l b d D B : ℕ) : Prop where
  pos : 0 < r
  labels : r ^ k ≤ l
  tape : l + b + N / 4 ≤ N
  literal : 1024 * l ≤ N
  links : 64 * (3 * r) ^ 2 ≤ N
  cover : 3 * r ≤ B * d
  copies : B * d ≤ 4 * r
  degree : (D + 1) * (r ^ k) ^ 4 ≤ C * N * d
  padding : (r ^ k) ^ 2 * 2 ^ k * h ≤ C * N * d
  broadcast : Nat.clog 2 k + r ^ 3 * I * Nat.clog 2 (52 * C * N * r + 1) + 1 ≤ b

private theorem batch_size (d r : ℕ) (hd : 1 ≤ d) (hr : d ^ 2 ≤ r) :
    3 * r ≤ ((3 * r + d - 1) / d) * d ∧ ((3 * r + d - 1) / d) * d ≤ 4 * r := by
  have := (Nat.le_pow (by decide : 0 < 2)).trans hr
  have hm := Nat.mod_lt (3 * r + d - 1) hd
  have he := Nat.mod_add_div (3 * r + d - 1) d
  rw [Nat.mul_comm d] at he
  omega

private theorem scale_bounds {C k h I N r d D : ℕ} (hc : 4 ≤ C) (hk : 2 ≤ k)
    (hr : 6144 ≤ r) (hp : r ^ (8 * k) ≤ N) (hpad : 2 ^ k * h ≤ r)
    (hi : I ≤ r) (hk' : Nat.clog 2 k ≤ r) (hrep : Nat.clog 2 (52 * C * N * r + 1) ≤ r)
    (hd : 1 ≤ d) (hd' : d ^ 2 ≤ r) (hD : D ^ 2 ≤ N) :
    Scales C k h I N r (N / 2048) (N / 2048) d D ((3 * r + d - 1) / d) := by
  have pow_bound (j : ℕ) (hj : j ≤ 8 * k) : r ^ j ≤ N :=
    (Nat.pow_le_pow_right (by omega) hj).trans hp
  have hCN : 2 * N ≤ C * N * d := by
    exact (Nat.mul_le_mul_right N (by omega : 2 ≤ C)).trans (Nat.le_mul_of_pos_right _ hd)
  obtain ⟨hlo, hhi⟩ := batch_size d r hd hd'
  refine ⟨by omega, ?_, by omega, by omega, ?_, hlo, hhi, ?_, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    calc
      _ ≤ r ^ k * r := Nat.mul_le_mul_left _ (by omega)
      _ ≤ N := by rw [← pow_succ]; exact pow_bound _ (by omega)
  · calc
      _ = r ^ 2 * 576 := by ring
      _ ≤ r ^ 2 * r := Nat.mul_le_mul_left _ (by omega)
      _ ≤ N := pow_bound 3 (by omega)
  · let p := (r ^ k) ^ 4
    have hs : p ^ 2 ≤ N := by
      unfold p
      rw [← pow_mul, ← pow_mul]
      exact pow_bound _ (by omega)
    have hv : D * p ≤ N := by
      rcases le_total D p with h | h
      · exact (Nat.mul_le_mul_right p h).trans (by rwa [pow_two] at hs)
      · exact (Nat.mul_le_mul_left D h).trans (by rwa [pow_two] at hD)
    change (D + 1) * p ≤ _
    rw [Nat.add_mul, one_mul]
    have := (Nat.le_pow (by decide : 0 < 2)).trans hs
    omega
  · calc
      _ ≤ (r ^ k) ^ 2 * r := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hpad
      _ ≤ N := by rw [← pow_mul, ← pow_succ]; exact pow_bound _ (by omega)
      _ ≤ C * N * d := by omega
  · have hfive : r ≤ r ^ 5 := Nat.le_pow (by decide)
    have hb : Nat.clog 2 k + r ^ 3 * I * Nat.clog 2 (52 * C * N * r + 1) + 1 ≤ 3 * r ^ 5 := by
      have : r ^ 3 * I * Nat.clog 2 (52 * C * N * r + 1) ≤ r ^ 5 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hrep
      omega
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    calc
      _ ≤ (3 * r ^ 5) * 2048 := Nat.mul_le_mul_right _ hb
      _ = r ^ 5 * 6144 := by ring
      _ ≤ r ^ 5 * r := Nat.mul_le_mul_left _ hr
      _ ≤ N := pow_bound 6 (by omega)

private theorem square_exp (m : ℕ) (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ 2]; nlinarith

private theorem small_batch {d w K m : ℕ} (hk : 0 < K) (hw : w ≤ 2 * K * m)
    (hd : (d : ℝ) ≤ ((2 : ℝ) ^ w) ^ (1 / (4 * (K : ℝ)))) : d ^ 2 ≤ 2 ^ m := by
  have hk' : 0 < (K : ℝ) := by exact_mod_cast hk
  have he : (w : ℝ) * (1 / (4 * (K : ℝ))) * 2 ≤ (m : ℝ) := by
    rw [show (w : ℝ) * (1 / (4 * (K : ℝ))) * 2 = w / (2 * (K : ℝ)) by ring,
      div_le_iff₀ (by positivity)]
    rw [mul_comm]
    exact_mod_cast hw
  have h : (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := calc
    _ ≤ (((2 : ℝ) ^ w) ^ (1 / (4 * (K : ℝ)))) ^ 2 := by gcongr
    _ = (2 : ℝ) ^ ((w : ℝ) * (1 / (4 * (K : ℝ))) * 2) := by
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
      rfl
    _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  exact_mod_cast h

/-- Choose the sizes before the batch and degree are known. A fixed
positive exponent suffices for the batch hypothesis. -/
theorem scales (C k h I : ℕ) (hc : 4 ≤ C) (hk : 2 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ w : ℕ in atTop,
      let N : ℕ := 2 ^ w
      let r := 2 ^ (w / (16 * k))
      let l := N / 2048
      (∀ d : ℕ, (d : ℝ) ≤ (N : ℝ) ^ δ → d ^ 2 ≤ r) ∧
      (∀ d D : ℕ, 1 ≤ d → d ^ 2 ≤ r → D ^ 2 ≤ N →
        Scales C k h I N r l l d D ((3 * r + d - 1) / d)) := by
  let K := 16 * k
  have hK : 0 < K := by omega
  let T := 6144 + 2 ^ k * h + I + Nat.clog 2 k + 52 * C + 6 * K
  refine ⟨1 / (4 * (K : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (T * K)] with w hw
  intro N r l
  let m := w / K
  have hm : T ≤ m := (Nat.le_div_iff_mul_le hK).mpr hw
  have hm' : 4 ≤ m := by omega
  have hw' : w ≤ 2 * K * m := by
    have he := Nat.mod_add_div w K
    have hd := Nat.mod_lt w hK
    change w % K + K * m = w at he
    have := Nat.le_mul_of_pos_right K (by omega : 0 < m)
    rw [mul_assoc]
    omega
  constructor
  · intro d hd
    apply small_batch hK hw'
    simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hd
  · have hr : m ^ 2 ≤ r := square_exp m hm'
    have hmr := (Nat.le_pow (by decide : 0 < 2)).trans hr
    have hp : r ^ (8 * k) ≤ N := by
      change (2 ^ m) ^ (8 * k) ≤ 2 ^ w
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_left m (by omega : 8 * k ≤ K)).trans (Nat.div_mul_le_self w K))
    have hrN := (Nat.le_pow (by omega : 0 < 8 * k)).trans hp
    have hw3 : 3 * w ≤ r := calc
      _ ≤ 3 * (2 * K * m) := Nat.mul_le_mul_left _ hw'
      _ = (6 * K) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
      _ ≤ _ := by rwa [← pow_two]
    have hrep : Nat.clog 2 (52 * C * N * r + 1) ≤ 3 * w := by
      apply Nat.clog_le_of_le_pow
      rw [mul_comm 3, pow_mul]
      change _ ≤ N ^ 3
      have hz : 1 ≤ N * r := Nat.mul_pos (by omega) (by omega)
      calc
        _ ≤ 52 * C * N * r + N * r := Nat.add_le_add_left hz _
        _ = (52 * C + 1) * N * r := by ring
        _ ≤ N * N * N := by gcongr; omega
        _ = _ := by ring
    intro d D hd hd' hD
    exact scale_bounds hc hk (by omega) hp (by omega) (by omega) (by omega)
      (hrep.trans hw3) hd hd' hD

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-! # Balanced exterior labels shared across all copies -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

variable {N l b r n : ℕ}

/-- Balance literals separately so that rerouting them has a small cost
even on a tape dominated by communication bits. -/
theorem exterior (hr : 0 < r) (hl : r ^ n ≤ l) (hs : l + b + N / 4 ≤ N) :
    ∃ fa : Machine.Ports N l b → Label n r,
      (∀ g, multiplicity fa g * r ^ n ≤ 4 * N) ∧
      (∀ i g, multiplicity (fun t : Fin l => fa (.inl t) i) g * r ≤ 2 * l) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have bal (k : ℕ) : ∃ f : Fin k → Label n r, ∀ z, multiplicity f z * r ^ n ≤ k + r ^ n := by
    simpa [Label] using (even_labels (A := Fin k) (Z := Label n r))
  obtain ⟨x, hx⟩ := bal l
  obtain ⟨y, hy⟩ := bal b
  obtain ⟨z, hz⟩ := bal (N / 4)
  refine ⟨Sum.elim x (Sum.elim y z), ?_, fun i g => (project_bound x hx i g).trans (by omega)⟩
  intro g
  rw [multiplicity_elim, multiplicity_elim, add_mul, add_mul]
  have := hx g
  have := hy g
  have := hz g
  omega

theorem exterior_copies (fa : Machine.Ports N l b → Label n r)
    (hfa : ∀ g, multiplicity fa g * r ^ n ≤ 4 * N) (d : ℕ) (g : Label n r) :
    multiplicity (fun s : slots (copies (Machine.tape N l b) d) =>
      fa (Machine.address N l b (port (Machine.tape N l b) d s).2)) g * r ^ n ≤ 4 * N * d := by
  let e := (port (Machine.tape N l b) d).trans
    ((Equiv.refl _).prodCongr (Machine.address N l b))
  have he : multiplicity (fun s => fa (e s).2) g ≤ d * multiplicity fa g := by
    let f : {s // fa (e s).2 = g} → Fin d × {p // fa p = g} :=
      fun s => ((e s.1).1, ⟨(e s.1).2, s.2⟩)
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      apply e.injective
      exact congrArg (fun p => (p.1, p.2.1)) h
    simpa only [multiplicity, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective f hf
  calc
    _ ≤ d * multiplicity fa g * r ^ n := Nat.mul_le_mul_right _ he
    _ ≤ 4 * N * d := by rw [mul_assoc, mul_comm d]; exact Nat.mul_le_mul_right _ (hfa g)

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-!
# Communication budget for literal pins

Each worker sends at most one copy of its own literal string. For
incoming literals a single label coordinate bounds the number of
relevant positions, shared across all processors.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

variable {F : Type} [Field F] {n h d r N l b : ℕ}
  (A : Expansion F n h) (hn : 2 ≤ n) (R : A.Report r d)

theorem Expansion.owner_coordinate (u : Worker r) :
    ∃ (i : Fin n) (g : Fin r), ∀ z, A.owner hn N R z = u → z i = g := by
  cases u with
  | home g =>
    refine ⟨R.1, g, ?_⟩
    intro z h
    unfold Expansion.owner at h
    split_ifs at h
    exact Worker.home.inj h
  | station g =>
    refine ⟨other hn R.1, g, ?_⟩
    intro z h
    unfold Expansion.owner at h
    split_ifs at h
    exact Worker.station.inj h
  | packet g =>
    refine ⟨R.1, g, ?_⟩
    intro z h
    unfold Expansion.owner at h
    split_ifs at h

theorem Pin.budget (fa : Machine.Ports N l b → Label n r)
    (hf : ∀ i g, multiplicity (fun t : Fin l => fa (.inl t) i) g * r ≤ 2 * l)
    (hl : 1024 * l ≤ N) (u : Worker r) :
    let f := A.owner hn N R ∘ fa
    128 * Fintype.card {e : Pin N l b r //
      Pin.src f e ≠ Pin.dst f e ∧ (Pin.src f e = u ∨ Pin.dst f e = u)} ≤ N := by
  classical
  intro f
  obtain ⟨i, g, hg⟩ := A.owner_coordinate (N := N) hn R u
  let E := {e : Pin N l b r // Pin.src f e ≠ Pin.dst f e ∧ (Pin.src f e = u ∨ Pin.dst f e = u)}
  let T := Fin l ⊕ (Fin (3 * r) × {t : Fin l // fa (.inl t) i = g})
  let pin : T → Pin N l b r :=
    Sum.elim (fun t => .inl (Worker.index r u, t)) (fun x => .inl (x.1, x.2.val))
  have cover (e : E) : ∃ t, pin t = e.val := by
    rcases e with ⟨⟨v, t⟩|e, hn', he⟩
    · rcases he with h | h
      · exact ⟨.inl t, by simp [pin, ← h, Pin.src]⟩
      · exact ⟨.inr (v, ⟨t, hg _ h⟩), rfl⟩
    · exact (hn' rfl).elim
  choose pick hp using cover
  have hi : Function.Injective pick :=
    fun x y h => Subtype.ext ((hp x).symm.trans ((congrArg pin h).trans (hp y)))
  have he := Fintype.card_le_of_injective pick hi
  have hT : Fintype.card T ≤ 7 * l := by
    simp only [T, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hh : Fintype.card {t : Fin l // fa (.inl t) i = g} * r ≤ 2 * l := hf i g
    rw [mul_assoc, mul_comm r]
    omega
  change 128 * Fintype.card E ≤ N
  omega

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-!
# Encoding the public report

The first bit distinguishes an ordinary report from the extra branch.
A binary cut index and fixed-width binary counts follow, in lexicographic
class order. All unused bits are zero.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

private def binary (n : ℕ) : Fin n ↪ (Fin (Nat.clog 2 n) → Bool) where
  toFun := fun x i => x.val.testBit i
  inj' := by
    intro x y h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < Nat.clog 2 n
    · exact congrFun h ⟨i, hi⟩
    · have hm : n ≤ 2 ^ i := (Nat.le_pow_clog (by decide : 1 < 2) n).trans
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
      rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hm), Nat.testBit_lt_two_pow (y.isLt.trans_le hm)]

variable {F : Type} [Field F] {n h : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N r d : ℕ)

private abbrev Count (n r d : ℕ) := Fintype.card (Packet n r d) + 1

abbrev CountBit := (Class r × A.I) × Fin (Nat.clog 2 (Fintype.card (Packet n r d) + 1))

def countBits {r d : ℕ} (R : A.Report r d) (j : A.CountBit r d) : Bool :=
  (R.2 j.1).val.testBit j.2.val

abbrev Cell := Unit ⊕ Fin (Nat.clog 2 n) ⊕ A.CountBit r d

private def fields : Option (A.Accepted (r := r) (d := d) hn (A.budget hn N)) → A.Cell r d → Bool
  | none, _ => false
  | some _, .inl _ => true
  | some R, .inr (.inl i) => binary n R.1.1 i
  | some R, .inr (.inr (z, i)) => binary (Count n r d) (R.1.2 z) i

private theorem fields_injective : Function.Injective (A.fields hn N r d) := by
  intro x y he
  have hf := congrFun he (.inl ())
  cases x <;> cases y
  · rfl
  · exact (Bool.false_ne_true hf).elim
  · exact (Bool.false_ne_true hf.symm).elim
  · apply congrArg some
    apply Subtype.ext
    apply Prod.ext
    · exact (binary n).injective (funext fun i => congrFun he (.inr (.inl i)))
    · funext z
      exact (binary (Count n r d)).injective (funext fun i => congrFun he (.inr (.inr (z, i))))

variable (b : ℕ)
  (hb : Nat.clog 2 n + r ^ 3 * Fintype.card A.I *
    Nat.clog 2 (Fintype.card (Packet n r d) + 1) + 1 ≤ b)

def reportPort : A.Cell r d ↪ Fin b := by
  let e := Fintype.equivFin A.I
  letI : LinearOrder A.I := LinearOrder.lift' e e.injective
  let Z := Lex (Lex (Fin r × Lex (Fin r × Fin r)) × A.I)
  letI : LinearOrder (A.Cell r d) := inferInstanceAs
    (LinearOrder (Lex (Unit ⊕ Lex (Fin (Nat.clog 2 n) ⊕ Lex (Z × Fin (Nat.clog 2 (Count n r d)))))))
  have hc : Fintype.card (A.Cell r d) ≤ b := by
    have hr : Fintype.card (Class r) = r ^ 3 := by simp [Class]; ring
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hr]
    simp only [Fintype.card_unit, Fintype.card_fin]
    omega
  exact (Fintype.orderIsoFinOfCardEq (A.Cell r d) rfl).toEquiv.symm.toEmbedding.trans (Fin.castLEEmb hc)

/-- Reports and the extra branch have disjoint broadcast strings. -/
def encodeReport : Option (A.Accepted (r := r) (d := d) hn (A.budget hn N)) ↪ (Fin b → Bool) := by
  let idx := A.reportPort r d b hb
  refine ⟨fun R => Function.extend idx (A.fields hn N r d R) (fun _ => false), ?_⟩
  intro R R' he
  apply A.fields_injective hn N r d
  funext i
  exact ((idx.injective.extend_apply _ _ i).symm.trans (congrFun he (idx i))).trans
    (idx.injective.extend_apply _ _ i)

private theorem encodeReport_at (R) (i : A.Cell r d) :
    A.encodeReport hn N r d b hb R (A.reportPort r d b hb i) = A.fields hn N r d R i :=
  (A.reportPort r d b hb).injective.extend_apply (A.fields hn N r d R) (fun _ => false) i

theorem encodeReport_pad (R) (i : Fin b) (hi : i ∉ Set.range (A.reportPort r d b hb)) :
    A.encodeReport hn N r d b hb R i = false :=
  Function.extend_apply' (A.fields hn N r d R) (fun _ => false) i hi

@[simp] theorem encodeReport_none (i : Fin b) : A.encodeReport hn N r d b hb none i = false := by
  by_cases hi : i ∈ Set.range (A.reportPort r d b hb)
  · obtain ⟨j, rfl⟩ := hi
    exact A.encodeReport_at hn N r d b hb none j
  · exact A.encodeReport_pad hn N r d b hb none i hi

variable (R : A.Accepted (r := r) (d := d) hn (A.budget hn N))

@[simp] theorem encodeReport_flag :
    A.encodeReport hn N r d b hb (some R) (A.reportPort r d b hb (.inl ())) = true :=
  A.encodeReport_at hn N r d b hb (some R) (.inl ())

@[simp] theorem encodeReport_cut (i : Fin (Nat.clog 2 n)) :
    A.encodeReport hn N r d b hb (some R) (A.reportPort r d b hb (.inr (.inl i))) =
      R.val.1.val.testBit i.val :=
  A.encodeReport_at hn N r d b hb (some R) (.inr (.inl i))

@[simp] theorem encodeReport_count (j : A.CountBit r d) :
    A.encodeReport hn N r d b hb (some R) (A.reportPort r d b hb (.inr (.inr j))) =
      A.countBits R.val j :=
  A.encodeReport_at hn N r d b hb (some R) (.inr (.inr j))

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Scheme

variable {F : Type} [Field F] {N l b n h d B r : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {G : MachineDiagram F N l b d}
  (S : Scheme A hn G r B)

/-- Specialize the public encoding to the batch dimensions of this scheme. -/
abbrev encodeReport
    (hb : Nat.clog 2 n + r ^ 3 * Fintype.card A.I *
      Nat.clog 2 (Fintype.card (Packet n r (B * S.layout.d)) + 1) + 1 ≤ b) :
    Option S.Report ↪ (Fin b → Bool) :=
  A.encodeReport hn N r (B * S.layout.d) b hb

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Scheme
end

section
/-! # Choosing a communication scheme with prescribed exterior labels -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Machine
variable {F : Type} [Field F] {N l b n h d B r C D : ℕ}

/-- The colors can be chosen by `exterior` before the diagram is known.
The two density bounds concern a single copy of the diagram. -/
theorem prepare (A : Expansion F n h) (hn : 2 ≤ n) (hh : 0 < h) (hr : 0 < r) (hC : 4 ≤ C)
    (hA : ∀ d', Fintype.card (Position n r d' h) ≤ 52 * C * r * N →
      ∀ (s : Packet n r d' → A.I) (u : Worker r), 128 * ∑ p, (A.plan hn N s).slotsAt h u p ≤ N)
    (fa : Ports N l b → Label n r) (hfa : ∀ g, multiplicity fa g * r ^ n ≤ 4 * N)
    (hlit : ∀ i g, multiplicity (fun t : Fin l => fa (.inl t) i) g * r ≤ 2 * l)
    (hl : 1024 * l ≤ N) (hlink : 64 * (3 * r) ^ 2 ≤ N) (hB : B * d ≤ 4 * r)
    (G : MachineDiagram F N l b d) (hc : G.cost ≤ C * N * d) (hd : ∀ v, G.arity v ≤ D)
    (hsize : (D + 1) * (r ^ n) ^ 4 ≤ C * N * d) (hpad : (r ^ n) ^ 2 * 2 ^ n * h ≤ C * N * d) :
    ∃ S : Scheme A hn G r B, S.colors = fa ∧
      S.layout.d = rounds n r h (12 * (C * N * d)) ∧
      Fintype.card (Position n r S.layout.d h) ≤ 13 * C * N * d ∧
      ∀ z, multiplicity S.layout.color z * r ^ n ≤ 16 * C * N * d := by
  let f := fun s => fa (address N l b (port (tape N l b) d s).2)
  let g : slots (copies .unit d) → Label n r := fun s => (port .unit d s).2.elim
  have hf (z) : multiplicity f z * r ^ n ≤ C * N * d :=
    (exterior_copies fa hfa d z).trans (by gcongr)
  have hg (z) : multiplicity g z * r ^ n ≤ C * N * d := by
    have : IsEmpty (slots (copies .unit d)) := ⟨fun s => (port .unit d s).2.elim⟩
    simp [multiplicity]
  obtain ⟨L, heq, hpos, hf', _, hv⟩ := layout G f g hc hd hr hh hf hg hsize hpad
  have hall : Fintype.card (Position n r (B * L.d) h) ≤ 52 * C * r * N := by
    calc
      _ = B * Fintype.card (Position n r L.d h) := by
        simp only [Position, Packet, Fintype.card_prod, Fintype.card_fin]
        ring
      _ ≤ B * (13 * (C * N * d)) := Nat.mul_le_mul_left B hpos
      _ = 13 * C * N * (B * d) := by ring
      _ ≤ 13 * C * N * (4 * r) := Nat.mul_le_mul_left _ hB
      _ = _ := by ring
  let S : Scheme A hn G r B :=
    ⟨hlink, L, fa, hf', fun s => A.report_budget hn N s (hA _ hall s),
      fun R u => Pin.budget A hn R fa hlit hl u⟩
  exact ⟨S, rfl, heq, by simpa only [S, mul_assoc] using hpos,
    fun z => by simpa only [S, mul_assoc] using hv z⟩

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

/-! # Diagonalization over a fixed coefficient field -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Scheme

open Classical Machine
variable {F : Type} [Field F] {N l b n h d B r : ℕ} {A : Expansion F n h}
  {hn : 2 ≤ n} {G : MachineDiagram F N l b d} (S : Scheme A hn G r B)
  (pad : Val (tape N l b)) (U : Val (tape N l b) → Val .unit → F)

/-- Each processor has a literal programming the unit branch and
the explicit local evaluation of the replacement graph. -/
def Programs (code : Option S.Report ↪ (Fin b → Bool)) : Prop :=
  ∃ serial : (R : S.Report) → S.Serial R, ∀ i : Fin (3 * r), ∃ ξ : Fin l → Bool,
    ∀ z y, U (feed ξ z y) () = branch code (fun R => S.simulate pad R (serial R) i ξ) z y

/-- No graph implementing a batch of these processors can have all
its replacement computations programmed back into the processors. -/
theorem diagonal (code : Option S.Report ↪ (Fin b → Bool))
    (hr : 0 < r) (hR : 3 * r ≤ B * d) (hx : U pad () = 1)
    (hU : S.Programs pad U code) : G.eval ≠ power U d := by
  intro hG
  obtain ⟨serial, hprog⟩ := hU
  choose ξ hξ using hprog
  have h := S.replay pad ξ U serial hR hx hG
  unfold scalar at h
  simp_rw [hξ] at h
  rw [branch_sum (by omega : 0 < 3 * r) code
    (fun i R => S.simulate pad R (serial R) i (ξ i))] at h
  exact one_ne_zero (add_eq_right.mp h)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Scheme
end

section
/-!
# Descent and tagged-permutation hardness

At each step the wide version of descent gives a lower bound on the
current per-copy cost. This absorbs the exterior cost of the trivalent
version. A fixed number of iterations then contradicts the lower bound.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Filter

variable {F : Type} [Field F] {L : Set (Table F)}

theorem join {x y : Wire} {U : Val x → Val y → F} {t d m D : ℕ}
    (h : Wide F D L (copies (copies x t) d) (copies (copies y t) d) (power (power U t) d) m) :
    Wide F D L (copies x (t * d)) (copies y (t * d)) (power U (t * d)) m := by
  obtain ⟨f, hf, ef⟩ := (Rewire.joinCopies x t d).inverse
  obtain ⟨g, hg, eg⟩ := (Rewire.joinCopies y t d).inverse
  have he : (fun a b => power (power U t) d (f a) (g b)) = power U (t * d) := by
    funext a b
    rw [← power_join, (ef _ a).mpr rfl, (eg _ b).mpr rfl]
  exact he ▸ (h.pre hf).post hg

private theorem large {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∀ᶠ w : ℕ in atTop, 2 ≤ w ∧ 3 ≤ (w : ℝ) ^ (α / 4) ∧
      (w : ℝ) ^ ((k : ℝ) + 1) ≤ ((2 ^ w : ℕ) : ℝ) ^ (1 / 40 : ℝ) := by
  have ht : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := isLittleO_rpow_exp_pos_mul_atTop ((k : ℝ) + 1) (by positivity : 0 < Real.log 2 / 40)
  filter_upwards [eventually_ge_atTop 2, ((tendsto_rpow_atTop (by positivity : 0 < α / 4)).comp ht).eventually_ge_atTop 3,
    ht.eventually he.eventuallyLE] with w hw hb he'
  refine ⟨hw, hb, ?_⟩
  calc
    _ ≤ Real.exp (Real.log 2 / 40 * w) := by
      simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (w : ℝ) ^ ((k : ℝ) + 1)),
        Real.norm_of_nonneg (Real.exp_nonneg _)] using he'
    _ = _ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_def_of_pos (by positivity), Real.log_pow]
      congr 1
      ring

private theorem absorb {w α x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x)
    (hlarge : 3 ≤ w ^ (α / 4)) (hy : y ≤ x * w ^ (-α)) :
    x * w ^ (-α) + y * w ^ (α / 4) + y ≤ x * w ^ (-(α / 2)) := by
  calc
    _ ≤ x * w ^ (-α) + (x * w ^ (-α)) * w ^ (α / 4) + x * w ^ (-α) := by gcongr
    _ = x * w ^ (-α) * (2 + w ^ (α / 4)) := by ring
    _ ≤ x * w ^ (-α) * (w ^ (α / 4) * w ^ (α / 4)) := by gcongr; nlinarith
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hw, ← Real.rpow_add hw]
      congr 2
      ring

theorem hard_of_resists (hr : Resists F L) (hd : Descent F L) : Tagged.Hard F := by
  by_contra bad
  obtain ⟨C, hC, α, hα, step⟩ := hd bad
  obtain ⟨k, δ, hδ, resist⟩ := hr (2 * C) (by omega)
  let b := α / 2
  have hb : 0 < b := half_pos hα
  obtain ⟨J, hJ⟩ := exists_nat_gt (((k : ℝ) + 1) / b)
  have hstop : (k : ℝ) + 1 < J * b := (div_lt_iff₀ hb).mp hJ
  have hJpos : 0 < (J : ℝ) := lt_trans (by positivity) hJ
  let κ := min δ (1 / 40 : ℝ) / J
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨w, hstep, ⟨hw, hlarge, hexp⟩, a, U, v, ha, hv, hcost, hard⟩ :=
    ((step κ hκ).and_eventually ((large hα k).and resist)).exists
  let N : ℕ := 2 ^ w
  have hw₁ : 1 < (w : ℝ) := by exact_mod_cast (by omega : 1 < w)
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ 2) : 1 ≤ 2 ^ w)
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN
  have budget {j : ℕ} (hj : j ≤ J) : (j : ℝ) * κ ≤ min δ (1 / 40 : ℝ) := by
    calc
      _ ≤ (J : ℝ) * κ := by gcongr
      _ = _ := by unfold κ; field_simp
  have iterate (j : ℕ) (hj : j ≤ J) :
      ∃ t u : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ (N : ℝ) ^ ((j : ℝ) * κ) ∧
        Net F (copies a t) (copies .unit t) (power U t) u ∧
        (u : ℝ) + t * (N : ℝ) ≤ t * N * (w : ℝ) ^ ((k : ℝ) + 1 - j * b) := by
    induction j with
    | zero =>
      refine ⟨1, v, le_rfl, by simp, by simpa only [one_mul] using hv.power 1, ?_⟩
      have h : v + N ≤ N * w ^ (k + 1) := by
        calc
          _ ≤ N * w ^ k + N * 1 := by rw [mul_one]; exact Nat.add_le_add_right hcost _
          _ ≤ _ := by
            rw [← mul_add, pow_succ]
            gcongr
            nlinarith [Nat.one_le_pow k w (by omega)]
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, sub_zero,
        ← Nat.cast_add_one, Real.rpow_natCast]
      exact_mod_cast h
    | succ j ih =>
      obtain ⟨t, u, ht, ht', hnet, hu⟩ := ih (by omega)
      let M := u + t * N
      let e := wd (copies a t) + wd (copies .unit t)
      have he : e ≤ t * N := by
        simp only [e, wd_copies, wd, Nat.mul_zero, Nat.add_zero]
        exact Nat.mul_le_mul_left t ha
      have hM : (M : ℝ) ≤ t * N * (w : ℝ) ^ ((k : ℝ) + 1 - j * b) := by simpa only [M, Nat.cast_add, Nat.cast_mul]
      have ht₀ := ht'.trans (Real.rpow_le_rpow_of_exponent_le hN
        ((budget (j := j) (by omega)).trans (min_le_right _ _)))
      have hsize : (M : ℝ) ≤ (N : ℝ) ^ (21 / 20 : ℝ) := by
        calc
          _ ≤ _ := hM
          _ ≤ (N : ℝ) ^ (1 / 40 : ℝ) * N * (N : ℝ) ^ (1 / 40 : ℝ) := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le hw₁.le (sub_le_self _ (by positivity))).trans hexp
          _ = _ := by
            rw [show (21 / 20 : ℝ) = 1 / 40 + 1 + 1 / 40 by norm_num,
              Real.rpow_add hN₀, Real.rpow_add hN₀, Real.rpow_one]
      have copies_le {d : ℕ} (hd : (d : ℝ) ≤ (N : ℝ) ^ κ) :
          ((t * d : ℕ) : ℝ) ≤ (N : ℝ) ^ ((j.succ : ℝ) * κ) := by
        rw [Nat.cast_mul, Nat.cast_succ, add_mul, one_mul, Real.rpow_add hN₀]
        exact mul_le_mul ht' hd (by positivity) (by positivity)
      obtain ⟨htri, hwide⟩ := hstep _ _ _ _ M hnet (by omega)
        ((Nat.le_mul_of_pos_left N ht).trans (Nat.le_add_left _ _)) hsize
      have he' : (e : ℝ) ≤ t * (N : ℝ) := by exact_mod_cast he
      have hl : (t : ℝ) * N ≤ M * (w : ℝ) ^ (-α) := by
        obtain ⟨d, D, m, hd, hdk, hD, hwide, hm⟩ := hwide
        have hc := (copies_le hdk).trans
          (Real.rpow_le_rpow_of_exponent_le hN ((budget hj).trans (min_le_left _ _)))
        have hlow := hard (t * d) D m (Nat.mul_pos ht hd) hc hD (join hwide)
        have hlo : 2 * (C : ℝ) * N * (t * (d : ℝ)) < m := by exact_mod_cast hlow
        have hc' : 0 < (C : ℝ) * d := by positivity
        have h : 2 * ((t : ℝ) * N) < M * (w : ℝ) ^ (-α) + (e : ℝ) :=
          (mul_lt_mul_iff_right₀ hc').mp (by
            calc
              _ = 2 * (C : ℝ) * N * (t * (d : ℝ)) := by ring
              _ < _ := hlo.trans_le hm)
        linarith
      obtain ⟨d, m, hd, hdk, ⟨u', hnet', hm'⟩, hm⟩ := htri
      have hvm : (u' : ℝ) ≤ m := by exact_mod_cast (show u' ≤ m by omega)
      refine ⟨t * d, u', Nat.mul_pos ht hd, copies_le hdk,
        hnet'.rewire (.joinCopies a t d) (.joinCopies .unit t d) (power_join U t d), ?_⟩
      calc
        _ ≤ (d : ℝ) * (M * (w : ℝ) ^ (-α) + (e : ℝ) * (w : ℝ) ^ (α / 4)) + (t * d : ℕ) * (N : ℝ) :=
          add_le_add_left (hvm.trans hm) _
        _ ≤ (d : ℝ) * (M * (w : ℝ) ^ (-α) + ((t : ℝ) * N) * (w : ℝ) ^ (α / 4) + (t : ℝ) * N) := by
          rw [Nat.cast_mul, mul_add (d : ℝ) _ ((t : ℝ) * N), mul_comm (t : ℝ) (d : ℝ), mul_assoc]
          gcongr
        _ ≤ (d : ℝ) * (M * (w : ℝ) ^ (-b)) := mul_le_mul_of_nonneg_left
          (absorb (by linarith) (by positivity) hlarge hl) (by positivity)
        _ ≤ (d : ℝ) * ((t * N * (w : ℝ) ^ ((k : ℝ) + 1 - j * b)) * (w : ℝ) ^ (-b)) := by gcongr
        _ = _ := by
          rw [Nat.cast_mul, Nat.cast_succ, show (k : ℝ) + 1 - (j + 1) * b =
            ((k : ℝ) + 1 - j * b) + -b by ring, Real.rpow_add (by linarith : 0 < (w : ℝ))]
          ring
  obtain ⟨t, u, ht, _, _, hu⟩ := iterate J le_rfl
  have hlt : (w : ℝ) ^ ((k : ℝ) + 1 - J * b) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hw₁ (by linarith)
  have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < (t : ℝ) * N)
  linarith

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-!
# A common batch size independent of the replacement

Repeat any proposed small network until it reaches the prescribed
power. Feed surplus copies an input of weight one. This allows all
processor array dimensions to be fixed before choosing a diagram.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

variable {F : Type} [Field F] {D : ℕ} {L : Set (Table F)} {a b : Wire} {m d : ℕ}

private theorem repeat_wide {k : Val a → Val b → F} (h : Wide F D L a b k m) (e : ℕ) :
    Wide F D L (copies a e) (copies b e) (power k e) (e * m) := by
  induction e with
  | zero => rw [Nat.zero_mul]; exact .empty
  | succ e ih => rw [Nat.succ_mul, Nat.add_comm (e * m) m]; exact h.par ih

variable {U : Val a → Val .unit → F} (pad : Val a) (hp : U pad () = 1)

include hp in
private theorem trim (hD : 3 ≤ D) {s : ℕ} (hs : s ≤ d)
    (h : Wide F D L (copies a d) (copies .unit d) (power U d) m) :
    ∃ v ≤ m + 4 * d * wd a, Wide F D L (copies a s) (copies .unit s) (power U s) v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hs
  let z := bundle a j (fun _ => pad)
  have hz : power U j z (unitCopies j) = 1 := by
    rw [← eq_unitCopies j (bundle .unit j (fun _ => ()))]
    unfold z
    rw [power_bundle]
    simp only [hp, Finset.prod_const_one]
  have p := ((Tagged.literal_net F _ z).par (DNet.id F (copies a s))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  obtain ⟨n, hn, g⟩ := p.post (.appendCopies a j s)
  obtain ⟨v, hv, hg⟩ := g.includeWide (L := L) hD
  have out := (Rewire.copiesUnit s).comp (Rewire.unitCopies (s + j))
  refine ⟨v + m, ?_, ?_⟩
  · simp only [wd_copies] at hn
    ring_nf at hn ⊢
    omega
  · convert hg.comp (h.post out) using 1
    funext y r
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← eq_unitCopies _ (appendCopies .unit j s (unitCopies j, r)), power_append, hz, one_mul]

include hp in
theorem repeat_trim {N C e : ℕ} (hd : 1 ≤ d) (he : d ≤ 2 * e) (ha : wd a ≤ N)
    (h : Wide F D L (copies a d) (copies .unit d) (power U d) m) (hm : m ≤ C * N * d) :
    ∃ v ≤ (3 * C + 12) * N * e, Wide F (max D 3) L (copies a e) (copies .unit e) (power U e) v := by
  let k := e / d + 1
  have hcover : e ≤ d * k ∧ d * k ≤ 3 * e := by
    have := Nat.mod_lt e hd
    have := Nat.mod_add_div e d
    simp only [k, mul_add, mul_one]
    omega
  have hh := join (repeat_wide (h.mono (le_max_left D 3) (Set.Subset.refl _)) k)
  obtain ⟨v, hv, hnet⟩ := trim pad hp (le_max_right _ _) hcover.1 hh
  refine ⟨v, hv.trans ?_, hnet⟩
  calc
    _ ≤ k * (C * N * d) + 4 * (d * k) * N := by gcongr
    _ = (C + 4) * N * (d * k) := by ring
    _ ≤ (C + 4) * N * (3 * e) := Nat.mul_le_mul_left _ hcover.2
    _ = _ := by ring

/-- A power of two within a factor of two of the square root
of the number of homes. -/
theorem batch_floor (w n : ℕ) :
    let m := 2 ^ (w / (32 * n))
    let r := 2 ^ (w / (16 * n))
    0 < m ∧ m ^ 2 ≤ r ∧ ∀ d : ℕ, d ^ 2 ≤ r → d ≤ 2 * m := by
  have h : w / (32 * n) = w / (16 * n) / 2 := by
    rw [Nat.div_div_eq_div_mul, show 16 * n * 2 = 32 * n by ring]
  rw [h]
  generalize w / (16 * n) = j
  intro m r
  refine ⟨by unfold m; positivity, ?_, ?_⟩
  · unfold m r
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hr : r ≤ 2 * m ^ 2 := by
      unfold m r
      rw [← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    intro d hd
    nlinarith

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-!
# The local processor implementation requirement

The implementation must be chosen before any replacement diagram is
given. Only the literal settings, wire numbering and report code can
depend on the diagram. This requirement is a hypothesis.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Filter Machine

variable {F : Type} [Field F] {n h r d N l B : ℕ} {A : Expansion F n h}
  {hn : 2 ≤ n} {G : MachineDiagram F N l l d}

def Scheme.compact (S : Scheme A hn G r B) (C : ℕ) :=
  Fintype.card (Position n r S.layout.d h) ≤ 13 * C * N * d ∧
    ∀ z, multiplicity S.layout.color z * r ^ n ≤ 16 * C * N * d

def Scheme.fits (S : Scheme A hn G r B) :=
  Nat.clog 2 n + r ^ 3 * Fintype.card A.I * Nat.clog 2 (Fintype.card (Packet n r (B * S.layout.d)) + 1)
    + 1 ≤ l

theorem Scheme.fits_of_compact (S : Scheme A hn G r B) {C D : ℕ} (hh : 0 < h)
    (scale : Scales C n h (Fintype.card A.I) N r l l d D B) (hc : S.compact C) :
    S.fits := by
  have hp : Fintype.card (Packet n r (B * S.layout.d)) ≤ 52 * C * N * r := by
    calc
      _ = B * Fintype.card (Packet n r S.layout.d) := by
        simp only [Packet, Fintype.card_prod, Fintype.card_fin]; ring
      _ ≤ B * Fintype.card (Position n r S.layout.d h) := by
        gcongr
        rw [Fintype.card_prod (Packet n r S.layout.d)]
        have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
        exact Nat.le_mul_of_pos_right _ Fintype.card_pos
      _ ≤ B * (13 * C * N * d) := Nat.mul_le_mul_left _ hc.1
      _ = 13 * C * N * (B * d) := by ring
      _ ≤ 13 * C * N * (4 * r) := Nat.mul_le_mul_left _ scale.copies
      _ = _ := by ring
  refine le_trans ?_ scale.broadcast
  gcongr

/-- Every admissible diagram of the indicated size must have a local
program at each site, without any promise about the tensor it computes. -/
def Implements (L : Set (Table F)) (C k w : ℕ) (A : Expansion F n h) (hn : 2 ≤ n) : Prop :=
  let N := 2 ^ w
  let r := 2 ^ (w / (16 * n))
  let l := N / 2048
  ∀ fa : Ports N l l → Label n r,
    (∀ z, multiplicity fa z * r ^ n ≤ 4 * N) →
    (∀ i g, multiplicity (fun t : Fin l => fa (.inl t) i) g * r ≤ 2 * l) →
    ∃ (U : Val (tape N l l) → Val .unit → F) (pad : Val (tape N l l)) (v : ℕ),
      U pad () = 1 ∧ Net F (tape N l l) .unit U v ∧ v ≤ N * w ^ k ∧
      let d := 2 ^ (w / (32 * n))
      ∀ D : ℕ, D ^ 2 ≤ N →
        ∀ G : MachineDiagram F N l l d, G.cost ≤ C * N * d → G.Admits D L →
          ∀ S : Scheme A hn G r ((3 * r + d - 1) / d), S.colors = fa →
            S.layout.d = rounds n r h (12 * (C * N * d)) → S.compact C →
            ∀ hb : S.fits, S.Programs pad U (S.encodeReport hb)

/-- A quasi-linear universal processor for the concrete local evaluations. -/
def Programmable (F : Type) [Field F] (L : Set (Table F)) : Prop :=
  ∀ C : ℕ, 4 ≤ C → ∀ (n h : ℕ) (hn : 2 ≤ n), 0 < h → ∀ A : Expansion F n h,
    ∃ k : ℕ, ∀ᶠ w : ℕ in atTop, Implements L C k w A hn

theorem resists_of_programmable {L : Set (Table F)} (hU : Programmable F L) : Resists F L := by
  intro C₀ hC₀
  let C := 3 * C₀ + 12
  have hC : 4 ≤ C := by omega
  obtain ⟨n, hn, h, A, hh, ha⟩ := bounded_expansion F (52 * C)
  obtain ⟨k, hk⟩ := hU C hC n h hn hh A
  obtain ⟨δ, hδ, hscale⟩ := scales C n h (Fintype.card A.I) hC hn
  refine ⟨k, δ, hδ, ?_⟩
  filter_upwards [hk, hscale] with w impl scale
  let N := 2 ^ w
  let r := 2 ^ (w / (16 * n))
  let l := N / 2048
  have hN : 0 < N := by unfold N; positivity
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨hδd, hs⟩ := scale
  have s := hs 1 0 (by decide) (by exact hr) (by exact hN.le)
  obtain ⟨fa, hfa, hfl⟩ := exterior s.pos s.labels s.tape
  obtain ⟨U, pad, v, hpad, hnet, hv, hp⟩ := impl fa hfa hfl
  have hwd : wd (tape N l l) ≤ N := by rw [wd_word]; exact s.tape
  refine ⟨tape N l l, U, v, hwd, hnet, hv, ?_⟩
  intro d D m hd hsmall hD hwide
  by_contra! hm
  let d₀ := 2 ^ (w / (32 * n))
  obtain ⟨hd₀, hsmall₀, hcmp⟩ := batch_floor w n
  have hmax : (max D 3) ^ 2 ≤ N := by
    rcases le_total 3 D with h | h
    · rw [max_eq_left h]; exact hD
    · rw [max_eq_right h]
      have hli : 64 * (3 * r) ^ 2 ≤ N := s.links
      have : 0 < (3 * r) ^ 2 := by positivity
      omega
  obtain ⟨v', hm', hfixed⟩ := repeat_trim pad hpad hd (hcmp d (hδd d hsmall)) hwd hwide hm
  obtain ⟨G, hG, had, hcost⟩ := hfixed.diagram
  have sc := hs d₀ (max D 3) hd₀ hsmall₀ hmax
  obtain ⟨S, hcolors, hshape, hcomp⟩ := prepare A hn hh hr hC (fun d' => ha r d' N hN)
    fa hfa hfl sc.literal sc.links sc.copies G (hcost.le.trans hm') (fun v => (had v).1)
    sc.degree sc.padding
  have hb := S.fits_of_compact hh sc hcomp
  have prog := hp (max D 3) hmax G (hcost.le.trans hm') had S hcolors hshape hcomp hb
  exact S.diagonal pad U (S.encodeReport hb) hr sc.cover hpad prog hG

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
/-! # The remaining estimates for exact many-list hardness -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

theorem manyList {F : Type} [Field F] {L : Set (Table F)}
    (hU : Programmable F L) (hD : Descent F L) : ManyList (Realizes F) :=
  Tagged.manyList_of_tag (hard_of_resists (resists_of_programmable hU) hD)

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end


