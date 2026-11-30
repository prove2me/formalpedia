-- Prove2me | Definitions.hex_b2.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_DefULift
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_DefULift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:15:21.56826+00:00
-- url     : https://prove2.me/theorems/b23a7812-8266-5fae-a50e-e08a76ecd2d6
-- title:
--   Def ULift
-- statement:
--   Definitions and structural lemmas for Def ULift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/DefULift.lean

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
import Definitions.hex_99.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_LocLemma
import Definitions.hex_58.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_InverseWeylLiftEqPair
import Definitions.hex_77.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_OddDiag
import Definitions.hex_1a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_HomBasic
import Definitions.hex_0d.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_BndRho
import Definitions.hex_30.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_BndOps
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
section SlopeTestRemainingChoices
variable {X : Type} [CommRing X] {g n : ℕ}
theorem sum_cmp {ι : Type} (s : Finset ι) (f : ι → DD X g) :
    (∑ i ∈ s, f i).a = ∑ i ∈ s, (f i).a ∧ (∀ j, (∑ i ∈ s, f i).ep j = ∑ i ∈ s, (f i).ep j) ∧
      (∀ j, (∑ i ∈ s, f i).ep' j = ∑ i ∈ s, (f i).ep' j) ∧ (∑ i ∈ s, f i).eta = ∑ i ∈ s, (f i).eta := by
  refine ⟨map_sum (AddMonoidHom.mk' DD.a DD.add_a) f s, fun j => ?_, fun j => ?_,
    map_sum (AddMonoidHom.mk' DD.eta DD.add_eta) f s⟩
  · exact map_sum (AddMonoidHom.mk' (fun x : DD X g => x.ep j) (fun x y => DD.add_ep x y j)) f s
  · exact map_sum (AddMonoidHom.mk' (fun x : DD X g => x.ep' j) (fun x y => DD.add_ep' x y j)) f s
def II (X : Type) [CommRing X] (g : ℕ) : Ideal (DD X g) where
  carrier := {x | x.a = 0 ∧ ∀ j, x.ep j = 0}
  add_mem' := by rintro x y ⟨a, b⟩ ⟨c, d⟩; exact ⟨by simp [a, c], fun j => by simp [b, d]⟩
  zero_mem' := ⟨rfl, fun _ => rfl⟩
  smul_mem' := by rintro c x ⟨a, b⟩; exact ⟨by simp [a], fun j => by simp [a, b]⟩
def P0 (x : DD X g) : Prop := (∀ j, x.ep j = 0) ∧ x.eta = 0
def P1 (x : DD X g) : Prop := x.a = 0 ∧ ∀ j, x.ep' j = 0
theorem zeroth_part_sum {ι : Type} (s : Finset ι) (f : ι → DD X g) (h : ∀ i, P0 (f i)) : P0 (∑ i ∈ s, f i) := by
  obtain ⟨-, he, -, ht⟩ := sum_cmp s f
  refine ⟨fun j => ?_, ?_⟩
  · rw [he j]
    exact Finset.sum_eq_zero fun i _ => (h i).1 j
  · rw [ht]
    exact Finset.sum_eq_zero fun i _ => (h i).2
theorem first_part_sum {ι : Type} (s : Finset ι) (f : ι → DD X g) (h : ∀ i, P1 (f i)) : P1 (∑ i ∈ s, f i) := by
  obtain ⟨ha, -, he, -⟩ := sum_cmp s f
  refine ⟨?_, fun j => ?_⟩
  · rw [ha]
    exact Finset.sum_eq_zero fun i _ => (h i).1
  · rw [he j]
    exact Finset.sum_eq_zero fun i _ => (h i).2 j
theorem product_zeroth_terms {x y : DD X g} (hx : P0 x) (hy : P0 y) : P0 (x * y) := by
  obtain ⟨xe, xt⟩ := hx
  obtain ⟨ye, yt⟩ := hy
  exact ⟨fun j => by simp [DD.mul_ep, xe, ye], by simp [DD.mul_eta, xe, ye, xt, yt]⟩
theorem product_first_partition {x y : DD X g} (hx : P1 x) (hy : P1 y) : P0 (x * y) := by
  obtain ⟨xa, xe⟩ := hx
  obtain ⟨ya, ye⟩ := hy
  exact ⟨fun j => by simp [DD.mul_ep, xa, ya], by simp [DD.mul_eta, xa, ya, xe, ye]⟩
theorem product_zeroth_first_parts {x y : DD X g} (hx : P0 x) (hy : P1 y) : P1 (x * y) := by
  obtain ⟨xe, xt⟩ := hx
  obtain ⟨ya, ye⟩ := hy
  exact ⟨by simp [DD.mul_a, ya], fun j => by simp [DD.mul_ep', ya, ye]⟩
theorem product_first_zeroth_parts {x y : DD X g} (hx : P1 x) (hy : P0 y) : P1 (x * y) := by
  obtain ⟨xa, xe⟩ := hx
  obtain ⟨ye, yt⟩ := hy
  exact ⟨by simp [DD.mul_a, xa], fun j => by simp [DD.mul_ep', xa, xe]⟩
def EE (X : Type) [CommRing X] (g n a : ℕ) : Subalgebra X (Matrix (Fin n) (Fin n) (DD X g)) where
  carrier := {Z | ∀ i j : Fin n, ((((i : ℕ) < a) ↔ ((j : ℕ) < a)) → P0 (Z i j)) ∧
    (¬ (((i : ℕ) < a) ↔ ((j : ℕ) < a)) → P1 (Z i j))}
  mul_mem' := by
    intro M N hM hN i j
    rw [Matrix.mul_apply]
    refine ⟨fun e => zeroth_part_sum _ _ fun c => ?_, fun e => first_part_sum _ _ fun c => ?_⟩
    · by_cases e' : ((i : ℕ) < a) ↔ ((c : ℕ) < a)
      · exact product_zeroth_terms ((hM i c).1 e') ((hN c j).1 (by tauto))
      · exact product_first_partition ((hM i c).2 e') ((hN c j).2 (by tauto))
    · by_cases e' : ((i : ℕ) < a) ↔ ((c : ℕ) < a)
      · exact product_zeroth_first_parts ((hM i c).1 e') ((hN c j).2 (by tauto))
      · exact product_first_zeroth_parts ((hM i c).2 e') ((hN c j).1 (by tauto))
  add_mem' := by
    intro M N hM hN i j
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨a1, a2⟩ := (hM i j).1 e
      obtain ⟨b1, b2⟩ := (hN i j).1 e
      exact ⟨fun k => by simp [a1, b1], by simp [a2, b2]⟩
    · obtain ⟨a1, a2⟩ := (hM i j).2 e
      obtain ⟨b1, b2⟩ := (hN i j).2 e
      exact ⟨by simp [a1, b1], fun k => by simp [a2, b2]⟩
  algebraMap_mem' := by
    intro c i j
    rw [Matrix.algebraMap_matrix_apply]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · split_ifs
      · exact ⟨fun _ => rfl, rfl⟩
      · exact ⟨fun _ => rfl, rfl⟩
    · rw [if_neg (by rintro rfl; exact e Iff.rfl)]
      exact ⟨rfl, fun _ => rfl⟩
variable {A : Type} [CommRing A] [Algebra A X] {a : ℕ}
end SlopeTestRemainingChoices


