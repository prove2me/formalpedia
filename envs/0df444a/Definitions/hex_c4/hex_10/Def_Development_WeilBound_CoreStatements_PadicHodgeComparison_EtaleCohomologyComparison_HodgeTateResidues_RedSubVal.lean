-- Prove2me | Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T20:33:22.301293+00:00
-- url     : https://prove2.me/theorems/c41050f0-491f-5747-9e36-a20ce63c43d1
-- title:
--   Red Sub Val
-- statement:
--   Definitions and structural lemmas for Red Sub Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/RedSubVal.lean

import Mathlib
import Definitions.hex_ee.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInJAlt
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.HT.Mul
open Pb
section SM
variable {R R' : Type} [CommRing R] [CommRing R'] {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {Φ : PDF R C} {Φ' : PDF R' C'}
  {σ : R →+* R'} (m : SMor Φ Φ' σ) {a₁ b₁ a₂ b₂ a₃ b₃ : IdF Φ.A} {a₁' b₁' a₂' b₂' a₃' b₃' : IdF Φ'.A}
  (h : MulOk a₁ b₁ a₂ b₂ a₃ b₃) (h' : MulOk a₁' b₁' a₂' b₂' a₃' b₃')
end SM
theorem sup_mul {B : Type} [CommRing B] {I J P N : Ideal B} (h : ∀ x ∈ I, ∀ y ∈ J, x * y ∈ P) {x y : B} (hx : x ∈ I ⊔ N)
    (hy : y ∈ J ⊔ N) : x * y ∈ P ⊔ N := by
  obtain ⟨a, ha, n, hn, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨b, hb, n', hn', rfl⟩ := Submodule.mem_sup.1 hy
  have : (a + n) * (b + n') = a * b + (a * n' + n * (b + n')) := by ring
  rw [this]
  exact Submodule.add_mem_sup (h a ha b hb) (add_mem (N.mul_mem_left _ hn') (N.mul_mem_right _ hn))
theorem mul_sup {B : Type} [CommRing B] {I P N : Ideal B} {c : B} (h : ∀ x ∈ I, c * x ∈ P) {x : B} (hx : x ∈ I ⊔ N) :
    c * x ∈ P ⊔ N := by
  obtain ⟨a, ha, n, hn, rfl⟩ := Submodule.mem_sup.1 hx
  rw [mul_add]
  exact Submodule.add_mem_sup (h a ha) (N.mul_mem_left _ hn)
section Base
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
theorem okm (c : b.R) {a a' s : ℕ} (h : a + a' = s) :
    MulOk (stdI Q (some (a : ℤ)) c) (stdI Q (some ((a : ℤ) + 1)) c) (stdI Q (some (a' : ℤ)) c) (stdI Q (some ((a' : ℤ) + 1)) c)
      (stdI Q (some (s : ℤ)) c) (stdI Q (some ((s : ℤ) + 1)) c) :=
  ⟨fun T _ _ hx hy => sup_mul (fun _ hx _ hy => (grOkQ Q h).aa T hx hy) hx hy,
    fun T _ _ hx hy => sup_mul (fun _ hx _ hy => (grOkQ Q h).ab T hx hy) hx hy,
    fun T _ _ hx hy => sup_mul (fun _ hx _ hy => (grOkQ Q h).ba T hx hy) hx hy⟩
theorem lem {t : b.R} (ht : t ∈ b.I) (c : b.R) {r r' k : ℕ} (h : r' ≤ r + k) :
    (idS (sP Q)).LeC (t ^ k) (stdI Q (some (r : ℤ)) c) (stdI Q (some (r' : ℤ)) c) :=
  fun T _ hx => mul_sup (fun _ hx => fil_mul_le ht h T.obj hx) hx
def shm {t : b.R} (ht : t ∈ b.I) (c : b.R) {r r' : ℕ} (k : ℕ) (h : r + k = r') :
    CH.Mor (sq (stdI Q (some (r : ℤ)) c) (stdI Q (some ((r : ℤ) + 1)) c)) (sq (stdI Q (some (r' : ℤ)) c) (stdI Q (some ((r' : ℤ) + 1)) c))
      (RingHom.id _) :=
  (idS (sP Q)).sqC (t ^ k) (lem Q ht c (r := r) (r' := r') (by omega)) (lem Q ht c (r := r + 1) (r' := r' + 1) (by omega))
def oneG : HG Q 0 0 :=
  (toSq (sFil Q ((0 : ℕ) : ℤ)) (sFil Q (((0 : ℕ) : ℤ) + 1)) fun T => T.obj.pdPow_zero).pull 0 (CH.oneH (sP Q).A)
end Base
section Red
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {I : Ideal A} {γ : DividedPowers I}
  {R : Type} [CommRing R] {I' : Ideal R} {γ' : DividedPowers I'} {κ' : O →+* R ⧸ I'} {l n : ℕ}
  {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (s : ℕ) (𝒱 : Set X.Opens) (d : RedIn γ' κ' γ l n)
  {Λ : Type} [CommRing Λ] (c : Λ →+* R) (lam : Λ →+* A) (hc : ∀ a, d.ρ (c a) = Ideal.Quotient.mk _ (lam a))
end Red
end CrystallineSemistableComparison.HT.Mul


