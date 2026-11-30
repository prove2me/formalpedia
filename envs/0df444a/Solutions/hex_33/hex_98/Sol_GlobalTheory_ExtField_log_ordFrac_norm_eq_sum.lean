-- Prove2me | solution 1 for GlobalTheory.ExtField.log_ordFrac_norm_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:30:57.495359+00:00
-- url     : https://prove2.me/submissions/ed84a7ac-5623-4d84-bfb5-a26867af7144

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Theorems.hex_6f.hex_d6.Thm_GlobalTheory_ExtField_faithfulSMul_of_tower
import Theorems.hex_9f.hex_2d.Thm_GlobalTheory_ExtField_log_ordFrac_eq_neg_log_valuation
import Theorems.hex_af.hex_6e.Thm_GlobalTheory_ExtField_not_isField_of_finite
import Theorems.hex_56.hex_47.Thm_GlobalTheory_ExtField_finrank_field_pos
import Theorems.hex_46.hex_87.Thm_GlobalTheory_SignedLengthLogDet_ordFrac_algebraMap_eq_exp
import Theorems.hex_41.hex_2c.Thm_GlobalTheory_addVal_localization_ne_top
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_addVal_norm_eq_sum
import Theorems.hex_d1.hex_9f.Thm_GlobalTheory_isDiscreteValuationRing_localization_of_isDedekindDomain
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_ordFrac_algebraMap_eq_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Module IsDiscreteValuationRing IsDedekindDomain TensorProduct Pointwise
universe u v
namespace GlobalTheory
namespace ExtField
section Local
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  {L : Type*} [Field L] [Algebra A L] [IsFractionRing A L]
  [Algebra R A] [IsLocalHom (algebraMap R A)] [Algebra K L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R A L]
  {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
end Local
section Kernel
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {V : Type*} [AddCommGroup V] [Module K V]
  {ι : Type*}
end Kernel
section Scale
variable {R K V ι : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V]
end Scale
section Free
variable (R S : Type*) [CommRing R] [Nontrivial R] [AddCommGroup S] [Module R S]
  [Module.Free R S] [Module.Finite R S] (Q : Type*) [AddCommGroup Q] [Module R Q]
end Free
section Valuation
variable {S : Type*} [CommRing S] [IsDedekindDomain S] {L : Type*} [Field L] [Algebra S L]
  [IsFractionRing S L] (P : HeightOneSpectrum S)
  (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra S A]
  [IsLocalization.AtPrime A P.asIdeal] [Algebra A L] [IsScalarTower S A L] [IsFractionRing A L]
end Valuation
section Semilocal
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
  (L : Type*) [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R S L]
omit [Module.Finite R S] in
variable {S} in
private theorem exists_algebra_localization (P : HeightOneSpectrum S) :
    ∃ _ : Algebra (Localization.AtPrime P.asIdeal) L,
      IsScalarTower S (Localization.AtPrime P.asIdeal) L ∧
      IsScalarTower R (Localization.AtPrime P.asIdeal) L ∧
      IsFractionRing (Localization.AtPrime P.asIdeal) L := by
  have hu : ∀ y : P.asIdeal.primeCompl, IsUnit (algebraMap S L y) := fun y =>
    IsLocalization.map_units L ⟨y.1, P.asIdeal.primeCompl_le_nonZeroDivisors y.2⟩
  letI : Algebra (Localization.AtPrime P.asIdeal) L := (IsLocalization.lift hu).toAlgebra
  have h₁ : IsScalarTower S (Localization.AtPrime P.asIdeal) L :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp hu).symm
  refine ⟨inferInstance, h₁, IsScalarTower.of_algebraMap_eq fun r => ?_,
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.asIdeal.primeCompl _ L⟩
  rw [IsScalarTower.algebraMap_apply R S (Localization.AtPrime P.asIdeal),
    ← IsScalarTower.algebraMap_apply S, ← IsScalarTower.algebraMap_apply]
variable {S} in
private theorem dvr_localization (P : HeightOneSpectrum S) :
    IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S P.ne_bot _
variable [Fintype (HeightOneSpectrum S)]
private theorem log_ordFrac_norm_algebraMap {x : S} (hx : x ≠ 0) :
    WithZero.log (Ring.ordFrac R (Algebra.norm K (algebraMap S L x))) =
      ∑ P : HeightOneSpectrum S,
        (P.asIdeal.inertiaDeg R : ℤ) * -WithZero.log (P.valuation L (algebraMap S L x)) := by
  have := faithfulSMul_of_tower R K S L
  let e := HeightOneSpectrum.equivMaximalSpectrum (not_isField_of_finite R K S L)
  letI : Fintype (MaximalSpectrum S) := Fintype.ofEquiv _ e
  have := isDiscreteValuationRing_localization_of_isDedekindDomain R (S := S)
  have h := addVal_norm_eq_sum R (fun n : MaximalSpectrum S => Localization.AtPrime n.asIdeal) x
  rw [← e.sum_comp] at h
  have key : ∀ P : HeightOneSpectrum S, ∃ m : ℕ,
      addVal (Localization.AtPrime (e P).asIdeal) (algebraMap S _ x) = m ∧
        -WithZero.log (P.valuation L (algebraMap S L x)) = m := by
    intro P
    obtain ⟨_, _, _, _⟩ := exists_algebra_localization R L P
    have := dvr_localization P
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (addVal_localization_ne_top R
      (fun n : MaximalSpectrum S => Localization.AtPrime n.asIdeal)
      (mem_nonZeroDivisors_of_ne_zero hx) (e P))
    refine ⟨m, hm.symm, ?_⟩
    have hm₁ : addVal (Localization.AtPrime P.asIdeal) (algebraMap S _ x) = m := hm.symm
    rw [← log_ordFrac_eq_neg_log_valuation P (Localization.AtPrime P.asIdeal),
      IsScalarTower.algebraMap_apply S (Localization.AtPrime P.asIdeal) L,
      ordFrac_algebraMap_eq_exp hm₁, WithZero.log_exp]
  choose m hm hm' using key
  simp only [hm] at h
  norm_cast at h
  rw [Algebra.norm_localization R (nonZeroDivisors R), ordFrac_algebraMap_eq_exp h,
    WithZero.log_exp]
  push_cast
  exact Finset.sum_congr rfl fun P _ => by rw [hm', mul_comm]; rfl
variable {R K S L}
variable {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorRing F]
end Semilocal
end ExtField
example {K L : Type*} [Field K] [Field L] [Algebra K L] {a : L} (ha : a ≠ 0) :
    ∃ W₀ : Submodule K (K × K), W₀ ≠ ⊥ ∧ W₀ ≠ ⊤ ∧ LinearMap.ker ((LinearMap.pi fun _ : Fin 1 =>
      (LinearMap.fst K K K).smulRight a).liftBaseChange L) = W₀.baseChange L := by
  refine ⟨LinearMap.ker (LinearMap.fst K K K), ?_, ?_, ?_⟩
  · rw [Submodule.ne_bot_iff]
    exact ⟨(0, 1), rfl, by simp⟩
  · intro h
    simpa using (h ▸ Submodule.mem_top : (1, 0) ∈ LinearMap.ker (LinearMap.fst K K K))
  · refine ExtField.ker_liftBaseChange_eq_of_finrank_le _ (fun x hx => ?_) ?_
      (θ := fun _ => (1, 0)) (by simpa using ha)
    · funext i
      simpa [ha] using hx
    · rw [((LinearMap.fst K K K).quotKerEquivOfSurjective LinearMap.fst_surjective).finrank_eq]
      simp
end GlobalTheory
end

set_option autoImplicit false
open Module IsDiscreteValuationRing IsDedekindDomain TensorProduct Pointwise
universe u v
open GlobalTheory
open GlobalTheory.ExtField
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
  (L : Type*) [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R S L]
variable [Fintype (HeightOneSpectrum S)]
variable {L}
namespace GlobalTheory.ExtField
theorem _root_.solution {x : L} (hx : x ≠ 0) :
    WithZero.log (Ring.ordFrac R (Algebra.norm K x)) =
      ∑ P : HeightOneSpectrum S,
        (P.asIdeal.inertiaDeg R : ℤ) * -WithZero.log (P.valuation L x) := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (finrank_field_pos R K S L)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  have hb₀ : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha₀ : a ≠ 0 := by
    rintro rfl
    simp at hx
  have hb₁ : algebraMap S L b ≠ 0 := by simpa using hb₀
  have ha₁ : algebraMap S L a ≠ 0 := by simpa using ha₀
  rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, map_mul, map_inv₀,
    WithZero.log_mul (by simpa using ha₀) (by simpa using hb₀), WithZero.log_inv,
    log_ordFrac_norm_algebraMap R K S L ha₀, log_ordFrac_norm_algebraMap R K S L hb₀,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [map_mul, map_inv₀, WithZero.log_mul (by simpa using ha₀) (by simpa using hb₀),
    WithZero.log_inv]
  ring
end GlobalTheory.ExtField
