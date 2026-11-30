-- Prove2me | solution 1 for GlobalTheory.ExtField.ordFrac_eq_valuation_inv_of_isLocalization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:05:19.76994+00:00
-- url     : https://prove2.me/submissions/c6b7b773-1d9e-45b3-a49e-607e38e37f46

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Theorems.hex_13.hex_d0.Thm_GlobalTheory_ordFrac_unit_mul_zpow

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
omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A L] in
private theorem valuation_algebraMap_le_one (a : A) : P.valuation L (algebraMap A L a) ≤ 1 := by
  obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj P.asIdeal.primeCompl a
  have h₁ := congrArg (fun y => P.valuation L (algebraMap A L y)) h
  simp only [map_mul, ← IsScalarTower.algebraMap_apply] at h₁
  rw [(HeightOneSpectrum.valuation_eq_one_iff_notMem P).mpr s.2, mul_one] at h₁
  rw [h₁]
  exact P.valuation_le_one r
omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A L] in
private theorem valuation_algebraMap_unit (u : Aˣ) : P.valuation L (algebraMap A L u) = 1 := by
  refine eq_one_of_one_le_mul_left (valuation_algebraMap_le_one (L := L) P A (u : A))
    (valuation_algebraMap_le_one (L := L) P A (u⁻¹ : Aˣ)) ?_
  rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
omit [IsFractionRing A L] in
private theorem valuation_algebraMap_irreducible {ϖ : A} (hϖ : Irreducible ϖ) :
    P.valuation L (algebraMap A L ϖ) = WithZero.exp (-1) := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer' L
  have hπ' : P.valuation L (algebraMap A L (algebraMap S A π)) = WithZero.exp (-1) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact hπ
  have h₀ : algebraMap S A π ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hπ'
    exact WithZero.exp_ne_zero hπ'.symm
  obtain ⟨k, u, hu⟩ := eq_unit_mul_pow_irreducible h₀ hϖ
  rw [hu, map_mul, map_mul, valuation_algebraMap_unit, one_mul, map_pow, map_pow] at hπ'
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, ← WithZero.exp_zero, WithZero.exp_inj] at hπ'
    omega
  have h₁ : P.valuation L (algebraMap A L ϖ) ≠ 0 := by
    intro h
    rw [h, zero_pow hk] at hπ'
    exact WithZero.exp_ne_zero hπ'.symm
  rw [← WithZero.exp_log h₁, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hπ'
  rw [← WithZero.exp_log h₁, WithZero.exp_inj]
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hπ' with h | h
  · exact h.2
  · omega
end Valuation
section Semilocal
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
  (L : Type*) [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R S L]
variable [Fintype (HeightOneSpectrum S)]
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
variable {S : Type*} [CommRing S] [IsDedekindDomain S] {L : Type*} [Field L] [Algebra S L]
  [IsFractionRing S L] (P : HeightOneSpectrum S)
  (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra S A]
  [IsLocalization.AtPrime A P.asIdeal] [Algebra A L] [IsScalarTower S A L] [IsFractionRing A L]
namespace GlobalTheory.ExtField
theorem _root_.solution (x : L) :
    Ring.ordFrac A x = (P.valuation L x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible A
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hϖ hx
  rw [Units.smul_def, Algebra.smul_def, ordFrac_unit_mul_zpow hϖ, map_mul, map_zpow₀,
    valuation_algebraMap_unit, valuation_algebraMap_irreducible P A hϖ, one_mul,
    ← WithZero.exp_zsmul, ← WithZero.exp_neg]
  simp
end GlobalTheory.ExtField
