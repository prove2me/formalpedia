-- Prove2me | solution 1 for GlobalTheory.AcrisMuBound.dividedPower_mem_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:48.428313+00:00
-- url     : https://prove2.me/submissions/e9f12acb-bf6c-44e1-afa4-4ada2a618d36

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZero
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_d8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationBoundOfPrimePowDvdMuPowAcris
import Theorems.hex_b5.hex_5f.Thm_GlobalTheory_AcrisMuBound_mem_of_theta
import Theorems.hex_27.hex_bc.Thm_GlobalTheory_AcrisMuBound_pow_le_Iw
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.AcrisMuBound
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.AcrisMuBound
theorem _root_.solution {ϖ : OCb l} (hϖ : ϖ.untilt = (l : Per.OC l)) (x : Per.Ainf l) (k : ℕ)
    (y : Per.AinfP l) (hx : Per.θ l x = 0)
    (hk : ((k.factorial : ℕ) : Per.AinfP l) * y = algebraMap (Per.Ainf l) (Per.AinfP l) x ^ k) :
    y ∈ Qs ϖ := by
  have hxI := mem_of_theta hϖ hx
  have he : (l - 1) * k.factorial.factorization l ≤ k := by
    have := sub_one_mul_padicValNat_factorial (p := l) k
    rw [← Nat.factorization_def _ hl.out] at this
    omega
  set e := k.factorial.factorization l
  set r := k.factorial / l ^ e
  have hkr : l ^ e * r = k.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hr : ¬ l ∣ r := Nat.not_dvd_ordCompl hl.out k.factorial_ne_zero
  have hru : IsUnit (r : ℤ_[l]) := PadicInt.isUnit_iff.2
    (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hl.out).2 hr))
  obtain ⟨w, hw⟩ := hru.exists_left_inv
  refine ⟨e, algebraMap ℤ_[l] (Ainf l) w * x ^ k, ?_, ?_⟩
  · refine Ideal.mul_mem_left _ _ ?_
    have h1 : x ^ k ∈ (Ideal.span {(l : Ainf l)} ⊔ Ideal.span {WittVector.teichmuller l ϖ}) ^ ((l - 1) * e) :=
      Ideal.pow_le_pow_right he (Ideal.pow_mem_pow hxI k)
    rw [pow_mul] at h1
    exact Ideal.pow_right_mono (pow_le_Iw ϖ) e h1
  · have h1 : (algebraMap ℤ_[l] (Ainf l) w) * (r : Ainf l) = 1 := by
      rw [← map_natCast (algebraMap ℤ_[l] (Ainf l)), ← map_mul, hw, map_one]
    have h2 := congrArg (algebraMap (Per.Ainf l) (Per.AinfP l)) h1
    rw [map_mul, map_one, map_natCast] at h2
    rw [map_mul, map_pow, ← hk, ← hkr]
    push_cast
    linear_combination (-(l : Per.AinfP l) ^ e * y) * h2
end GlobalTheory.AcrisMuBound
