-- Prove2me | solution 1 for GlobalTheory.TateUnr.intValuation_intNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:55:57.502883+00:00
-- url     : https://prove2.me/submissions/95d31933-f22f-4bf4-996c-49a419d8849a

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_36.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAbsNormProduct
import Theorems.hex_e1.hex_19.Thm_GlobalTheory_TateUnr_liesOver_of_under
import Theorems.hex_15.hex_7e.Thm_GlobalTheory_TateUnr_eq_exp_of_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_1c.Thm_GlobalTheory_CMPrimeIdele_eq_of_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
noncomputable section
open GlobalTheory GlobalTheory.TateUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TateUnr
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} (h : w.under (𝓞 F) = v)
    (a : 𝓞 E) (ha : a ∈ w.asIdeal) (ha2 : a ∉ w.asIdeal ^ 2)
    (hao : ∀ w' : HeightOneSpectrum (𝓞 E), w'.under (𝓞 F) = v → w' ≠ w → a ∉ w'.asIdeal) :
    v.intValuation (Algebra.intNorm (𝓞 F) (𝓞 E) a) = WithZero.exp (-(w.asIdeal.inertiaDeg (𝓞 F) : ℤ)) := by
  classical
  haveI := liesOver_of_under h
  haveI := w.isMaximal
  haveI := v.isMaximal
  set f := w.asIdeal.inertiaDeg (𝓞 F)
  obtain ⟨J, hJ⟩ : w.asIdeal ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 ha)
  have hspan : Ideal.span {Algebra.intNorm (𝓞 F) (𝓞 E) a} = v.asIdeal ^ f * Ideal.relNorm (𝓞 F) J := by
    rw [← Ideal.relNorm_singleton, hJ, map_mul, Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal v.asIdeal]
  have hJw : ¬ J ≤ w.asIdeal := fun hle => ha2 (by
    have : Ideal.span {a} ≤ w.asIdeal ^ 2 := by rw [hJ, sq]; exact Ideal.mul_mono_right hle
    exact (Ideal.span_singleton_le_iff_mem _).1 this)
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ
    exact ha2 (hJ ▸ zero_mem _)
  have hnot : ¬ Ideal.relNorm (𝓞 F) J ≤ v.asIdeal := by
    intro hle
    rw [← Ideal.prod_normalizedFactors_eq_self hJ0, map_multiset_prod] at hle
    obtain ⟨Q, hQ, hQle⟩ := (Ideal.IsPrime.multiset_prod_map_le _ v.isPrime).1 hle
    have hQ0 : Q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQ
    have hQ' := (Ideal.mem_normalizedFactors_iff hJ0).1 hQ
    haveI : Q.IsPrime := hQ'.1
    haveI : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ0 hQ'.1
    rw [Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 F))] at hQle
    have hPv : Q.under (𝓞 F) = v.asIdeal :=
      (inferInstance : (Q.under (𝓞 F)).IsMaximal).eq_of_le v.isPrime.ne_top (v.isPrime.le_of_pow_le hQle)
    let w' : HeightOneSpectrum (𝓞 E) := ⟨Q, hQ'.1, hQ0⟩
    have hw' : w'.under (𝓞 F) = v := HeightOneSpectrum.ext (by rw [HeightOneSpectrum.under_asIdeal]; exact hPv)
    by_cases hne : w' = w
    · exact hJw (by rw [← hne]; exact hQ'.2)
    · refine hao w' hw' hne ?_
      have : Ideal.span {a} ≤ Q := by rw [hJ]; exact (Ideal.mul_le_inf.trans inf_le_right).trans hQ'.2
      exact (Ideal.span_singleton_le_iff_mem _).1 this
  refine eq_exp_of_le ((HeightOneSpectrum.intValuation_le_pow_iff_mem _ _ _).2 ?_) ?_
  · have : Ideal.span {Algebra.intNorm (𝓞 F) (𝓞 E) a} ≤ v.asIdeal ^ f := by
      rw [hspan]; exact Ideal.mul_le_inf.trans inf_le_left
    exact (Ideal.span_singleton_le_iff_mem _).1 this
  · rw [HeightOneSpectrum.intValuation_le_pow_iff_mem]
    intro hmem
    have hle : Ideal.span {Algebra.intNorm (𝓞 F) (𝓞 E) a} ≤ v.asIdeal ^ (f + 1) :=
      (Ideal.span_singleton_le_iff_mem _).2 hmem
    rw [hspan, ← Ideal.dvd_iff_le, pow_succ] at hle
    have hv0 : v.asIdeal ^ f ≠ 0 := pow_ne_zero _ v.ne_bot
    exact hnot (Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_left hv0).1 hle))
end GlobalTheory.TateUnr
