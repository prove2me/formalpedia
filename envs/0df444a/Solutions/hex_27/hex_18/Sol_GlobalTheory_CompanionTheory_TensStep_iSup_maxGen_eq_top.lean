-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TensStep.iSup_maxGen_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:17:14.701847+00:00
-- url     : https://prove2.me/submissions/c480cac0-106e-47f6-8b3e-55464e4ba0b5

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_ca.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_HermitianCharacters_CharacteristicIdentity
import Definitions.hex_33.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTensorDecomposition
import Theorems.hex_e7.hex_57.Thm_GlobalTheory_CompanionTheory_TensStep_ker_aeval_prod_le
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensStep
open GlobalTheory.CompanionTheory.Inh.CharId Formalism.REAL CompanionTheory.RgExh
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.TensStep
theorem _root_.solution {ι : Type*} [Fintype ι] (T : Module.End ℂ W) (a : ι → ℂ) (K : ℕ)
    (h : (aeval T (∏ s, (X - C (a s)))) ^ K = 0) : ⨆ s, T.maxGenEigenspace (a s) = ⊤ := by
  classical
  let q : ℂ[X] := ∏ z ∈ univ.image a, (X - C z)
  have hd : (∏ s, (X - C (a s)) : ℂ[X]) ∣ q ^ (Fintype.card ι) := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun s _ =>
      Finset.dvd_prod_of_mem (fun z => X - C z) (mem_image_of_mem a (mem_univ s))
  obtain ⟨r, hr⟩ := pow_dvd_pow_of_dvd hd K
  have h0 : aeval T (∏ z ∈ univ.image a, (X - C z) ^ (Fintype.card ι * K)) = 0 := by
    rw [Finset.prod_pow, pow_mul]
    change aeval T ((q ^ Fintype.card ι) ^ K) = 0
    rw [hr, map_mul, map_pow, h, zero_mul]
  have hk := ker_aeval_prod_le T (univ.image a) (Fintype.card ι * K)
  rw [h0, LinearMap.ker_zero] at hk
  rw [eq_top_iff]
  refine hk.trans (iSup₂_le fun z hz => ?_)
  obtain ⟨s, _, rfl⟩ := mem_image.mp hz
  exact le_iSup (fun s => T.maxGenEigenspace (a s)) s
end GlobalTheory.CompanionTheory.TensStep
