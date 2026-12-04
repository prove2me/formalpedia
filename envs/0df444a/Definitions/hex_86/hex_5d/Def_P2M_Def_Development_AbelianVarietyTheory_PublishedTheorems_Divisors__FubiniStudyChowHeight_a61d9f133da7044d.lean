-- Prove2me | Definitions.hex_86.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FubiniStudyChowHeight_a61d9f133da7044d
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FubiniStudyChowHeight_a61d9f133da7044d
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T08:25:04.013096+00:00
-- url     : https://prove2.me/theorems/865d45f7-5f43-5f53-8b3a-31b5124f9941
-- title:
--   Fubini Study Chow Height
-- statement:
--   Definitions and structural lemmas for Fubini Study Chow Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/FubiniStudyChowHeight.lean

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_coord
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.Published
def FubiniStudyChowHeight : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N e δ : ℕ) (Y : Scheme.{0}) [IsIntegral Y]
    (i : Y ⟶ PSpace (𝓞 K) N) [IsClosedImmersion i], GlobalTheory.IsArithVar (i ≫ PSpace.str (𝓞 K) N) e →
    ∀ (A : (𝓞 K →+* ℂ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hA : ∀ σ, (A σ).det ≠ 0)
      (hc : ∀ σ, ∃ U ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ,
        A ((starRingEnd ℂ).comp σ) = (A σ).map (starRingEnd ℂ) * U)
      (f : MvPolynomial (Fin (e + 1) × Fin (N + 1)) K),
      IsChowFormInt (((i (genericPoint Y) : ProjectiveSpectrum
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (𝓞 K))).asHomogeneousIdeal.toIdeal).map
          (MvPolynomial.map (algebraMap (𝓞 K) K))) e δ f →
      ((GlobalTheory.HermLB.fs (PSpace.str (𝓞 K) N) (GlobalTheory.ProjSpace.O1_isLB (𝓞 K) N) (GlobalTheory.ProjSpace.coord (𝓞 K) N)
          (GlobalTheory.ProjSpace.iSup_nonzeroLocus_coord (𝓞 K) N) A hA hc).pull i rfl).IsSelfInter
        ((Module.finrank ℚ K : ℝ) * formHeight δ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
          (fun σ => A (σ.comp (algebraMap (𝓞 K) K))) f)
end GlobalTheory.Published
end


