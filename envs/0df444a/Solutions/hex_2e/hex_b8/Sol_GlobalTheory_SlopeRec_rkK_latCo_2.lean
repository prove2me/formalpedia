-- Prove2me | solution 2 for GlobalTheory.SlopeRec.rkK_latCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:25:42.467027+00:00
-- url     : https://prove2.me/submissions/eb78f37b-4c84-425c-bee8-76939f992689

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodForm
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonnegOfMemCStarSet
import Theorems.hex_60.hex_a0.Thm_GlobalTheory_SlopeRec_toCo_bijective
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.SlopeRec
open NumberField IsDedekindDomain Module GlobalTheory.AllWt GlobalTheory.CompHt Formalism.HN Formalism.HermitianLatticesTheory
open scoped ENNReal
variable {K V W : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable (N : (K →+* ℂ) → V → ℝ) (N' : (K →+* ℂ) → W → ℝ)
variable {N N'}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
omit [NumberField K]
namespace GlobalTheory.SlopeRec
theorem _root_.solution (h : HasGram N) (L : Submodule (𝓞 K) V) : rkK (latCo N L) = rkK L := by
  have e : Submodule.span K (latCo N L : Set _) = (Submodule.span K (L : Set V)).map (toCo N) := by
    rw [Submodule.map_span]; rfl
  rw [rkK, rkK, e]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (toCo_bijective h).1 _)).symm
end GlobalTheory.SlopeRec
