-- Prove2me | solution 1 for GlobalTheory.SlopeRec.zl_latCo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:16:38.618356+00:00
-- url     : https://prove2.me/submissions/e39c7405-e7f8-4a0a-97d6-4afca6eab96f

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodForm
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonnegOfMemCStarSet
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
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
variable [StarRing K]
namespace GlobalTheory.SlopeRec
theorem _root_.solution {b : Basis (Fin (cDim N)) K V} (h1 : toCo N = b.equivFun) (L : Submodule (𝓞 K) V) :
    zl (realize (Pi.basisFun K (Fin (cDim N))) (frameCo N)) (latCo N L) = zl (realize b (frameCo N)) L := by
  ext y
  have e : ∀ x, realize (Pi.basisFun K (Fin (cDim N))) (frameCo N) (toCo N x) = realize b (frameCo N) x := fun x => by
    rw [h1]; rfl
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (e x).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, e x⟩
end GlobalTheory.SlopeRec
