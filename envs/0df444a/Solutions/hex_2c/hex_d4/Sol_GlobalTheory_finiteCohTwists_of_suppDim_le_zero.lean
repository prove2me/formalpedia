-- Prove2me | solution 1 for GlobalTheory.finiteCohTwists_of_suppDim_le_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:47:15.967275+00:00
-- url     : https://prove2.me/submissions/e5292440-08a1-4d7e-97f1-6f10b643dde8

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_24.hex_5d.Thm_GlobalTheory_isNoetherian_of_locallyOfFiniteType_field
import Theorems.hex_97.hex_16.Thm_GlobalTheory_isFinite_annihilatorSheaf
import Theorems.hex_2b.hex_d8.Thm_GlobalTheory_FiniteCohTwists_pushforward_of_isAffineHom
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_af.hex_cb.Thm_GlobalTheory_finiteCohTwists_of_isAffine_of_finite
import Theorems.hex_72.hex_2d.Thm_P2M_GlobalTheory_appTop_algebra_OfHom_f12e8b287be4
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {X : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ Sp k)
variable [LocallyOfFiniteType f] [CompactSpace X] {F : X.Modules} [IsFiniteQC F]
namespace GlobalTheory
theorem _root_.solution (h : suppDim F ≤ 0) :
    letI := algebraΓOfHom f
    FiniteCohTwists k F := by
  letI := algebraΓOfHom f
  have := isNoetherian_of_locallyOfFiniteType_field f
  have := isArtinianScheme_annihilatorSheaf h
  have := isFinite_annihilatorSheaf f h
  letI := algebraΓOfHom ((annihilatorSheaf F).subschemeι ≫ f)
  have : Module.Finite k Γ((annihilatorSheaf F).subscheme, ⊤) :=
    (((annihilatorSheaf F).subschemeι ≫ f).finite_appTop).comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  exact ((finiteCohTwists_of_isAffine_of_finite k (onAnnihilator F)).pushforward_of_isAffineHom
    (appTop_algebraΓOfHom _ f rfl)).of_iso (isoPushforwardOnAnnihilator F).symm
end GlobalTheory
