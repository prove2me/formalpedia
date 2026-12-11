-- Prove2me | solution 1 for CompanionTheory.PfDual.fewEquations_of_fewEqSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:35:51.604434+00:00
-- url     : https://prove2.me/submissions/af7179ed-7842-42a0-ad7d-e612859de3f8

import Mathlib
import Definitions.hex_e3.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneFormMapEqKaehlerDifferentialMap
import Definitions.hex_97.hex_44.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FewEquationsStatementStatement
import Definitions.hex_f9.hex_7f.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_DualAbelianSchemes_FewEqBridge
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_92.hex_8e.Thm_GlobalTheory_CompanionTheory_Hodge_FormBC_exists_grp
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
open GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open CompanionTheory CompanionTheory.PfDual
namespace CompanionTheory.PfDual
theorem _root_.solution (hF : FewEqSt) (hLe : H1StructureDimLe) : FewEquations := by
  intro R _ _ _ A _ g hab hsm M hM I hI hJ
  refine hF R A.left A.hom g hab.smooth hab.proper ?_ M hM I hI hJ
  intro X' s' φ hP
  obtain ⟨_, hab', hsm'⟩ := GlobalTheory.CompanionTheory.Hodge.FormBC.exists_grp A g hab hsm s' φ hP
  exact hLe _ (Over.mk s') g hab' hsm'
end CompanionTheory.PfDual
