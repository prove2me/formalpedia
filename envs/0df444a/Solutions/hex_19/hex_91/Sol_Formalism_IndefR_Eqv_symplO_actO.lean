-- Prove2me | solution 1 for Formalism.IndefR.Eqv.symplO_actO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:47:12.956527+00:00
-- url     : https://prove2.me/submissions/bcf56ba3-1b82-48c0-88f0-bb44ef506751

import Definitions.hex_fa.hex_2e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FuncSt
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_08.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsThetaFunOPull
import Theorems.hex_28.hex_57.Thm_Formalism_IndefR_Datum_Brg_bridgeSmall
import Theorems.hex_7c.hex_f8.Thm_Formalism_L2_Theta_sympl_actHom
import Theorems.hex_16.hex_63.Thm_P2M_Formalism_IndefR_Datum_Brg_bridgeLarge__569dd9d93e59


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (S T : HSp D) (g : GA D S) (h : GA D T) (x y : WO S T) :
    symplO S T (actO S T g h x) (actO S T g h y) = symplO S T x y := by
  rcases le_or_gt S.rank T.rank with hr | hr
  · obtain ⟨h1, h2⟩ := Brg.bridgeSmall S T hr
    rw [h1, h1, h2, h2, sympl_actHom]
  · obtain ⟨h1, h2⟩ := Brg.bridgeLarge' S T hr
    rw [h1, h1, h2, h2, sympl_actHom]
end Formalism.IndefR.Eqv
