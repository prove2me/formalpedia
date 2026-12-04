-- Prove2me | solution 1 for GlobalTheory.LevelProduct.finSw_fE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:20:41.447377+00:00
-- url     : https://prove2.me/submissions/f72da82e-16b0-438a-ade1-0a1601cdb840

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
import Theorems.hex_06.hex_2c.Thm_Formalism_L2_DIV_idemAd_neg
import Theorems.hex_cc.hex_b6.Thm_Formalism_L2_DIV_idemAd_pos
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
open GlobalTheory GlobalTheory.LevelProduct
variable {D : D7}
namespace GlobalTheory.LevelProduct
theorem _root_.solution (v : HeightOneSpectrum (𝓞 D.host.F)) : finSw D (fE D v) = (phi D v : Formalism.IndefR.Lev.EAf D) := by
  obtain ⟨α, h, h1, h0⟩ := epsF_spec (D := D) v
  have hα : α = ((idemAd (F := D.host.F) fun w => w = v : _) : _) := FiniteAdeleRing.ext _ fun w => by
    by_cases hw : w = v
    · subst hw
      exact h1.trans (idemAd_pos (F := D.host.F) (P := fun w' => w' = w) (v := w) rfl).symm
    · exact (h0 w hw).trans (idemAd_neg (F := D.host.F) (P := fun w' => w' = v) (v := w) hw).symm
  unfold fE
  rw [h, hα]
  rfl
end GlobalTheory.LevelProduct
