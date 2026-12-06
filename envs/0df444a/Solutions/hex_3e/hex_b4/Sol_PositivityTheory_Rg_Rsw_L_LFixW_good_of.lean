-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.good_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:13:45.18649+00:00
-- url     : https://prove2.me/submissions/81a7c5a8-1a7f-47b9-a296-1b4e469764cd

import Definitions.hex_b8.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWD
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_e4.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWA
import Theorems.hex_7c.hex_60.Thm_PositivityTheory_Rg_Rsw_L_LFixW_offS_sub_idem
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_4f.hex_ac.Thm_PositivityTheory_Rg_Rsw_L_LFixW_intOff_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix TensorProduct
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.AdelicU
  GlobalTheory.MixModel GlobalTheory.StdUnn Filter MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
variable {D : D7} {S : Finset (Pl D)} {e : AE D} {a b : ℕ}
namespace PositivityTheory.Rg.Rsw.L.LFixW
theorem _root_.solution (he : IsIdem S e) {Φ : Mx D a b → ℂ} (hs : ∀ x, ¬ IntOff S x → Φ x = 0)
    (ht : ∀ x z, OffM S z → Φ (x + z) = Φ x) : Good S e Φ := by
  intro x
  split_ifs with h
  · have hz : OffM S (x - e • x) := fun i j => by
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact offS_sub_idem he ((intOff_iff x).1 h i j)
    have := ht (e • x) (x - e • x) hz
    rw [add_sub_cancel] at this
    exact this
  · exact hs x h
end PositivityTheory.Rg.Rsw.L.LFixW
