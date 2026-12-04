-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.locUnr_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:21:15.697122+00:00
-- url     : https://prove2.me/submissions/bb04c082-3dc5-43bc-beca-9f9a1a3eda56

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_78.hex_77.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnr
import Theorems.hex_0a.hex_97.Thm_Formalism_FrobeniusOrbits_Eta_split_or_inert
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_14.hex_62.Thm_GlobalTheory_KFinLoc_split_or_inert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (h₁ : LocUnrSplit) (h₂ : LocUnrInert) : LocUnr := fun F E _ _ _ _ _ σ B n Y r s hB hY χ hχ hr K e hK he v =>
  (GlobalTheory.KFinLoc.split_or_inert F E σ B hB v).elim (h₁ F E σ B n Y r s hB hY χ hχ hr K e hK he v)
    (h₂ F E σ B n Y r s hB hY χ hχ hr K e hK he v)
end GlobalTheory.ThK.Dbl
