-- Prove2me | solution 1 for GlobalTheory.HeckeSplitAll.cut_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:20:22.731563+00:00
-- url     : https://prove2.me/submissions/ca6198e2-46f5-4ec0-9caa-566c0ef33800

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetNormOne
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_25.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitChar
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_98.Thm_Formalism_IndefR_Fin_U1_algebraMap_eq_mkE
import Theorems.hex_3a.hex_38.Thm_Formalism_IndefR_Fin_U1_mkE_add
import Theorems.hex_85.hex_ad.Thm_Formalism_IndefR_Fin_U1_smul_mkE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeSplitAll
variable {D : D7}
namespace GlobalTheory.HeckeSplitAll
theorem _root_.solution (δ : D.host.E) (ε a b : AF D.host.F) :
    algebraMap (AF D.host.F) (AE D) ε * pt δ a b + (1 - algebraMap (AF D.host.F) (AE D) ε) =
      pt δ (ε * a + (1 - ε)) (ε * b) := by
  rw [← map_one (algebraMap (AF D.host.F) (AE D)), ← map_sub, pt, pt, smul_mkE,
    algebraMap_eq_mkE δ (AF D.host.F) (1 - ε), mkE_add, add_zero]
end GlobalTheory.HeckeSplitAll
