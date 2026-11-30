-- Prove2me | solution 1 for GlobalTheory.WeilVacMove.symplOH_fin_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:07:21.880649+00:00
-- url     : https://prove2.me/submissions/ed00e94a-0ee0-46a6-872e-7ab7e8eb9be4

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Theorems.hex_55.hex_d8.Thm_GlobalTheory_WeilVacMove_snd_symplOH
import Theorems.hex_a7.hex_44.Thm_GlobalTheory_WeilVacMove_fst_symplOH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {D : D7}
namespace GlobalTheory.WeilVacMove
theorem _root_.solution (S T : HSp D) (u v : WO S T) (hu : u.map (infPart D) = 0) (hv : v.map (finPart D) = 0) :
    symplOH S T u v = 0 ∧ symplOH S T v u = 0 :=
  ⟨Prod.ext (fst_symplOH S T u v (Or.inl hu)) (snd_symplOH S T u v (Or.inr hv)),
    Prod.ext (fst_symplOH S T v u (Or.inr hu)) (snd_symplOH S T v u (Or.inl hv))⟩
end GlobalTheory.WeilVacMove
