-- Prove2me | solution 1 for GlobalTheory.LatticePeriodEtaProof.latticePeriodEta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:55.387366+00:00
-- url     : https://prove2.me/submissions/5bf8cb95-0d09-4742-883a-7dc9b03fd7ef

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_95.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Jacobi
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeDiscriminantEqWeierstrassDiscr
import Theorems.hex_27.hex_70.Thm_GlobalTheory_LatticePeriodEtaProof_discrEta
import Theorems.hex_27.hex_83.Thm_GlobalTheory_LatticePeriodEtaProof_areaEq
import Theorems.hex_a2.hex_65.Thm_GlobalTheory_LatticePeriodEtaProof_periodEta
import Theorems.hex_13.hex_e9.Thm_GlobalTheory_LatticePeriodEtaProof_discrScale
import Theorems.hex_5e.hex_4f.Thm_GlobalTheory_LatticePeriodEtaProof_agreePeriodPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticePeriodEtaProof
open Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement
open scoped UpperHalfPlane
namespace GlobalTheory.LatticePeriodEtaProof
theorem _root_.solution : LatticePeriodEta :=
  ⟨discrEta, areaEq, periodEta, discrScale, agreePeriodPair⟩
end GlobalTheory.LatticePeriodEtaProof
