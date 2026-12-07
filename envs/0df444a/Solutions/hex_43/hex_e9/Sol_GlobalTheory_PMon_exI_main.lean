-- Prove2me | solution 1 for GlobalTheory.PMon.exI_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:37:08.969362+00:00
-- url     : https://prove2.me/submissions/82e6170d-c4ef-4fb2-a6c7-cc9a08b4581a

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_04.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltZerosUntiltFrobeniusDoubleSeriesStatement
import Definitions.hex_8d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisPlusSeriesWithThetaResiduesStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndependentFrobSolutionsCrisProof
import Theorems.hex_09.hex_a6.Thm_GlobalTheory_PMon_exI_of_ser_core
import Theorems.hex_c1.hex_dd.Thm_GlobalTheory_T_exists_BcrisPlus_series_with_theta_residues
import Theorems.hex_75.hex_9a.Thm_GlobalTheory_T_exists_tilt_zeros_untiltFrobeniusDoubleSeries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PSer TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.PMon
theorem _root_.solution : ExI := GlobalTheory.PMon.exI_of_ser_core GlobalTheory.T.exists_BcrisPlus_series_with_theta_residues GlobalTheory.T.exists_tilt_zeros_untiltFrobeniusDoubleSeries
end GlobalTheory.PMon
