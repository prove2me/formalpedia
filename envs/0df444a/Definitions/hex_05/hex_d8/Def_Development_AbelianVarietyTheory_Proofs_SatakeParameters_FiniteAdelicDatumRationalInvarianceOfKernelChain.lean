-- Prove2me | Definitions.hex_05.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicDatumRationalInvarianceOfKernelChain
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicDatumRationalInvarianceOfKernelChain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:54:46.763043+00:00
-- url     : https://prove2.me/theorems/05d856a6-aaf2-5f05-bf6b-829dda7428ba
-- title:
--   Finite Adelic Datum Rational Invariance Of Kernel Chain
-- statement:
--   Definitions and structural lemmas for Finite Adelic Datum Rational Invariance Of Kernel Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteAdelicDatumRationalInvarianceOfKernelChain.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_f6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalUnitaryOrthonormalCoordsIsColumnIsometryStatement
import Definitions.hex_8a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointLatticeMovedRationalIsometryStatement
import Definitions.hex_9e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointFramesMoveRationalIsometryStatement
import Definitions.hex_01.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelPrimeFunctionalsMoveRationalIsometryStatement
import Definitions.hex_ee.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalChangeIntertwinesRationalIsometriesStatement
import Definitions.hex_fe.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixStepDatumEquivariantRationalUnitaryStatement
import Definitions.hex_24.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FirstCoupledStepDatumRationalUnitaryEquivariantStatement
import Definitions.hex_e9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumEquivariantRationalUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
namespace GlobalTheory.RatPt
end GlobalTheory.RatPt
end


