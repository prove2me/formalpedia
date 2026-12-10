-- Prove2me | Definitions.hex_a5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovedVacuumInvariantUnderStdLatticeStabilizers
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovedVacuumInvariantUnderStdLatticeStabilizers
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T14:14:29.853225+00:00
-- url     : https://prove2.me/theorems/a5714abf-0839-5799-94c6-413b51efe02f
-- title:
--   Moved Vacuum Invariant Under Std Lattice Stabilizers
-- statement:
--   Definitions and structural lemmas for Moved Vacuum Invariant Under Std Lattice Stabilizers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MovedVacuumInvariantUnderStdLatticeStabilizers.lean

import Mathlib
import Definitions.hex_01.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacTIff
import Definitions.hex_f1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveCompactLevelInvariant
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnStepsAreStandardHermitianPairs
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
namespace GlobalTheory.AdForm.StabMoveTup
end GlobalTheory.AdForm.StabMoveTup


