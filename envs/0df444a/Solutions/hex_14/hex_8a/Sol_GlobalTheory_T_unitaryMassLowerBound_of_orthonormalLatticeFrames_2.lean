-- Prove2me | solution 2 for GlobalTheory.T.unitaryMassLowerBound_of_orthonormalLatticeFrames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:20:56.343245+00:00
-- url     : https://prove2.me/submissions/b6dad4d4-763f-42d5-bff0-a8222b737dd0

import Mathlib
import Definitions.hex_14.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMassLowerBoundOfOrthonormalLatticeFrames
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_8b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMassLowerBoundOfOrthonormalLatticeFramesStatement
import Theorems.hex_3f.hex_37.Thm_GlobalTheory_LowRow_StdMass_massLower_of_stdV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, StdV D → MassLower D := by
  first | exact @GlobalTheory.LowRow.StdMass.massLower_of_stdV | exact GlobalTheory.LowRow.StdMass.massLower_of_stdV | (intros; apply GlobalTheory.LowRow.StdMass.massLower_of_stdV <;> assumption)
end _root_.GlobalTheory.T
