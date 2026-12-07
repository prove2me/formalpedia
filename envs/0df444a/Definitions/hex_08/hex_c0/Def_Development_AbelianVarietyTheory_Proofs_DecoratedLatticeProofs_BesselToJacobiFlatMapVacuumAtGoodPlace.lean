-- Prove2me | Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatMapVacuumAtGoodPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatMapVacuumAtGoodPlace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:01:28.677928+00:00
-- url     : https://prove2.me/theorems/08c0960c-fdfb-55cf-943c-5051d2138ab2
-- title:
--   Bessel To Jacobi Flat Map Vacuum At Good Place
-- statement:
--   Definitions and structural lemmas for Bessel To Jacobi Flat Map Vacuum At Good Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselToJacobiFlatMapVacuumAtGoodPlace.lean

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinPl.VacFlat
variable {D : D7}
end GlobalTheory.FinPl.VacFlat
namespace GlobalTheory.FinPl.VacFlat
variable {D : D7}
end GlobalTheory.FinPl.VacFlat
namespace GlobalTheory.FinPl.VacFlat
end GlobalTheory.FinPl.VacFlat


