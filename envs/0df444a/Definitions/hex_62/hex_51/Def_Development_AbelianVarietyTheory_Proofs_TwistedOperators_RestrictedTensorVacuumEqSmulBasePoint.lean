-- Prove2me | Definitions.hex_62.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorVacuumEqSmulBasePoint
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorVacuumEqSmulBasePoint
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:24:07.575379+00:00
-- url     : https://prove2.me/theorems/6251a9b1-62db-5956-8029-df583b3a5b83
-- title:
--   Restricted Tensor Vacuum Eq Smul Base Point
-- statement:
--   Definitions and structural lemmas for Restricted Tensor Vacuum Eq Smul Base Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictedTensorVacuumEqSmulBasePoint.lean

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.VacuumLine
open GlobalTheory.FockCompare GlobalTheory.VacUnique
end GlobalTheory.VacuumLine
end


