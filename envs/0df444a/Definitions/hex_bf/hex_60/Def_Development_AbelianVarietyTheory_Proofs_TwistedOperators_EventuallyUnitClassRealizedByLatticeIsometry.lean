-- Prove2me | Definitions.hex_bf.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyUnitClassRealizedByLatticeIsometry
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyUnitClassRealizedByLatticeIsometry
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:11:16.295417+00:00
-- url     : https://prove2.me/theorems/bf60e4e4-fc97-55e3-b1a0-25155b7230d4
-- title:
--   Eventually Unit Class Realized By Lattice Isometry
-- statement:
--   Definitions and structural lemmas for Eventually Unit Class Realized By Lattice Isometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyUnitClassRealizedByLatticeIsometry.lean

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_7b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyHermitianIntegrallyCongruentCmExtStatement
import Definitions.hex_93.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoordEquivApply
import Definitions.hex_4f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceFormGramPowerBasisHermitianNondegenerateStatement
import Definitions.hex_1c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowerBasisCoordsIsTorusHermitianIsometryStatement
import Definitions.hex_da.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyLocalIntegersIffPowerBasisCoordsAllStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrUnitLat
end GlobalTheory.TrUnitLat
namespace GlobalTheory.TrUnitLat
end GlobalTheory.TrUnitLat


