-- Prove2me | Definitions.hex_cf.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusEllipticElementsOfLocalLatticeIsomet
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusEllipticElementsOfLocalLatticeIsomet
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:59:23.172511+00:00
-- url     : https://prove2.me/theorems/cf27f934-f5dc-5062-bcda-dd15323185a9
-- title:
--   Unitary Torus Elliptic Elements Of Local Lattice Isomet
-- statement:
--   Definitions and structural lemmas for Unitary Torus Elliptic Elements Of Local Lattice Isomet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryTorusEllipticElementsOfLocalLatticeIsomet.lean

import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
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
namespace GlobalTheory
end GlobalTheory


