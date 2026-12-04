-- Prove2me | Definitions.hex_4f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceFormGramPowerBasisHermitianNondegenerateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceFormGramPowerBasisHermitianNondegenerateStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:29:06.013876+00:00
-- url     : https://prove2.me/theorems/4f6e197b-3c26-5bd6-af16-fce655c2ad24
-- title:
--   Trace Form Gram Power Basis Hermitian Nondegenerate Statement
-- statement:
--   Definitions and structural lemmas for Trace Form Gram Power Basis Hermitian Nondegenerate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TraceFormGramPowerBasisHermitianNondegenerateStatement.lean

import Mathlib
import Definitions.hex_1c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TraceFormGramPowerBasisHermitianNondegenerate
import Mathlib
import Definitions.hex_93.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoordEquivApply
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


