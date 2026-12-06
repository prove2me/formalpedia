-- Prove2me | Definitions.hex_7f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryEquivIffFinitePartEquivDiscreteSeries
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryEquivIffFinitePartEquivDiscreteSeries
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:38:12.225425+00:00
-- url     : https://prove2.me/theorems/7f0bfa1c-1b2e-5271-afd9-31462cb77eeb
-- title:
--   Unitary Equiv Iff Finite Part Equiv Discrete Series
-- statement:
--   Definitions and structural lemmas for Unitary Equiv Iff Finite Part Equiv Discrete Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryEquivIffFinitePartEquivDiscreteSeries.lean

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_d0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ApplyEqOfMemHomFinDS
import Definitions.hex_4e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntertwinerOfInvariantPairingAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace GlobalTheory.AutMult
end GlobalTheory.AutMult


