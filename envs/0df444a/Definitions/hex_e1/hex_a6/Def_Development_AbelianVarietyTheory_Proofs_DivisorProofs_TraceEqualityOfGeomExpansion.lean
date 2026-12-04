-- Prove2me | Definitions.hex_e1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqualityOfGeomExpansion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqualityOfGeomExpansion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T17:34:53.443615+00:00
-- url     : https://prove2.me/theorems/e1a63863-59e9-5ed8-becf-d4447d8a0eff
-- title:
--   Trace Equality Of Geom Expansion
-- statement:
--   Definitions and structural lemmas for Trace Equality Of Geom Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceEqualityOfGeomExpansion.lean

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_a6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestFunctionsTransportLocalLatticeIsometriesStatement
import Definitions.hex_3b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableOrbitalIntegralPreservedLatticeIsometryStatement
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
noncomputable section
namespace GlobalTheory.TraceEqTwo
end GlobalTheory.TraceEqTwo
end


