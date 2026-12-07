-- Prove2me | Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:09.033898+00:00
-- url     : https://prove2.me/theorems/ea962832-c81b-5d0f-bdc3-f20db2f47b7d
-- title:
--   Test Vector Nonvanishing Local
-- statement:
--   Definitions and structural lemmas for Test Vector Nonvanishing Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestVectorNonvanishingLocal.lean

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_14.hex_8f.Def_GroundTheory_LocalFields_LocalZetaShell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.LocalTestVectors
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def iwPt (p : Fˣ × Fˣ × GL (Fin 2) F) : GL (Fin 2) F := dg2 (p.1 * p.2.1) p.2.1 * p.2.2
def nS (S : Set (GL (Fin 2) F)) : Set (GL (Fin 2) F) := {h | ∃ x, ∃ u ∈ S, h = uni2 x * u}
def tSet (S : Set (GL (Fin 2) F)) : Set (Fˣ × Fˣ × GL (Fin 2) F) :=
  {p | p.2.2 ∈ GL2LocalData.K2 F ∧ iwPt p ∈ nS S}
end GlobalTheory.CompanionTheory.LocalTestVectors


