-- Prove2me | Definitions.hex_47.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizationPureIntegrand
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizationPureIntegrand
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:48:46.987697+00:00
-- url     : https://prove2.me/theorems/472ba442-6b3a-505d-8559-30a4b99f8423
-- title:
--   Factorization Pure Integrand
-- statement:
--   Definitions and structural lemmas for Factorization Pure Integrand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorizationPureIntegrand.lean

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
namespace GlobalTheory.CompanionTheory.GL2Factorization.PT
section Mat
variable {R : Type*} [CommRing R]
end Mat
section Int
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end Int
end GlobalTheory.CompanionTheory.GL2Factorization.PT


