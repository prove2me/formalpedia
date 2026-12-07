-- Prove2me | Definitions.hex_2b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaSpherical
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaSpherical
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:33.601513+00:00
-- url     : https://prove2.me/theorems/2b1edaf2-14b6-548c-850c-591f35d5e37d
-- title:
--   Unramified Theta Spherical
-- statement:
--   Definitions and structural lemmas for Unramified Theta Spherical, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedThetaSpherical.lean

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
import Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
import Definitions.hex_45.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsQuadCharUnramified
import Definitions.hex_37.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdChEOfOrdUnif
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorHalfNeZero
import Definitions.hex_2e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticUniformizerOrder
import Definitions.hex_81.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSubst
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrInertOfUnramified
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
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
open GlobalTheory.CompanionTheory.SphTheta
noncomputable section
namespace GlobalTheory.CompanionTheory.StdSph
section Ind
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end Ind
end GlobalTheory.CompanionTheory.StdSph


