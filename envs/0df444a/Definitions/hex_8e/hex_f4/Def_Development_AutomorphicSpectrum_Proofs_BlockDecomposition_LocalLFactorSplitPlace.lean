-- Prove2me | Definitions.hex_8e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorSplitPlace
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorSplitPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:21:20.074489+00:00
-- url     : https://prove2.me/theorems/8ef42d28-9b30-5c45-ad90-fe3938b7b7c4
-- title:
--   Local LFactor Split Place
-- statement:
--   Definitions and structural lemmas for Local LFactor Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLFactorSplitPlace.lean

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_2d.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBCBaseChange
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_40.hex_38.Def_GroundTheory_GlobalFields_CompletionAtPlace_Degree
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.SplitPrime
variable {K : Type} [Field K] [NumberField K]
open GlobalTheory.CompanionTheory.SphTheta
section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end Local
section Place
variable (v : Pl) (w : PlK K) [hw : w.asIdeal.LiesOver v.asIdeal]
abbrev iota : (Qv v)ˣ →* (Kv K w)ˣ := Units.map (algebraMap (Qv v) (Kv K w)).toMonoidHom
end Place
end GlobalTheory.CompanionTheory.SplitPrime


