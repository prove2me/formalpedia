-- Prove2me | Definitions.hex_93.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3TorusLintegralNeTop
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL3TorusLintegralNeTop
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:34:53.124724+00:00
-- url     : https://prove2.me/theorems/93c34675-0988-59e2-87ac-82aee438f8ec
-- title:
--   Whittaker GL3 Torus Lintegral Ne Top
-- statement:
--   Definitions and structural lemmas for Whittaker GL3 Torus Lintegral Ne Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGL3TorusLintegralNeTop.lean

import Mathlib
import Definitions.hex_be.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TauL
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
open GroundTheory.Automorphic.GodementSection
open scoped NumberField.AdeleRing ValuativeRel ENNReal
open Ad3 Ad3.K Ad3.K.GPK GlobalTheory.CompanionTheory.GPKIntB
namespace GlobalTheory.CompanionTheory.GPKIntB.TauLoc
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
instance secondCountable_units' : SecondCountableTopology Fˣ :=
  (isOpenEmbedding_units_val (K := F)).isEmbedding.secondCountableTopology
variable [MeasurableSpace F] [BorelSpace F]
end
end GlobalTheory.CompanionTheory.GPKIntB.TauLoc


