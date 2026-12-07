-- Prove2me | Definitions.hex_51.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaPullback
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaPullback
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:57.815226+00:00
-- url     : https://prove2.me/theorems/514492b2-8096-592c-b2c7-0f3b3c7db627
-- title:
--   Integrable Iwasawa Pullback
-- statement:
--   Definitions and structural lemmas for Integrable Iwasawa Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableIwasawaPullback.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.BochIw
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def Tm (q : (Fˣ × Fˣ × GL (Fin 2) F) × (Fˣ × F)) : Fˣ × GL (Fin 2) F :=
  (q.2.1, uni2 q.2.2 * hI q.1)
end D
end GlobalTheory.CompanionTheory.BochIw


