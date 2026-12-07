-- Prove2me | Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:01.526005+00:00
-- url     : https://prove2.me/theorems/1b578966-f58f-5554-9328-d42291248abe
-- title:
--   Hecke Coset Representatives
-- statement:
--   Definitions and structural lemmas for Hecke Coset Representatives, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def cos (ϖ : Fˣ) : Option F → GL (Fin 2) F
  | some b => upm ϖ b
  | none => dg2 1 ϖ
end GlobalTheory.CompanionTheory.HeckeCosets


