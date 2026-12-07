-- Prove2me | Definitions.hex_5e.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCharacterIntegralZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCharacterIntegralZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:50.340207+00:00
-- url     : https://prove2.me/theorems/5e71f938-3d47-52b7-a7a1-cd1d40cb2a81
-- title:
--   Lattice Character Integral Zero
-- statement:
--   Definitions and structural lemmas for Lattice Character Integral Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeCharacterIntegralZero.lean

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.LFUDom
namespace GlobalTheory.CompanionTheory.LFUDom.LatChar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end GlobalTheory.CompanionTheory.LFUDom.LatChar


