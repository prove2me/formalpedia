-- Prove2me | Definitions.hex_81.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilConstantQuadraticCharacter
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilConstantQuadraticCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:26:43.047181+00:00
-- url     : https://prove2.me/theorems/810c50e5-1141-5033-84dd-c534d6578c34
-- title:
--   Weil Constant Quadratic Character
-- statement:
--   Definitions and structural lemmas for Weil Constant Quadratic Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilConstantQuadraticCharacter.lean

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_ff.hex_c1.Def_GroundTheory_LocalFields_LocalFourierMult
import Definitions.hex_da.hex_a3.Def_GroundTheory_LocalFields_LocalZetaTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.GaussLam
section Subst
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
end Subst
end GlobalTheory.CompanionTheory.GaussLam


