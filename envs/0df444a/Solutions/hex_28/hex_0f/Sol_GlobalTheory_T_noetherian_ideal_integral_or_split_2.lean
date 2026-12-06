-- Prove2me | solution 2 for GlobalTheory.T.noetherian_ideal_integral_or_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T23:25:51.961494+00:00
-- url     : https://prove2.me/submissions/7576a576-ce46-4c10-9d02-4b5651b0c7db

import Mathlib
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherianIdealIntegralOrSplit
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_00.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherianIdealIntegralOrSplitStatement
import Theorems.hex_fa.hex_6b.Thm_GlobalTheory_CompanionTheory_GE_Dich_isIntegral_or_exists_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} [IsNoetherian X] (J : X.IdealSheafData), J ≠ ⊤ → IsIntegral J.subscheme ∨ ∃ J₁ J₂ : X.IdealSheafData, J < J₁ ∧ J < J₂ ∧ ∀ (U : X.affineOpens) (a b : Γ(X, U)), a ∈ J₁.ideal U → b ∈ J₂.ideal U → a * b ∈ J.ideal U := by
  first | exact @GlobalTheory.CompanionTheory.GE.Dich.isIntegral_or_exists_mul_mem | exact GlobalTheory.CompanionTheory.GE.Dich.isIntegral_or_exists_mul_mem | (intros; apply GlobalTheory.CompanionTheory.GE.Dich.isIntegral_or_exists_mul_mem <;> assumption)
end _root_.GlobalTheory.T
