-- Prove2me | solution 1 for GlobalTheory.T.uniform_span_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:51.520939+00:00
-- url     : https://prove2.me/submissions/c3c17bcb-f038-482f-a7ac-c02e8fd863c4

import Mathlib
import Definitions.hex_24.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformSpanEventually
import Mathlib
import Definitions.hex_4d.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerSCShortExact
import Definitions.hex_03.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformSpanEventuallyStatement
import Theorems.hex_68.hex_b2.Thm_GlobalTheory_CompanionTheory_GE_Uniform_span_range_eq_top_uniform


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
theorem _root_.solution : ∀ {X : Scheme.{0}} [CompactSpace X] {k : ℕ} {K : ℕ → X.Modules} (T : Fin k → ∀ e, K e ⟶ K (e + 1)), (∀ e, (K e).IsQuasicoherent) → (∀ U : X.affineOpens, ∃ dU : ℕ, ∀ e, dU ≤ e → Submodule.span Γ(X, U) (⋃ i, Set.range ((T i e).app U)) = ⊤) → ∃ d' : ℕ, ∀ e, d' ≤ e → ∀ U : X.affineOpens, Submodule.span Γ(X, U) (⋃ i, Set.range ((T i e).app U)) = ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.GE.Uniform.span_range_eq_top_uniform | exact GlobalTheory.CompanionTheory.GE.Uniform.span_range_eq_top_uniform | (intros; apply GlobalTheory.CompanionTheory.GE.Uniform.span_range_eq_top_uniform <;> assumption)
end _root_.GlobalTheory.T
