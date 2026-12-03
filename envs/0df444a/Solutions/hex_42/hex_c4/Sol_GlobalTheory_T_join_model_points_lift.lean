-- Prove2me | solution 1 for GlobalTheory.T.join_model_points_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:42.691433+00:00
-- url     : https://prove2.me/submissions/052963c6-2efa-4653-93ec-b855b40ac194

import Mathlib
import Definitions.hex_c5.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsLift
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_b3.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsLiftStatement
import Theorems.hex_ff.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_CoverDense_preimage_dense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (M R : RootModel Ψ N) (i : R.Ω →+* M.Ω) (Q : (L : Type) → [Field L] → ((Σ k, R.ι k) → L) → Prop), (∀ f : MRing R.ι, (∃ a, IsMultiHomog f a) → f ∉ R.P → ∃ (L : Type) (_ : Field L) (_ : NumberField L), ∃ w ∈ ptsOver L R.P, aeval w f ≠ 0 ∧ Q L w) → ∀ f : MRing M.ι, (∃ a, IsMultiHomog f a) → f ∉ M.P → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (L' : Type) (_ : Field L') (_ : NumberField L') (e : L →+* L') (w : (Σ k, R.ι k) → L), ∃ z ∈ ptsOver L' (mCoordIdeal (joinOf M R i)), w ∈ ptsOver L R.P ∧ Q L w ∧ (fun p => z (joinInr M.ι R.ι p)) = (fun p => e (w p)) ∧ aeval (fun p => z (joinInl M.ι R.ι p)) f ≠ 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.CoverDense.preimage_dense | exact GlobalTheory.CompanionTheory.Ar.CoverDense.preimage_dense | (intros; apply GlobalTheory.CompanionTheory.Ar.CoverDense.preimage_dense <;> assumption)
end _root_.GlobalTheory.T
