-- Prove2me | solution 1 for GlobalTheory.HolRead.Holo.differentiableAt_bchar
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T03:19:46.836978+00:00
-- url     : https://prove2.me/submissions/4871fe5a-7cb0-4bd9-8668-854eb781775e

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HolRead Filter
open scoped Topology Classical
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Holo
variable {E : Type} [Field E] {Ψ : Finset (E →+* ℂ)} {r : ℕ}
theorem solution (la : Wt Ψ r) :
    DifferentiableAt ℂ (fun W : Frame Ψ r => bchar la (oneFr Ψ r + W)) 0 := by
  have prodD : ∀ {ι : Type} (u : Finset ι) (g : ι → Frame Ψ r → ℂ),
      (∀ i ∈ u, DifferentiableAt ℂ (g i) 0) → DifferentiableAt ℂ (fun W => ∏ i ∈ u, g i W) 0 := by
    intro ι u g h
    classical
    exact (HasFDerivAt.finsetProd (fun i hi => (h i hi).hasFDerivAt)).differentiableAt
  unfold bchar
  apply prodD
  intro τ _
  apply prodD
  intro i _
  apply DifferentiableAt.zpow
  · have : (fun W : Frame Ψ r => (oneFr Ψ r + W) τ i i) = fun W => (1 : Matrix (Fin r) (Fin r) ℂ) i i + W τ i i := by
      funext W; rfl
    rw [this]
    apply DifferentiableAt.const_add
    have hL : DifferentiableAt ℂ (fun W : Frame Ψ r => W τ i i) 0 :=
      ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Ψ => Fin r → Fin r → ℂ) τ))).differentiableAt
    exact hL
  · left
    show (1 : Matrix (Fin r) (Fin r) ℂ) i i + (0 : Frame Ψ r) τ i i ≠ 0
    simp [Matrix.one_apply]
