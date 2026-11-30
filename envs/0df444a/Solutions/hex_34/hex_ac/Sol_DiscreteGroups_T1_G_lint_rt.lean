-- Prove2me | solution 1 for DiscreteGroups.T1.G.lint_rt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:04.093667+00:00
-- url     : https://prove2.me/submissions/376ece02-a942-4bc2-a328-25819e441131

import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_59.hex_d5.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable (X : Ctx)
namespace DiscreteGroups.T1.G
theorem _root_.solution (hr : X.μ.IsMulRightInvariant) {g : X.G → ℝ≥0∞}
    (hinv : ∀ γ : X.Γ, ∀ y, g ((γ : X.G) * y) = g y) (z : X.G) :
    ∫⁻ x, g (x * z) ∂X.ν = ∫⁻ x, g x ∂X.ν := by
  have hmp : MeasurePreserving (fun y : X.G => y * z⁻¹) X.μ X.μ := measurePreserving_mul_right X.μ _
  have hfd : IsFundamentalDomain X.Γ ((fun y : X.G => y * z⁻¹) ⁻¹' X.F) X.μ :=
    X.fd.preimage_of_equiv hmp.quasiMeasurePreserving (e := id) Function.bijective_id
      (fun γ y => by simp [Subgroup.smul_def, mul_assoc])
  have h1 : ∫⁻ x in X.F, g (x * z) ∂X.μ = ∫⁻ y in (fun y : X.G => y * z⁻¹) ⁻¹' X.F, g y ∂X.μ := by
    rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.mulRight z⁻¹).measurableEmbedding
      (fun x => g (x * z)) X.F]
    simp
  show ∫⁻ x in X.F, g (x * z) ∂X.μ = ∫⁻ x in X.F, g x ∂X.μ
  rw [h1, hfd.setLIntegral_eq X.fd g (fun γ y => by simpa [Subgroup.smul_def] using hinv γ y)]
end DiscreteGroups.T1.G
