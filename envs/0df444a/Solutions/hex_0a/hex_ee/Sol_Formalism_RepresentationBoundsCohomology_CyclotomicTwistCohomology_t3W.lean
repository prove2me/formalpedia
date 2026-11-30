-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.t3W
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:33:39.305702+00:00
-- url     : https://prove2.me/submissions/af366b17-2227-4f27-a6c7-4e0c1eeac8a4

import Definitions.hex_92.hex_ed.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForEveryTwist
import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1
import Theorems.hex_b0.hex_71.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_matAct_apply
import Theorems.hex_12.hex_55.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_zpow_sub_one_dvd
import Theorems.hex_1b.hex_e3.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_twistUm
import Theorems.hex_cd.hex_b4.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_unitCongruenceGivesPerturbation_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : PerturbationForEveryTwist := by
  intro ℓ _ Tt r Vm z z' ϖ ϖ₁ w i hz hϖ hc hT2 hV hw
  have hdv : z * ϖ ∣ algebraMap ℤ_[ℓ] Tt.Om ((w ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
    obtain ⟨q, hq⟩ := hw.trans (zpow_sub_one_dvd w i)
    have : algebraMap ℤ_[ℓ] Tt.Om ((w ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1
        = algebraMap ℤ_[ℓ] Tt.Om (((w ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) := by simp
    rw [this, hq, map_mul, map_pow, sq, ← hz]
    nth_rewrite 2 [hz]
    rw [← hϖ]
    exact ⟨z' * ϖ₁ * algebraMap ℤ_[ℓ] Tt.Om q, by ring⟩
  have hVt : ∀ a b, z * ϖ ∣ (Vmᵀ - 1) a b := by
    intro a b
    have := hV b a
    simpa [Matrix.sub_apply, Matrix.transpose_apply, Matrix.one_apply, eq_comm] using this
  have hVi := twistUm Tt.Om (z * ϖ) _ r Vmᵀ hdv hVt
  obtain ⟨h1, h2⟩ := unitCongruenceGivesPerturbation_statement ℓ Tt.Om Tt.Xm ϖ z z' r (Tt.Vi Vm w i) Tt.gX hz hc hT2.1 hT2.2.1 hT2.2.2 hVi
  constructor
  · intro v hv
    apply h1 v
    rw [← matAct_apply]
    exact hv
  · intro v
    obtain ⟨y, hy⟩ := h2 v
    refine ⟨y, ?_⟩
    rw [hy, ← matAct_apply]
    rfl
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
