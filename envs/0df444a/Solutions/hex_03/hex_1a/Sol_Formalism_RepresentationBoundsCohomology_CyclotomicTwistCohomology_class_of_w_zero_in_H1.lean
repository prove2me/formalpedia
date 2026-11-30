-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.class_of_w_zero_in_H1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:31:09.072948+00:00
-- url     : https://prove2.me/submissions/dff16911-5886-4db0-a74a-a10e4461f991

import Definitions.hex_62.hex_cd.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForScalarTwist
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
import Definitions.hex_9d.hex_26.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_LevelOneComputationZero
import Theorems.hex_c2.hex_f3.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_logClass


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
theorem _root_.solution : ClassOfWZeroInH1 := by
  intro ℓ _ G _ _ _ M _ _ _ _ _ _ MB _ _ _ _ _ a aB F H γ lg ε s N La c hlg hadd hH hgen hγ hfix hcH hLa
  have key := logClass ℓ G M a H γ lg c (c.1 γ) hlg hadd hH hgen hfix hcH rfl
  set y : MB := ((ε⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • (((ℓ : ℤ_[ℓ]) ^ N) • F.f (c.1 γ)) with hy
  have hyfix : ∀ g, aB g y = y := by
    intro g
    rw [hy, map_smul, map_smul, ← F.eqv, hfix]
  let c' : Z1 aB := ⟨fun σ => lg σ • y, hlg.smul continuous_const, fun g h => by
    show lg (g * h) • y = lg g • y + aB g (lg h • y)
    rw [map_smul, hyfix, hadd, add_smul]⟩
  refine ⟨y, La.smul_mem _ hLa, c', fun σ => rfl, ?_⟩
  show ((ℓ : ℤ_[ℓ]) ^ (s + N)) • Submodule.mkQ _ (F.onZ c) = Submodule.mkQ _ c'
  rw [← map_smul]
  congr 1
  apply Subtype.ext
  funext σ
  show ((ℓ : ℤ_[ℓ]) ^ (s + N)) • F.f (c.1 σ) = lg σ • y
  have e1 : ((ε⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (ε : ℤ_[ℓ]) = 1 := by rw [← Units.val_mul]; simp
  have e2 : ((ℓ : ℤ_[ℓ]) ^ s) • c.1 σ = (((ε⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * lg σ) • c.1 γ := by
    rw [mul_smul, ← key σ, hγ, smul_smul, ← mul_assoc, e1, one_mul]
  rw [hy, pow_add, mul_comm, mul_smul, ← map_smul F.f, e2, map_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  ring
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
