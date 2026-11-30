-- Prove2me | solution 1 for GlobalTheory.DieudonneSandwich.exists_basis_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:42:18.258951+00:00
-- url     : https://prove2.me/submissions/047c2c7d-53e3-412a-bf57-f384f6694e38

import Mathlib
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonne
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_DieudonneSandwich_equivFun_semilinear
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply



set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix CategoryTheory Function
open GlobalTheory GlobalTheory.DieudonneSandwich
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
namespace GlobalTheory.DieudonneSandwich
theorem _root_.solution {A O M D n : Type*} [CommRing A] [CommRing O] [AddCommGroup M]
    [Module A M] [AddCommGroup D] [Module O D] [Fintype n] {θ : A →+* O} (hθ : Surjective θ)
    {ξ : A} (hξ : θ ξ = 0) (r : M →ₛₗ[θ] D) (hr : Surjective r)
    (hk : ∀ m, r m = 0 → ∃ n, m = ξ • n) (b : Module.Basis n A M) :
    ∃ c : Module.Basis n O D, ∀ m, c.equivFun (r m) = θ ∘ b.equivFun m := by
  classical
  have li : LinearIndependent O fun i => r (b i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose a ha using fun i => hθ (g i)
    obtain ⟨n, hn⟩ := hk (∑ i, a i • b i) (by simpa [map_sum, map_smulₛₗ, ha] using hg)
    have := congrArg (fun m => θ (b.repr m i)) hn
    simpa [Finsupp.single_apply, apply_ite θ, ha, hξ] using this
  have sp : ⊤ ≤ Submodule.span O (Set.range fun i => r (b i)) := by
    intro y _
    obtain ⟨m, rfl⟩ := hr y
    rw [← b.sum_repr m, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Module.Basis.mk li sp, fun m => ?_⟩
  rw [equivFun_semilinear r b]
  have : (Matrix.of fun i j => (Module.Basis.mk li sp).repr (r (b j)) i) = 1 := by
    ext i j
    have := (Module.Basis.mk li sp).repr_self_apply j i
    rw [Module.Basis.mk_apply] at this
    rw [Matrix.of_apply, this, Matrix.one_apply]
    simp only [eq_comm]
  rw [this, Matrix.one_mulVec]
end GlobalTheory.DieudonneSandwich
