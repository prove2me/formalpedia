-- Prove2me | solution 1 for UpperTheory.Cb.Kun.phi_boxes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:46:35.06037+00:00
-- url     : https://prove2.me/submissions/201232e6-2b9a-4d34-8dba-9abbd66cb3a8

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
import Theorems.hex_33.hex_4c.Thm_UpperTheory_Cb_Kun_phi_tmul
import Theorems.hex_0b.hex_d7.Thm_UpperTheory_Cb_Kun_mem_cechC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
  {E E' E'' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [AddCommGroup E''] [Module k E'']
namespace UpperTheory.Cb.Kun
theorem _root_.solution [Fintype ι] [Fintype κ] (μ : E →ₗ[k] E' →ₗ[k] E'') (A : Finset ι → Submodule k E)
    (B : Finset κ → Submodule k E') (hA : ∀ s t, s.Nonempty → s ⊆ t → A s ≤ A t)
    (hB : ∀ s t, s.Nonempty → s ⊆ t → B s ≤ B t) (n : ℤ) (u : coch A ⊗[k] coch B)
    (hu : u ∈ Zn (grC A hA) (grC B hB) (n + 2)) : phi μ A B u ∈ Submodule.span k (boxes μ A B n) := by
  refine Submodule.span_induction (p := fun x _ => phi μ A B x ∈ Submodule.span k (boxes μ A B n)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, b, p, q, hp, hq, hn, ha, hb, rfl⟩
    refine Submodule.subset_span ⟨(p : ℤ) - 1, a.1, b.1, ?_, ?_, phi_tmul μ A B a b⟩
    · exact Submodule.mem_inf.2 ⟨mem_cechC hA hp, congrArg Subtype.val ha⟩
    · have h1 : n - ((p : ℤ) - 1) = (q : ℤ) - 1 := by
        push_cast at hn
        omega
      rw [h1]
      exact Submodule.mem_inf.2 ⟨mem_cechC hB hq, congrArg Subtype.val hb⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx
end UpperTheory.Cb.Kun
