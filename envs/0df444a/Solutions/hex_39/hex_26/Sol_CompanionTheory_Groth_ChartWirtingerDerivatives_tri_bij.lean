-- Prove2me | solution 1 for CompanionTheory.Groth.ChartWirtingerDerivatives.tri_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:46.89442+00:00
-- url     : https://prove2.me/submissions/a16b313d-5271-45c5-8e83-4c648fb9a1b4

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_cd.hex_35.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_TriSupportedLe
import Theorems.hex_4c.hex_6f.Thm_CompanionTheory_Groth_ChartWirtingerDerivatives_tri_supported_le
import Theorems.hex_8e.hex_b4.Thm_CompanionTheory_Groth_ChartWirtingerDerivatives_tri_surj
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.ChartWirtingerDerivatives
namespace CompanionTheory.Groth.ChartWirtingerDerivatives
theorem _root_.solution {σ : Type*} (w : σ → ℕ) (ψ : MvPolynomial σ ℤ →+* MvPolynomial σ ℤ)
    (h : ∀ s, ∃ (ε : ℤˣ) (p : MvPolynomial σ ℤ), (∀ t ∈ p.vars, w t < w s) ∧
      ψ (X s) = (ε : ℤ) • X s + p) : Function.Bijective ψ := by
  refine ⟨?_, tri_surj w ψ h⟩
  choose ε p hp hψ using h
  have hq : ∀ s, ∃ q : MvPolynomial σ ℤ, (∀ t ∈ q.vars, w t < w s) ∧ ψ q = -((ε s : ℤ) • p s) := by
    intro s
    have hmem : -((ε s : ℤ) • p s) ∈ supported ℤ {t | w t < w s} :=
      neg_mem (Subalgebra.smul_mem _ (mem_supported.2 fun t ht => hp s t ht) _)
    obtain ⟨q, hq, hq'⟩ := Subalgebra.mem_map.1
      (tri_supported_le w ψ (fun s => ⟨ε s, p s, hp s, hψ s⟩) (w s) hmem)
    exact ⟨q, fun t ht => mem_supported.1 hq ht, hq'⟩
  choose q hqv hqψ using hq
  let g : σ → MvPolynomial σ ℤ := fun s => (ε s : ℤ) • X s + q s
  let φ : MvPolynomial σ ℤ →+* MvPolynomial σ ℤ := (aeval g : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial σ ℤ).toRingHom
  have hφX : ∀ s, φ (X s) = (ε s : ℤ) • X s + q s := fun s => aeval_X g s
  have hcomp : ∀ x, ψ (φ x) = x := by
    have hAlg : (toZAlg ψ).comp (aeval g) = AlgHom.id ℤ (MvPolynomial σ ℤ) := by
      apply MvPolynomial.algHom_ext
      intro s
      show ψ (φ (X s)) = X s
      rw [hφX, map_add, map_zsmul, hψ, hqψ, smul_add, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
        add_neg_cancel_right]
    intro x
    exact AlgHom.congr_fun hAlg x
  have hφs : Function.Surjective φ := tri_surj w φ fun s => ⟨ε s, q s, hqv s, hφX s⟩
  intro x y hxy
  obtain ⟨a, rfl⟩ := hφs x
  obtain ⟨b, rfl⟩ := hφs y
  have hab : a = b := (hcomp a).symm.trans (hxy.trans (hcomp b))
  rw [hab]
end CompanionTheory.Groth.ChartWirtingerDerivatives
