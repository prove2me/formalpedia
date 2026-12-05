-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Tougeron.exists_eval_eq_zero_of_isUnit_det
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:36.285087+00:00
-- url     : https://prove2.me/submissions/fb5d3f3b-906a-4bd8-b5fb-84cde97584e3

import Mathlib
import Theorems.hex_b6.hex_2e.Thm_HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
import Theorems.hex_60.hex_8a.Thm_MvPolynomial_exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Tougeron.exists_eval_eq_zero_of_isUnit_det`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Tougeron

open MvPolynomial IsLocalRing

universe u

/-- Multivariate Hensel lemma -/
theorem _root_.solution {R : Type u} [CommRing R] [HenselianLocalRing R] {m : ℕ}
    (g : Fin m → MvPolynomial (Fin m) R) (u₀ : Fin m → R)
    (hg : ∀ a, eval u₀ (g a) ∈ maximalIdeal R)
    (hdet : IsUnit (Matrix.of fun a b : Fin m ↦ eval u₀ (pderiv b (g a))).det) :
    ∃ u : Fin m → R, (∀ a, eval u (g a) = 0) ∧ ∀ b, u b - u₀ b ∈ maximalIdeal R := by
  set G : Fin m → MvPolynomial (Empty ⊕ Fin m) R := fun a ↦ rename Sum.inr (g a) with hG
  obtain ⟨C, _, _, φ, hC, hφG, -, huniv, -⟩ :=
    MvPolynomial.exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential G
  let v₀ : Empty ⊕ Fin m → R := Sum.elim (fun e ↦ e.elim) u₀
  let ψ₀ : MvPolynomial (Empty ⊕ Fin m) R →ₐ[R] ResidueField R :=
    (Algebra.ofId R (ResidueField R)).comp (aeval v₀)
  have hψ₀ : ∀ p, ψ₀ (rename Sum.inr p) = algebraMap R (ResidueField R) (eval u₀ p) := by
    intro p
    simp only [ψ₀, AlgHom.comp_apply, aeval_rename, Algebra.ofId_apply, v₀, Sum.elim_comp_inr]
    rfl
  have hψ₀G : ∀ a, ψ₀ (G a) = 0 := by
    intro a
    rw [hG, hψ₀, ResidueField.algebraMap_eq, residue_eq_zero_iff]
    exact hg a
  have hψ₀det : IsUnit (ψ₀ (Matrix.det (Matrix.of fun a b : Fin m ↦
      MvPolynomial.pderiv (Sum.inr b) (G a)))) := by
    rw [AlgHom.map_det]
    convert hdet.map (algebraMap R (ResidueField R)) using 1
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.mapMatrix_apply,
      hG, pderiv_rename Sum.inr_injective, hψ₀]
  obtain ⟨χ₀, hχ₀⟩ := huniv (ResidueField R) ψ₀ hψ₀G hψ₀det
  have : (RingHom.ker χ₀).IsPrime := RingHom.ker_isPrime χ₀
  have : Algebra.IsSmoothAt R (RingHom.ker χ₀) :=
    Algebra.FormallySmooth.comp R C (Localization.AtPrime (RingHom.ker χ₀))
  obtain ⟨Ψ, hΨ⟩ := HenselianLocalRing.exists_algHom_lift_of_isSmoothAt C χ₀
  let Θ := Ψ.comp φ
  have hΘ : ∀ p, Θ (rename Sum.inr p) = eval (fun b ↦ Θ (X (Sum.inr b))) p := by
    intro p
    have e : Θ.comp (rename Sum.inr) = aeval fun b ↦ Θ (X (Sum.inr b)) :=
      MvPolynomial.algHom_ext fun b ↦ by simp [rename_X]
    rw [← coe_aeval_eq_eval, ← e]
    rfl
  refine ⟨fun b ↦ Θ (X (Sum.inr b)), fun a ↦ ?_, fun b ↦ ?_⟩
  · rw [← hΘ]
    change Ψ (φ (G a)) = 0
    rw [hφG, map_zero]
  · rw [← residue_eq_zero_iff, map_sub, ← ResidueField.algebraMap_eq]
    change algebraMap R _ (Ψ (φ (X (Sum.inr b)))) - _ = 0
    rw [hΨ, ← AlgHom.comp_apply, hχ₀]
    simp [ψ₀, v₀]

end WeilConjectures.ArtinApprox.Tougeron
end

end
