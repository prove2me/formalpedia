-- Prove2me | solution 1 for NCLpModules.Principal.cyclic_isometric_iso
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:41:21.372514+00:00
-- url     : https://prove2.me/submissions/9825b870-b83a-4192-80b8-015e57695281

import Mathlib
import Definitions.hex_e6.hex_bb.Def_NCLpModules_Principal_Model

open scoped Matrix ComplexOrder
open NCLpModules.Principal

namespace P2M_3d103a1a

lemma mem_of_cfc {n : ℕ} (M : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (f : ℝ → ℝ) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ M) :
    cfc f A ∈ M := by
  have : IsClosed (M : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule M.toSubalgebra)
  exact cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) f hA

lemma sqrt_mul_sqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    cfc Real.sqrt A * cfc Real.sqrt A = A := by
  have hsa : IsSelfAdjoint A := hA.isHermitian
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  conv_rhs => rw [← cfc_id' ℝ A]
  apply cfc_congr
  intro x hx
  have : 0 ≤ x := by
    obtain ⟨i, rfl⟩ := Set.ext_iff.mp hA.1.spectrum_real_eq_range_eigenvalues x |>.mp hx
    exact hA.eigenvalues_nonneg _
  simp [Real.mul_self_sqrt this]

lemma cfc_conjTranspose {n : ℕ} (f : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (cfc f A)ᴴ = cfc f A := by
  have h : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  exact h.star_eq

lemma contOn {n : ℕ} (f : ℝ → ℝ) (B : Matrix (Fin n) (Fin n) ℂ) :
    ContinuousOn f (spectrum ℝ B) :=
  (Matrix.finite_real_spectrum (A := B)).continuousOn f

lemma supp_mul_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : IsSelfAdjoint B) :
    supportProj B * B = B := by
  unfold supportProj
  have h1 : cfc (fun t : ℝ => if t = 0 then (0:ℝ) else 1) B * cfc (fun x : ℝ => x) B
      = cfc (fun t : ℝ => (if t = 0 then (0:ℝ) else 1) * t) B := by
    rw [← cfc_mul _ _ B (contOn _ B) (contOn _ B)]
  rw [cfc_id' ℝ B] at h1
  rw [h1]
  conv_rhs => rw [← cfc_id' ℝ B]
  apply cfc_congr
  intro x _
  by_cases h : x = 0 <;> simp [h]

lemma supp_eq_mul_inv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : IsSelfAdjoint B) :
    supportProj B = B * cfc (fun t : ℝ => t⁻¹) B := by
  unfold supportProj
  have h1 : cfc (fun x : ℝ => x) B * cfc (fun t : ℝ => t⁻¹) B
      = cfc (fun t : ℝ => t * t⁻¹) B := by
    rw [← cfc_mul _ _ B (contOn _ B) (contOn _ B)]
  rw [cfc_id' ℝ B] at h1
  rw [h1]
  apply cfc_congr
  intro x _
  by_cases h : x = 0 <;> simp [h]

end P2M_3d103a1a

open P2M_3d103a1a

theorem solution {n : ℕ} (M : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    {𝔛 : Type*} [AddCommGroup 𝔛] [Module ℂ 𝔛]
    (act : 𝔛 → Matrix (Fin n) (Fin n) ℂ → 𝔛) (hact : IsRightModuleAction M 𝔛 act)
    (ip : LpInnerProduct M 𝔛 act) (ξ : 𝔛)
    (hcyc : ∀ η : 𝔛, ∃ x ∈ M, η = act ξ x) :
    ∃ T : 𝔛 → Matrix (Fin n) (Fin n) ℂ,
      (∀ x ∈ M, T (act ξ x) = cfc Real.sqrt (ip.ip ξ ξ) * x) ∧
      (∀ η : 𝔛, ∃ y ∈ M, T η = supportProj (cfc Real.sqrt (ip.ip ξ ξ)) * y) ∧
      Function.Injective T ∧
      (∀ y ∈ M, ∃ η : 𝔛, T η = supportProj (cfc Real.sqrt (ip.ip ξ ξ)) * y) ∧
      (∀ (c : ℂ) (η η' : 𝔛), T (c • η + η') = c • T η + T η') ∧
      (∀ (η : 𝔛) (x : Matrix (Fin n) (Fin n) ℂ), x ∈ M → T (act η x) = T η * x) ∧
      (∀ η η' : 𝔛, (T η)ᴴ * T η' = ip.ip η η') := by
  set A := ip.ip ξ ξ with hAdef
  set B := cfc Real.sqrt A with hBdef
  have hApos : A.PosSemidef := ip.ip_pos ξ
  have hAM : A ∈ M := ip.ip_mem ξ ξ
  have hBM : B ∈ M := mem_of_cfc M Real.sqrt hAM
  have hBB : B * B = A := sqrt_mul_sqrt A hApos
  have hBH : Bᴴ = B := cfc_conjTranspose Real.sqrt A
  have hBsa : IsSelfAdjoint B := cfc_predicate Real.sqrt A
  have hAH : Aᴴ = A := hApos.isHermitian
  -- the inner product of act ξ x with act ξ y
  have hip : ∀ x y, x ∈ M → y ∈ M → ip.ip (act ξ x) (act ξ y) = xᴴ * A * y := by
    intro x y hx hy
    rw [ip.ip_act _ _ _ hy, ip.ip_conj, ip.ip_act _ _ _ hx, Matrix.conjTranspose_mul, hAH]
  -- act ξ is additive on M
  have hsub : ∀ x y, x ∈ M → y ∈ M → act ξ (x - y) = act ξ x - act ξ y := by
    intro x y hx hy
    have h := hact.act_add ξ (x - y) y (M.sub_mem hx hy) hy
    rw [sub_add_cancel] at h
    rw [h]; abel
  -- kernel characterisation
  have hker : ∀ x, x ∈ M → (act ξ x = 0 ↔ B * x = 0) := by
    intro x hx
    rw [← ip.ip_eq_zero, hip x x hx hx, ← hBB]
    constructor
    · intro h
      have : (B * x)ᴴ * (B * x) = 0 := by
        rw [Matrix.conjTranspose_mul, hBH]
        simpa [Matrix.mul_assoc] using h
      exact Matrix.conjTranspose_mul_self_eq_zero.mp this
    · intro h
      have : (B * x)ᴴ * (B * x) = 0 := by rw [h]; simp
      rw [Matrix.conjTranspose_mul, hBH] at this
      simpa [Matrix.mul_assoc] using this
  choose rep hrepM hrep using hcyc
  let T : 𝔛 → Matrix (Fin n) (Fin n) ℂ := fun η => B * rep η
  have hT : ∀ η x, x ∈ M → η = act ξ x → T η = B * x := by
    intro η x hx hη
    have h1 : act ξ (rep η - x) = 0 := by
      rw [hsub _ _ (hrepM η) hx, ← hrep η, ← hη, sub_self]
    have h2 := (hker _ (M.sub_mem (hrepM η) hx)).mp h1
    show B * rep η = B * x
    rw [Matrix.mul_sub, sub_eq_zero] at h2
    exact h2
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1)
    intro x hx
    exact hT _ x hx rfl
  · -- (2)
    intro η
    refine ⟨B * rep η, M.mul_mem hBM (hrepM η), ?_⟩
    show B * rep η = supportProj B * (B * rep η)
    rw [← Matrix.mul_assoc, supp_mul_self B hBsa]
  · -- (3) injective
    intro η η' h
    have h1 : B * rep η = B * rep η' := h
    have h2 : B * (rep η - rep η') = 0 := by rw [Matrix.mul_sub, h1, sub_self]
    have h3 := (hker _ (M.sub_mem (hrepM η) (hrepM η'))).mpr h2
    rw [hsub _ _ (hrepM η) (hrepM η'), sub_eq_zero, ← hrep η, ← hrep η'] at h3
    exact h3
  · -- (4)
    intro y hy
    have hinvM : cfc (fun t : ℝ => t⁻¹) B ∈ M := mem_of_cfc M _ hBM
    refine ⟨act ξ (cfc (fun t : ℝ => t⁻¹) B * y), ?_⟩
    rw [hT _ _ (M.mul_mem hinvM hy) rfl, supp_eq_mul_inv B hBsa, Matrix.mul_assoc]
  · -- (5) linearity
    intro c η η'
    have hx := hrepM η
    have hx' := hrepM η'
    have hcx : c • rep η ∈ M := M.smul_mem hx c
    have hrepr : c • η + η' = act ξ (c • rep η + rep η') := by
      rw [hact.act_add ξ _ _ hcx hx', hact.act_smul c ξ _ hx, ← hrep η, ← hrep η']
    rw [hT _ _ (M.add_mem hcx hx') hrepr]
    show B * (c • rep η + rep η') = c • (B * rep η) + B * rep η'
    rw [Matrix.mul_add, Matrix.mul_smul]
  · -- (6)
    intro η x hx
    have hrepr : act η x = act ξ (rep η * x) := by
      conv_lhs => rw [hrep η]
      exact hact.act_mul ξ _ _ (hrepM η) hx
    rw [hT _ _ (M.mul_mem (hrepM η) hx) hrepr]
    show B * (rep η * x) = B * rep η * x
    rw [Matrix.mul_assoc]
  · -- (7)
    intro η η'
    show (B * rep η)ᴴ * (B * rep η') = ip.ip η η'
    conv_rhs => rw [hrep η, hrep η']
    rw [hip _ _ (hrepM η) (hrepM η'), Matrix.conjTranspose_mul, hBH, ← hBB]
    simp only [Matrix.mul_assoc]
