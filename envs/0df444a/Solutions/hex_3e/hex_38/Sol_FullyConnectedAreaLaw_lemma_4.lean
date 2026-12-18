-- Prove2me | solution 1 for FullyConnectedAreaLaw.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:59:48.961775+00:00
-- url     : https://prove2.me/submissions/42c14bed-88a2-4f62-98f5-1dbca2de7b90

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_13.hex_f3.Def_FullyConnectedAreaLaw_Symmetric

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

open FullyConnectedAreaLaw
open Classical

namespace L4Aux

variable {n d : ℕ}

/-- `(P_π v)(y) = v(y ∘ π)`. -/
lemma permOp_mulVec (π : Equiv.Perm (Fin n)) (v : Vec n d) (y : Cfg n d) :
    (permOp π *ᵥ v) y = v (y ∘ π) := by
  simp only [Matrix.mulVec, dotProduct, permOp]
  rw [Finset.sum_eq_single (y ∘ π)]
  · rw [if_pos, one_mul]
    funext i; simp
  · intro x _ hx
    rw [if_neg, zero_mul]
    intro h
    apply hx
    rw [h]
    funext i; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mem_symSubspace_iff (v : Vec n d) :
    v ∈ symSubspace n d ↔ ∀ (π : Equiv.Perm (Fin n)) (y : Cfg n d), v (y ∘ π) = v y := by
  unfold symSubspace
  rw [Submodule.mem_iInf]
  constructor
  · intro h π y
    have := h π
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply,
      sub_eq_zero] at this
    have := congrFun this y
    rwa [permOp_mulVec] at this
  · intro h π
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply,
      sub_eq_zero]
    funext y
    rw [permOp_mulVec, h]

/-- The multiset of values of a configuration. -/
def mset (x : Cfg n d) : Sym (Fin d) n :=
  ⟨(List.ofFn x : Multiset (Fin d)), by simp⟩

lemma mset_comp_perm (x : Cfg n d) (σ : Equiv.Perm (Fin n)) : mset (x ∘ σ) = mset x := by
  unfold mset
  apply Subtype.ext
  simp only
  rw [Multiset.coe_eq_coe]
  exact Equiv.Perm.ofFn_comp_perm σ x

lemma exists_perm_of_mset_eq (x y : Cfg n d) (h : mset x = mset y) :
    ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ := by
  have hp : List.Perm (List.ofFn x) (List.ofFn y) := by
    have := congrArg Subtype.val h
    simp only [mset] at this
    exact Multiset.coe_eq_coe.mp this
  have h1 : List.Perm (List.ofFn (x ∘ Tuple.sort x)) (List.ofFn (y ∘ Tuple.sort y)) :=
    ((Equiv.Perm.ofFn_comp_perm _ x).trans hp).trans (Equiv.Perm.ofFn_comp_perm _ y).symm
  have h2 : List.ofFn (x ∘ Tuple.sort x) = List.ofFn (y ∘ Tuple.sort y) :=
    h1.eq_of_pairwise' (r := (· ≤ ·)) (Tuple.monotone_sort x).sortedLE_ofFn.pairwise
      (Tuple.monotone_sort y).sortedLE_ofFn.pairwise
  have h3 : x ∘ Tuple.sort x = y ∘ Tuple.sort y := List.ofFn_injective h2
  refine ⟨Tuple.sort x * (Tuple.sort y)⁻¹, ?_⟩
  funext i
  have := congrFun h3 ((Tuple.sort y)⁻¹ i)
  have hyi : (Tuple.sort y) ((Tuple.sort y)⁻¹ i) = i := by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  simp only [Function.comp_apply] at this
  rw [hyi] at this
  simp only [Function.comp_apply, Equiv.Perm.mul_apply]
  exact this.symm

lemma mset_surjective : Function.Surjective (mset (n := n) (d := d)) := by
  intro m
  set l := m.1.toList with hl
  have hlen : l.length = n := by rw [hl, Multiset.length_toList]; exact m.2
  refine ⟨fun i => l.get ⟨i.val, by rw [hlen]; exact i.isLt⟩, ?_⟩
  apply Subtype.ext
  simp only [mset]
  have : List.ofFn (fun i : Fin n => l.get ⟨i.val, by rw [hlen]; exact i.isLt⟩) = l := by
    apply List.ext_get
    · simp [hlen]
    · intro k h1 h2
      simp
  rw [this, hl, Multiset.coe_toList]

/-- The symmetric subspace is isomorphic to functions on `Sym (Fin d) n`. -/
def symEquiv : symSubspace n d ≃ₗ[ℂ] (Sym (Fin d) n → ℂ) where
  toFun v := fun m => v.1 (Classical.choose (mset_surjective m))
  invFun f := ⟨fun x => f (mset x), by
    rw [mem_symSubspace_iff]
    intro π y
    simp only [mset_comp_perm]⟩
  map_add' v w := by
    funext m; simp
  map_smul' c v := by
    funext m; simp
  left_inv v := by
    apply Subtype.ext
    funext x
    simp only
    have hc := Classical.choose_spec (mset_surjective (mset x))
    obtain ⟨σ, hσ⟩ := exists_perm_of_mset_eq _ _ hc
    have hv := (mem_symSubspace_iff v.1).mp v.2 σ (Classical.choose (mset_surjective (mset x)))
    rw [← hσ] at hv
    exact hv.symm
  right_inv f := by
    funext m
    simp only
    rw [Classical.choose_spec (mset_surjective m)]

lemma finrank_symSubspace (hd : 0 < d) :
    Module.finrank ℂ (symSubspace n d) = Nat.choose (n + d - 1) (d - 1) := by
  rw [LinearEquiv.finrank_eq symEquiv, Module.finrank_fintype_fun_eq_card,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show d + n - 1 = n + d - 1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)


lemma finner_sub_right {ι : Type} [Fintype ι] (ψ φ φ' : ι → ℂ) :
    inner ψ (φ - φ') = inner ψ φ - inner ψ φ' := by
  unfold FullyConnectedAreaLaw.inner; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_); simp [mul_sub]

lemma finner_smul_right {ι : Type} [Fintype ι] (ψ φ : ι → ℂ) (c : ℂ) :
    inner ψ (c • φ) = c * inner ψ φ := by
  unfold FullyConnectedAreaLaw.inner; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_); simp; ring

lemma finner_zero_right {ι : Type} [Fintype ι] (ψ : ι → ℂ) : inner ψ 0 = 0 := by
  unfold FullyConnectedAreaLaw.inner; simp

lemma vnorm_sq_eq {ι : Type} [Fintype ι] (ψ : ι → ℂ) : vnorm ψ ^ 2 = (inner ψ ψ).re := by
  unfold vnorm FullyConnectedAreaLaw.inner
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _)), Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.normSq_apply]
  simp [Complex.mul_re]

lemma finner_self_im {ι : Type} [Fintype ι] (ψ : ι → ℂ) : (inner ψ ψ).im = 0 := by
  unfold FullyConnectedAreaLaw.inner
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  simp [Complex.mul_im]; ring

lemma eq_zero_of_vnorm {ι : Type} [Fintype ι] (ψ : ι → ℂ) (h : vnorm ψ ^ 2 ≤ 0) : ψ = 0 := by
  unfold vnorm at h
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _))] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg (ψ x))).mp
    (le_antisymm h (Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _)))
  funext x
  exact Complex.normSq_eq_zero.mp (h0 x (Finset.mem_univ x))

/-- A nondegenerate gapped ground state is the only eigenvector at `E₀`, up to scalars. -/
lemma ground_unique {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (Ω : ι → ℂ)
    (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState H Ω E0 Δ) (w : ι → ℂ)
    (hw : H *ᵥ w = (E0 : ℂ) • w) : w = (inner Ω w) • Ω := by
  obtain ⟨hΩn, hHΩ, hgap⟩ := hgs
  have hΩΩ : inner Ω Ω = 1 := by
    have h1 := vnorm_sq_eq Ω
    rw [hΩn, one_pow] at h1
    apply Complex.ext
    · rw [← h1]; simp
    · rw [finner_self_im]; simp
  set c := inner Ω w with hcdef
  set ψ := w - c • Ω with hψ
  have horth : inner Ω ψ = 0 := by
    rw [hψ, finner_sub_right, finner_smul_right, hΩΩ, mul_one, sub_self]
  have hHψ : H *ᵥ ψ = (E0 : ℂ) • ψ := by
    rw [hψ, Matrix.mulVec_sub, Matrix.mulVec_smul, hw, hHΩ, smul_sub, smul_comm c (E0 : ℂ) Ω]
  have hKψ : (H - (E0 : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ ψ = 0 := by
    rw [Matrix.sub_mulVec, hHψ, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hg := hgap ψ horth
  unfold expect at hg
  rw [hKψ, finner_zero_right, Complex.zero_re] at hg
  have hψ0 : ψ = 0 := eq_zero_of_vnorm ψ (by nlinarith [sq_nonneg (vnorm ψ)])
  rw [hψ, sub_eq_zero] at hψ0
  exact hψ0

end L4Aux

open L4Aux in
/-- **Lemma 4** (symmetry sector of the unique ground state). arXiv:2411.02140v3, Lemma 4,
SI p. 20 (PDF 31).

Let `H` be a Hermitian operator on `(ℂ^d)^{⊗n}` with `n > d`, uniform (`[H, P_π] = 0` for all
`π ∈ S_n`), with a nondegenerate ground state `Ω` (energy `E₀`, gap at least `Δ > 0`). Then
`P_π Ω = Ω` for every `π` (`Ω ∈ Sym^n(ℂ^d)`), and `dim Sym^n(ℂ^d) = C(n + d − 1, d − 1)`. -/
theorem solution {n d : ℕ} (H : Op n d) (hH : H.IsHermitian) (hdn : d < n) (huni : IsUniform H)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState H Ω E0 Δ) :
    (∀ π : Equiv.Perm (Fin n), permOp π *ᵥ Ω = Ω) ∧
    Module.finrank ℂ (symSubspace n d) = Nat.choose (n + d - 1) (d - 1) := by
  have hΩΩ : inner Ω Ω = 1 := by
    have h1 := vnorm_sq_eq Ω
    rw [hgs.1, one_pow] at h1
    apply Complex.ext
    · rw [← h1]; simp
    · rw [finner_self_im]; simp
  have hd : 0 < d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    subst hd0'
    have hemp : IsEmpty (Cfg n 0) := ⟨fun x => (x ⟨0, by omega⟩).elim0⟩
    have : inner Ω Ω = 0 := by
      unfold FullyConnectedAreaLaw.inner
      exact Finset.sum_of_isEmpty _
    rw [hΩΩ] at this
    exact one_ne_zero this
  refine ⟨?_, finrank_symSubspace hd⟩
  -- the character `c π = ⟨Ω, P_π Ω⟩`
  set c : Equiv.Perm (Fin n) → ℂ := fun π => inner Ω (permOp π *ᵥ Ω) with hcdef
  have hc : ∀ π, permOp π *ᵥ Ω = c π • Ω := by
    intro π
    apply ground_unique H Ω E0 Δ hΔ hgs
    rw [Matrix.mulVec_mulVec, huni π, ← Matrix.mulVec_mulVec, hgs.2.1, Matrix.mulVec_smul]
  have hmul : ∀ (π σ : Equiv.Perm (Fin n)) (v : Vec n d),
      permOp (π * σ) *ᵥ v = permOp π *ᵥ (permOp σ *ᵥ v) := by
    intro π σ v
    funext y
    rw [permOp_mulVec, permOp_mulVec, permOp_mulVec]
    rfl
  have hscal : ∀ a b : ℂ, a • Ω = b • Ω → a = b := by
    intro a b h
    have := congrArg (fun v => inner Ω v) h
    simp only [finner_smul_right, hΩΩ, mul_one] at this
    exact this
  have hcmul : ∀ π σ, c (π * σ) = c π * c σ := by
    intro π σ
    apply hscal
    rw [← hc, hmul, hc σ, Matrix.mulVec_smul, hc π, smul_smul, mul_comm]
  have hc1 : c 1 = 1 := by
    apply hscal
    rw [← hc, one_smul]
    funext y
    rw [permOp_mulVec]
    rfl
  have hconj : ∀ g τ, c (g * τ * g⁻¹) = c τ := by
    intro g τ
    rw [hcmul, hcmul, mul_comm (c g), mul_assoc, ← hcmul, mul_inv_cancel, hc1, mul_one]
  have hswap_one : ∀ a b : Fin n, a ≠ b → c (Equiv.swap a b) = 1 := by
    intro a b hab
    by_contra hne
    have hsq : c (Equiv.swap a b) * c (Equiv.swap a b) = 1 := by
      rw [← hcmul, Equiv.swap_mul_self, hc1]
    have hneg : c (Equiv.swap a b) = -1 := by
      have : (c (Equiv.swap a b) - 1) * (c (Equiv.swap a b) + 1) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · linear_combination h
    have hall : ∀ a' b' : Fin n, a' ≠ b' → c (Equiv.swap a' b') = -1 := by
      intro a' b' hab'
      obtain ⟨g, hg⟩ := isConj_iff.mp (Equiv.Perm.isConj_swap hab hab')
      rw [← hg, hconj, hneg]
    have hzero : ∀ x, Ω x = 0 := by
      intro x
      obtain ⟨a', b', hab', hx⟩ := Fintype.exists_ne_map_eq_of_card_lt x
        (by rw [Fintype.card_fin, Fintype.card_fin]; exact hdn)
      have h1 := congrFun (hc (Equiv.swap a' b')) x
      rw [permOp_mulVec, hall a' b' hab'] at h1
      have hxs : x ∘ (Equiv.swap a' b') = x := by
        funext i
        simp only [Function.comp_apply]
        rcases eq_or_ne i a' with hi | hi
        · rw [hi, Equiv.swap_apply_left, hx]
        · rcases eq_or_ne i b' with hi' | hi'
          · rw [hi', Equiv.swap_apply_right, hx]
          · rw [Equiv.swap_apply_of_ne_of_ne hi hi']
      rw [hxs] at h1
      simp only [Pi.smul_apply, smul_eq_mul, neg_mul, one_mul] at h1
      have : (2 : ℂ) * Ω x = 0 := by linear_combination h1
      simpa using this
    have : inner Ω Ω = 0 := by
      unfold FullyConnectedAreaLaw.inner
      simp [hzero]
    rw [hΩΩ] at this
    exact one_ne_zero this
  have hall1 : ∀ π, c π = 1 := by
    intro π
    induction π using Equiv.Perm.swap_induction_on with
    | one => exact hc1
    | swap_mul f x y hxy ih => rw [hcmul, hswap_one x y hxy, ih, one_mul]
  intro π
  rw [hc π, hall1 π, one_smul]
