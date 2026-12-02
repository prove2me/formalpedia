-- Prove2me | solution 1 for SymNormLoad.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:54:12.116473+00:00
-- url     : https://prove2.me/submissions/a0cb66a5-0a70-4056-bf58-8113b868f2c3

import Mathlib
import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_1e.hex_44.Def_SymNormLoad_IsLoadTransform
import Theorems.hex_55.hex_b5.Thm_SymNormLoad_lemma_2_3

section
namespace SymNormLoad.Dev.Lem25

open Set

theorem phiBar_nonneg {M : ℕ} {Ψ : (Fin M → ℝ) → ℝ} (hΨ : IsMonotoneSymmetricNorm Ψ) (s : ℝ) :
    0 ≤ phiBar Ψ s := by
  unfold phiBar
  simp only
  set s' : ℝ := max 0 (min s (M : ℝ)) with hs'
  have h0 : 0 ≤ s' := le_max_left _ _
  set k : ℕ := ⌊s'⌋₊ with hk
  have h1 : (k : ℝ) ≤ s' := Nat.floor_le h0
  have h2 : s' < k + 1 := Nat.lt_floor_add_one s'
  have p1 : 0 ≤ phi Ψ k := hΨ.nonneg _
  have p2 : 0 ≤ phi Ψ (k + 1) := hΨ.nonneg _
  have e : phi Ψ k + (s' - k) * (phi Ψ (k + 1) - phi Ψ k)
      = (1 - (s' - k)) * phi Ψ k + (s' - k) * phi Ψ (k + 1) := by ring
  rw [e]
  have a1 : 0 ≤ 1 - (s' - k) := by linarith
  have a2 : 0 ≤ s' - k := by linarith
  positivity

theorem phiBar_M {M : ℕ} (Ψ : (Fin M → ℝ) → ℝ) : phiBar Ψ (M : ℝ) = phi Ψ M := by
  unfold phiBar
  simp

theorem phi_M_pos {M : ℕ} (hM : 2 ≤ M) {Ψ : (Fin M → ℝ) → ℝ} (hΨ : IsMonotoneSymmetricNorm Ψ) :
    0 < phi Ψ M := by
  have hne : Ψ (flatVec M M) ≠ 0 := by
    intro h
    have := hΨ.eq_zero _ h
    have h2 := congrFun this ⟨0, by omega⟩
    simp [flatVec] at h2
    omega
  exact lt_of_le_of_ne (hΨ.nonneg _) (Ne.symm hne)

theorem phiBar_pos {M : ℕ} (hM : 2 ≤ M) {Ψ : (Fin M → ℝ) → ℝ} (hΨ : IsMonotoneSymmetricNorm Ψ)
    {s : ℝ} (hs : 0 < s) (hsM : s ≤ M) : 0 < phiBar Ψ s := by
  have h23 := (lemma_2_3 M hM Ψ hΨ).2
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have := h23 ⟨hs, hsM⟩ ⟨hMpos, le_refl _⟩ hsM
  simp only [phiBar_M] at this
  have hp := phi_M_pos hM hΨ
  have : 0 < phiBar Ψ s / s := lt_of_lt_of_le (by positivity) this
  exact (div_pos_iff_of_pos_right hs).1 this

theorem main (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ) (hh : IsLoadTransform Ψ h) :
    StrictMonoOn h (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) h ∧
      ConvexOn ℝ (Set.Ici 0) (fun t => Real.exp (h t)) ∧
      ∀ b : ℝ, 0 ≤ b →
        MonotoneOn (fun L => Real.exp (h (L + b)) - Real.exp (h L)) (Set.Ici 0) := by
  obtain ⟨h0, hd⟩ := hh
  have h23 := lemma_2_3 M hM Ψ hΨ
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hc : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set c := Real.log (3 / 2) with hcdef
  have hcont : ContinuousOn h (Ici 0) := fun t ht => (hd t ht).continuousWithinAt
  have hAt : ∀ t : ℝ, 0 < t → HasDerivAt h (c * phiBar Ψ ((M : ℝ) * Real.exp (-h t))) t :=
    fun t ht => (hd t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  have hdiff : DifferentiableOn ℝ h (interior (Ici (0 : ℝ))) := by
    rw [hint]; exact fun t ht => (hAt t ht).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t : ℝ, 0 < t → deriv h t = c * phiBar Ψ ((M : ℝ) * Real.exp (-h t)) :=
    fun t ht => (hAt t ht).deriv
  have hmono : MonotoneOn h (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff
    rw [hint]
    intro t ht
    rw [hderiv t ht]
    exact mul_nonneg hc.le (phiBar_nonneg hΨ _)
  have hnn : ∀ t, 0 ≤ t → 0 ≤ h t := fun t ht => by
    have := hmono (le_refl (0:ℝ) : (0:ℝ) ∈ Ici 0) ht ht; rw [h0] at this; exact this
  have hsM : ∀ t, 0 ≤ t → (M : ℝ) * Real.exp (-h t) ≤ M := fun t ht => by
    have : Real.exp (-h t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith [hnn t ht]
    nlinarith
  have hspos : ∀ t, 0 < (M : ℝ) * Real.exp (-h t) := fun t => by positivity
  have hstrict : StrictMonoOn h (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
    rw [hint]
    intro t ht
    rw [hderiv t ht]
    exact mul_pos hc (phiBar_pos hM hΨ (hspos t) (hsM t ht.le))
  -- the argument of phiBar decreases
  have hsanti : ∀ x y, 0 ≤ x → x ≤ y → (M : ℝ) * Real.exp (-h y) ≤ M * Real.exp (-h x) := by
    intro x y hx hxy
    have := hmono hx (le_trans hx hxy) hxy
    have : Real.exp (-h y) ≤ Real.exp (-h x) := Real.exp_le_exp.2 (by linarith)
    nlinarith
  have hIcc : ∀ t, 0 ≤ t → (M : ℝ) * Real.exp (-h t) ∈ Icc (0:ℝ) M :=
    fun t ht => ⟨(hspos t).le, hsM t ht⟩
  have hdanti : AntitoneOn (deriv h) (interior (Ici (0:ℝ))) := by
    rw [hint]
    intro x hx y hy hxy
    rw [hderiv x hx, hderiv y hy]
    have := h23.1 (hIcc y hy.le) (hIcc x hx.le) (hsanti x y hx.le hxy)
    exact mul_le_mul_of_nonneg_left this hc.le
  refine ⟨hstrict, hdanti.concaveOn_of_deriv (convex_Ici 0) hcont hdiff, ?_, ?_⟩
  · -- convexity of exp ∘ h
    have hcont' : ContinuousOn (fun t => Real.exp (h t)) (Ici 0) := Real.continuous_exp.comp_continuousOn hcont
    have hAt' : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => Real.exp (h t))
        (c * M * (phiBar Ψ ((M : ℝ) * Real.exp (-h t)) / ((M : ℝ) * Real.exp (-h t)))) t := by
      intro t ht
      have := (hAt t ht).exp
      convert this using 1
      have : Real.exp (-h t) ≠ 0 := Real.exp_ne_zero _
      have e : Real.exp (h t) = (Real.exp (-h t))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [e]
      field_simp
    have hdiff' : DifferentiableOn ℝ (fun t => Real.exp (h t)) (interior (Ici (0 : ℝ))) := by
      rw [hint]; exact fun t ht => (hAt' t ht).differentiableAt.differentiableWithinAt
    apply MonotoneOn.convexOn_of_deriv (convex_Ici 0) hcont' hdiff'
    rw [hint]
    intro x hx y hy hxy
    rw [(hAt' x hx).deriv, (hAt' y hy).deriv]
    have hr := h23.2 ⟨hspos y, hsM y hy.le⟩ ⟨hspos x, hsM x hx.le⟩ (hsanti x y hx.le hxy)
    have hcM : 0 ≤ c * M := by positivity
    exact mul_le_mul_of_nonneg_left hr hcM
  · intro b hb
    set g : ℝ → ℝ := fun t => Real.exp (h t) with hg
    have hcont' : ContinuousOn g (Ici 0) := Real.continuous_exp.comp_continuousOn hcont
    have hAt' : ∀ t : ℝ, 0 < t → HasDerivAt g
        (c * M * (phiBar Ψ ((M : ℝ) * Real.exp (-h t)) / ((M : ℝ) * Real.exp (-h t)))) t := by
      intro t ht
      have := (hAt t ht).exp
      convert this using 1
      have : Real.exp (-h t) ≠ 0 := Real.exp_ne_zero _
      have e : Real.exp (h t) = (Real.exp (-h t))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [e]
      field_simp
    have hcont2 : ContinuousOn (fun L => g (L + b) - g L) (Ici 0) := by
      apply ContinuousOn.sub
      · exact hcont'.comp (continuousOn_id.add continuousOn_const)
          (fun L hL => by simp only [mem_Ici] at hL ⊢; linarith)
      · exact hcont'
    have hD : ∀ L : ℝ, 0 < L → HasDerivAt (fun L => g (L + b) - g L)
        (c * M * (phiBar Ψ ((M : ℝ) * Real.exp (-h (L + b))) / ((M : ℝ) * Real.exp (-h (L + b))))
          - c * M * (phiBar Ψ ((M : ℝ) * Real.exp (-h L)) / ((M : ℝ) * Real.exp (-h L)))) L := by
      intro L hL
      have h1 := hAt' (L + b) (by linarith)
      have h2 := hAt' L hL
      have h3 : HasDerivAt (fun L => g (L + b))
          (c * M * (phiBar Ψ ((M : ℝ) * Real.exp (-h (L + b))) / ((M : ℝ) * Real.exp (-h (L + b))))) L := by
        simpa using h1.comp_add_const L b
      exact h3.sub h2
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont2
    · rw [hint]; exact fun L hL => (hD L hL).differentiableAt.differentiableWithinAt
    · rw [hint]
      intro L hL
      rw [(hD L hL).deriv, sub_nonneg]
      have hr := h23.2 ⟨hspos (L + b), hsM (L + b) (by linarith [hL.out])⟩
        ⟨hspos L, hsM L hL.out.le⟩ (hsanti L (L + b) hL.out.le (by linarith))
      have hcM : 0 ≤ c * M := by positivity
      exact mul_le_mul_of_nonneg_left hr hcM

end SymNormLoad.Dev.Lem25

namespace SymNormLoad

theorem chk_lemma_2_5 (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ) (hh : IsLoadTransform Ψ h) :
    StrictMonoOn h (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) h ∧
      ConvexOn ℝ (Set.Ici 0) (fun t => Real.exp (h t)) ∧
      ∀ b : ℝ, 0 ≤ b →
        MonotoneOn (fun L => Real.exp (h (L + b)) - Real.exp (h L)) (Set.Ici 0) :=
  Dev.Lem25.main M hM Ψ hΨ h hh

end SymNormLoad

end

theorem solution : type_of% @SymNormLoad.chk_lemma_2_5 := @SymNormLoad.chk_lemma_2_5
