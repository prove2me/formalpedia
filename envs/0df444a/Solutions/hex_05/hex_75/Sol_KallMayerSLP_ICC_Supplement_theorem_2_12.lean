-- Prove2me | solution 1 for KallMayerSLP.ICC.Supplement.theorem_2_12
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:16:49.530064+00:00
-- url     : https://prove2.me/submissions/72e88487-b3b7-413c-b613-817bdbe68d7a

import Mathlib
import Definitions.hex_59.hex_ef.Def_KallMayerSLP_NormalCC_IsMultivariateNormal
import Definitions.hex_33.hex_c1.Def_KallMayerSLP_ICC_Supplement_entryVec
import Definitions.hex_6b.hex_3c.Def_KallMayerSLP_ICC_Supplement_colCov
import Definitions.hex_d2.hex_be.Def_KallMayerSLP_ICC_Supplement_rowCov
import Definitions.hex_00.hex_64.Def_KallMayerSLP_ICC_Supplement_setA

open Matrix MeasureTheory ProbabilityTheory

open KallMayerSLP
open KallMayerSLP.ICC
open KallMayerSLP.ICC.Supplement

/-- **Theorem 2.12 (Prékopa): joint normal probability constraints with proportional covariance
blocks are convex for `α ≥ ½`.**
Kall & Mayer, *Stochastic Linear Programming* (2005), Chapter 2, Theorem 2.12, p.139 (PDF 149):
"Let us assume that `ζ` has a joint multivariate normal distribution and that
1. either there exists an `((n + 1) × (n + 1))` matrix `S` and a symmetric positive semidefinite
   matrix `C`, such that `C^(i,j) = S_ij C` holds `∀ i, j`,
2. or there exists an `(s × s)` matrix `S̄` and a symmetric positive semidefinite matrix `C̄`, such
   that `C̄^(i,j) = S̄_ij C̄` holds, `∀ i, j`.
In both cases, if `α ≥ ½` then `𝒜(α)` is a convex set."

Here `ζ` is the vector of all `s(n+1)` entries of `(T(ξ), h(ξ))` (`entryVec`), `C^(i,j)` the
`s × s` (cross-)covariance blocks of the columns (`colCov`), `C̄^(i,j)` the `(n+1) × (n+1)`
(cross-)covariance blocks of the rows (`rowCov`), and `𝒜(α) = {x | ℙ(T(ξ)x ≤ h(ξ)) ≥ α}`
(`setA`).

**Formalization Note.** `P` is the law of `ξ` on `Ξ`. Joint normality is the book's
Definition 2.1 (the published `KallMayerSLP.NormalCC.IsMultivariateNormal`, degenerate normals
allowed) applied to the vector of entries. `S` and `S̄` are arbitrary real matrices and `C`, `C̄`
are symmetric positive semidefinite (`Matrix.PosSemidef`); no nonsingularity is assumed (the book
proves the case `S` nonsingular, resp. `C̄` positive definite, and cites Prékopa [234] for the
general case). The two alternatives are one disjunctive hypothesis. `α` is any real `≥ ½`. -/
theorem solution {Ξ : Type} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    {s n : ℕ} (T : Ξ → Matrix (Fin s) (Fin n) ℝ) (h : Ξ → Fin s → ℝ)
    (hnormal : KallMayerSLP.NormalCC.IsMultivariateNormal P (entryVec T h))
    (hcov :
      (∃ (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (C : Matrix (Fin s) (Fin s) ℝ),
          C.PosSemidef ∧ ∀ i j, colCov P T h i j = S i j • C) ∨
      (∃ (Sbar : Matrix (Fin s) (Fin s) ℝ) (Cbar : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
          Cbar.PosSemidef ∧ ∀ i j, rowCov P T h i j = Sbar i j • Cbar))
    (α : ℝ) (hα : 1 / 2 ≤ α) :
    Convex ℝ (setA P T h α) := by
      set_option maxHeartbeats 4000000 in
      (
        have hpl1 : ∀ (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ (f g k : ℝ → ℝ), Measurable f → Measurable g → Measurable k →
            (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
            (∀ x, 0 ≤ k x) → (∀ x, k x ≤ 1) →
            (∀ x y, f x ^ θ * g y ^ (1 - θ) ≤ k (θ * x + (1 - θ) * y)) →
            (∫ x, f x ∂(gaussianReal 0 1)) ^ θ * (∫ x, g x ∂(gaussianReal 0 1)) ^ (1 - θ)
              ≤ ∫ x, k x ∂(gaussianReal 0 1) := by
          intro θ hθ0 hθ1 f g k hf hg hk hf0 hf1 hg0 hg1 hk0 hk1 hfgk
          open Set in
          have hintγ : ∀ h : ℝ → ℝ, Measurable h → (∀ x, 0 ≤ h x) → (∀ x, h x ≤ 1) →
              Integrable h (gaussianReal 0 1) := by
            intro h hh hh0 hh1
            refine Integrable.of_bound hh.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (hh0 x)]; exact hh1 x
          rcases eq_or_lt_of_le hθ0 with h0 | hθpos
          · subst h0
            simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
            apply integral_mono (hintγ g hg hg0 hg1) (hintγ k hk hk0 hk1)
            intro y
            have := hfgk 0 y
            simpa using this
          rcases eq_or_lt_of_le hθ1 with h1 | hθlt1
          · subst h1
            simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
            apply integral_mono (hintγ f hf hf0 hf1) (hintγ k hk hk0 hk1)
            intro x
            have := hfgk x 0
            simpa using this
          open Set in
          open Pointwise Set in
          have hBMc : ∀ A B C : Set ℝ, MeasurableSet C → IsCompact A → IsCompact B → A.Nonempty → B.Nonempty →
              (∀ x ∈ A, ∀ y ∈ B, θ * x + (1 - θ) * y ∈ C) →
              ENNReal.ofReal θ * volume A + ENNReal.ofReal (1 - θ) * volume B ≤ volume C := by
            intro A B C hC hA hB hAn hBn hABC
            set a := sSup A
            set b := sInf B
            have ha : a ∈ A := hA.sSup_mem hAn
            have hb : b ∈ B := hB.sInf_mem hBn
            set p := θ * a + (1 - θ) * b
            rw [← measure_inter_add_sdiff C (measurableSet_Iic (a := p))]
            gcongr
            · have h1 : ((1 - θ) * b) +ᵥ (θ • A) ⊆ C ∩ Iic p := by
                rintro z hz
                obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
                obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hw
                have hxa : x ≤ a := le_csSup hA.bddAbove hx
                refine ⟨?_, ?_⟩
                · simp only [vadd_eq_add, smul_eq_mul]
                  rw [add_comm]; exact hABC x hx b hb
                · simp only [vadd_eq_add, smul_eq_mul, mem_Iic, p]
                  nlinarith
              calc ENNReal.ofReal θ * volume A = volume (((1 - θ) * b) +ᵥ (θ • A)) := by
                    rw [measure_vadd, Measure.addHaar_smul_of_nonneg _ hθ0]; simp
                _ ≤ _ := measure_mono h1
            · have h1 : ((θ * a) +ᵥ ((1 - θ) • B)) \ {p} ⊆ C \ Iic p := by
                rintro z ⟨hz, hzp⟩
                obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
                obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hw
                have hyb : b ≤ y := csInf_le hB.bddBelow hy
                simp only [vadd_eq_add, smul_eq_mul, mem_singleton_iff] at hzp ⊢
                refine ⟨hABC a ha y hy, ?_⟩
                simp only [mem_Iic, p, not_le]
                have : (1 - θ) * b ≤ (1 - θ) * y := by nlinarith
                exact lt_of_le_of_ne (by linarith) (fun h => hzp (by rw [← h]))
              calc ENNReal.ofReal (1 - θ) * volume B = volume (((θ * a) +ᵥ ((1 - θ) • B)) \ {p}) := by
                    rw [measure_sdiff_null (Real.volume_singleton), measure_vadd,
                      Measure.addHaar_smul_of_nonneg _ (by linarith)]; simp
                _ ≤ _ := measure_mono h1
          open Set in
          have hBM : ∀ A B C : Set ℝ, MeasurableSet A → MeasurableSet B → MeasurableSet C → A.Nonempty → B.Nonempty →
              (∀ x ∈ A, ∀ y ∈ B, θ * x + (1 - θ) * y ∈ C) →
              ENNReal.ofReal θ * volume A + ENNReal.ofReal (1 - θ) * volume B ≤ volume C := by
            intro A B C hA hB hC hAn hBn hABC
            obtain ⟨a0, ha0⟩ := hAn
            obtain ⟨b0, hb0⟩ := hBn
            have key : ∀ (X : Set ℝ), MeasurableSet X → ∀ c : ENNReal,
                c * volume X = ⨆ K, ⨆ (_ : K ⊆ X ∧ IsCompact K), c * volume K := by
              intro X hX c
              rw [hX.measure_eq_iSup_isCompact]
              simp [ENNReal.mul_iSup, iSup_and]
            rw [key A hA, key B hB]
            refine ENNReal.biSup_add_biSup_le' ⟨∅, empty_subset _, isCompact_empty⟩
              ⟨∅, empty_subset _, isCompact_empty⟩ ?_
            rintro K1 ⟨hK1, hK1c⟩ K2 ⟨hK2, hK2c⟩
            have := hBMc (insert a0 K1) (insert b0 K2) C hC (hK1c.insert a0) (hK2c.insert b0)
              (insert_nonempty _ _) (insert_nonempty _ _) (by
                intro x hx y hy
                exact hABC x (insert_subset ha0 hK1 hx) y (insert_subset hb0 hK2 hy))
            refine le_trans ?_ this
            gcongr <;> exact subset_insert _ _
          have hPL : ∀ F G K : ℝ → ℝ, Measurable F → Measurable G → Measurable K →
              (∀ x, 0 ≤ F x) → (∀ x, F x ≤ 1) → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ 1) → (∀ x, 0 ≤ K x) →
              (∀ t < 1, ∃ x, t < F x) → (∀ t < 1, ∃ x, t < G x) →
              (∀ x y, F x ^ θ * G y ^ (1 - θ) ≤ K (θ * x + (1 - θ) * y)) →
              ENNReal.ofReal θ * (∫⁻ x, ENNReal.ofReal (F x)) + ENNReal.ofReal (1 - θ) * (∫⁻ x, ENNReal.ofReal (G x))
                ≤ ∫⁻ x, ENNReal.ofReal (K x) := by
            intro F G K hF hG hK hF0 hF1 hG0 hG1 hK0 hFs hGs hFGK
            rw [lintegral_eq_lintegral_meas_lt volume (f := F) (ae_of_all _ hF0) hF.aemeasurable,
              lintegral_eq_lintegral_meas_lt volume (f := G) (ae_of_all _ hG0) hG.aemeasurable,
              lintegral_eq_lintegral_meas_lt volume (f := K) (ae_of_all _ hK0) hK.aemeasurable]
            have hanti : ∀ H : ℝ → ℝ, Measurable fun t : ℝ => volume {a : ℝ | t < H a} := by
              intro H
              apply Antitone.measurable
              intro s t hst
              apply measure_mono
              intro x hx
              exact lt_of_le_of_lt hst hx
            have hcut : ∀ H : ℝ → ℝ, (∀ x, H x ≤ 1) →
                ∫⁻ t in Ioi 0, volume {a : ℝ | t < H a} ≤ ∫⁻ t in Ioo 0 1, volume {a : ℝ | t < H a} := by
              intro H hH1
              calc ∫⁻ t in Ioi 0, volume {a : ℝ | t < H a}
                  ≤ ∫⁻ t in Ioo 0 1 ∪ Ici 1, volume {a : ℝ | t < H a} := by
                    apply lintegral_mono_set
                    intro t ht
                    rcases lt_or_ge t 1 with h | h
                    · exact Or.inl ⟨ht, h⟩
                    · exact Or.inr h
                _ ≤ (∫⁻ t in Ioo 0 1, volume {a : ℝ | t < H a}) + ∫⁻ t in Ici 1, volume {a : ℝ | t < H a} :=
                    lintegral_union_le _ _ _
                _ = ∫⁻ t in Ioo 0 1, volume {a : ℝ | t < H a} := by
                    rw [setLIntegral_congr_fun measurableSet_Ici (g := fun _ => 0)]
                    · simp
                    · intro t ht
                      have : {a : ℝ | t < H a} = ∅ := by
                        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
                        exact le_trans (hH1 x) ht
                      simp [this]
            calc ENNReal.ofReal θ * (∫⁻ t in Ioi 0, volume {a : ℝ | t < F a})
                  + ENNReal.ofReal (1 - θ) * (∫⁻ t in Ioi 0, volume {a : ℝ | t < G a})
                ≤ ENNReal.ofReal θ * (∫⁻ t in Ioo 0 1, volume {a : ℝ | t < F a})
                  + ENNReal.ofReal (1 - θ) * (∫⁻ t in Ioo 0 1, volume {a : ℝ | t < G a}) := by
                  exact add_le_add (mul_le_mul_right (hcut F hF1) _) (mul_le_mul_right (hcut G hG1) _)
              _ = ∫⁻ t in Ioo 0 1, (ENNReal.ofReal θ * volume {a : ℝ | t < F a}
                  + ENNReal.ofReal (1 - θ) * volume {a : ℝ | t < G a}) := by
                  rw [lintegral_add_left ((hanti F).const_mul _), lintegral_const_mul _ (hanti F),
                    lintegral_const_mul _ (hanti G)]
              _ ≤ ∫⁻ t in Ioo 0 1, volume {a : ℝ | t < K a} := by
                  apply setLIntegral_mono' measurableSet_Ioo
                  intro t ht
                  obtain ⟨x0, hx0⟩ := hFs t ht.2
                  obtain ⟨y0, hy0⟩ := hGs t ht.2
                  apply hBM _ _ _ (measurableSet_lt measurable_const hF) (measurableSet_lt measurable_const hG)
                    (measurableSet_lt measurable_const hK) ⟨x0, hx0⟩ ⟨y0, hy0⟩
                  intro x hx y hy
                  simp only [mem_setOf_eq] at hx hy ⊢
                  have ht0 : 0 < t := ht.1
                  calc t = t ^ θ * t ^ (1 - θ) := by
                        rw [← Real.rpow_add ht0]; simp
                    _ < F x ^ θ * G y ^ (1 - θ) := by
                        apply mul_lt_mul (Real.rpow_lt_rpow ht0.le hx hθpos)
                          (Real.rpow_le_rpow ht0.le hy.le (by linarith)) (Real.rpow_pos_of_pos ht0 _)
                          (Real.rpow_nonneg (hF0 x) _)
                    _ ≤ _ := hFGK x y
              _ ≤ ∫⁻ t in Ioi 0, volume {a : ℝ | t < K a} := lintegral_mono_set Ioo_subset_Ioi_self
          open Set in
          set φ : ℝ → ℝ := gaussianPDFReal 0 1 with hφdef
          have hφpos : ∀ x, 0 < φ x := fun x => gaussianPDFReal_pos 0 1 x one_ne_zero
          have hφmeas : Measurable φ := measurable_gaussianPDFReal 0 1
          have hφint : Integrable φ := integrable_gaussianPDFReal 0 1
          have hφ1 : ∀ x, φ x ≤ 1 := by
            intro x
            simp only [hφdef, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
            have h1 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
              apply inv_le_one_of_one_le₀
              rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
            have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := by
              rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
            calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ 1 * 1 := by
                  apply mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
              _ = 1 := by ring
          have hφconv : ∀ x y, φ x ^ θ * φ y ^ (1 - θ) ≤ φ (θ * x + (1 - θ) * y) := by
            intro x y
            simp only [hφdef, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
            have hc : 0 < (√(2 * Real.pi))⁻¹ := by positivity
            rw [Real.mul_rpow hc.le (Real.exp_pos _).le, Real.mul_rpow hc.le (Real.exp_pos _).le,
              ← Real.exp_mul, ← Real.exp_mul]
            calc (√(2 * Real.pi))⁻¹ ^ θ * Real.exp (-x ^ 2 / 2 * θ) *
                  ((√(2 * Real.pi))⁻¹ ^ (1 - θ) * Real.exp (-y ^ 2 / 2 * (1 - θ)))
                = ((√(2 * Real.pi))⁻¹ ^ θ * (√(2 * Real.pi))⁻¹ ^ (1 - θ)) *
                  Real.exp (-x ^ 2 / 2 * θ + -y ^ 2 / 2 * (1 - θ)) := by rw [Real.exp_add]; ring
              _ = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2 * θ + -y ^ 2 / 2 * (1 - θ)) := by
                  rw [← Real.rpow_add hc]; simp
              _ ≤ _ := by
                  gcongr
                  nlinarith [sq_nonneg (x - y), mul_pos hθpos (sub_pos.mpr hθlt1)]
          have hnorm : ∀ F : ℝ → ℝ, (∀ x, F x ≤ 1) → (∃ x, 0 < F x) →
              ∃ a, 0 < a ∧ (∀ x, F x ≤ a) ∧ (∀ t < 1, ∃ x, t < F x / a) := by
            intro F hF1 ⟨x0, hx0⟩
            have hbdd : BddAbove (range F) := ⟨1, by rintro _ ⟨x, rfl⟩; exact hF1 x⟩
            have ha : 0 < sSup (range F) := lt_of_lt_of_le hx0 (le_csSup hbdd ⟨x0, rfl⟩)
            refine ⟨sSup (range F), ha, fun x => le_csSup hbdd ⟨x, rfl⟩, ?_⟩
            intro t ht
            have : t * sSup (range F) < sSup (range F) := by nlinarith
            obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty F) this
            exact ⟨x, by rw [lt_div_iff₀ ha]; exact hx⟩
          have hconv : ∀ H : ℝ → ℝ, (∀ x, 0 ≤ H x) → Integrable H →
              ∫⁻ x, ENNReal.ofReal (H x) = ENNReal.ofReal (∫ x, H x) := by
            intro H hH0 hHi
            exact (ofReal_integral_eq_lintegral_ofReal hHi (ae_of_all _ hH0)).symm
          have hint : ∀ h : ℝ → ℝ, Measurable h → (∀ x, 0 ≤ h x) → (∀ x, h x ≤ 1) →
              Integrable (fun x => φ x * h x) := by
            intro h hh hh0 hh1
            refine hφint.mono' (hφmeas.mul hh).aestronglyMeasurable (ae_of_all _ fun x => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφpos x).le (hh0 x))]
            calc φ x * h x ≤ φ x * 1 := by gcongr; exact (hφpos x).le; exact hh1 x
              _ = φ x := mul_one _
          rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
            integral_gaussianReal_eq_integral_smul one_ne_zero,
            integral_gaussianReal_eq_integral_smul one_ne_zero]
          simp only [smul_eq_mul]
          have hpos : ∀ h : ℝ → ℝ, (∀ x, 0 ≤ h x) → ∀ x, 0 ≤ φ x * h x :=
            fun h hh0 x => mul_nonneg (hφpos x).le (hh0 x)
          have hIK0 : 0 ≤ ∫ x, φ x * k x := integral_nonneg (hpos k hk0)
          by_cases hIF : ∫ x, φ x * f x = 0
          · rw [hIF, Real.zero_rpow hθpos.ne', zero_mul]; exact hIK0
          by_cases hIG : ∫ x, φ x * g x = 0
          · rw [hIG, Real.zero_rpow (by linarith), mul_zero]; exact hIK0
          have hex : ∀ h : ℝ → ℝ, (∀ x, 0 ≤ h x) → ∫ x, φ x * h x ≠ 0 → ∃ x, 0 < φ x * h x := by
            intro h hh0 hI
            by_contra hc
            push Not at hc
            have : (fun x => φ x * h x) = fun _ => 0 := funext fun x => le_antisymm (hc x) (hpos h hh0 x)
            exact hI (by rw [this]; simp)
          have hle1 : ∀ h : ℝ → ℝ, (∀ x, 0 ≤ h x) → (∀ x, h x ≤ 1) → ∀ x, φ x * h x ≤ 1 := by
            intro h hh0 hh1 x
            calc φ x * h x ≤ 1 * 1 := mul_le_mul (hφ1 x) (hh1 x) (hh0 x) zero_le_one
              _ = 1 := one_mul 1
          obtain ⟨a, ha, haF, haS⟩ := hnorm _ (hle1 f hf0 hf1) (hex f hf0 hIF)
          obtain ⟨b, hb, hbG, hbS⟩ := hnorm _ (hle1 g hg0 hg1) (hex g hg0 hIG)
          set c := a ^ θ * b ^ (1 - θ) with hc
          have hcpos : 0 < c := mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
          have key := hPL (fun x => φ x * f x / a) (fun x => φ x * g x / b) (fun x => φ x * k x / c)
            ((hφmeas.mul hf).div_const _) ((hφmeas.mul hg).div_const _) ((hφmeas.mul hk).div_const _)
            (fun x => div_nonneg (hpos f hf0 x) ha.le) (fun x => (div_le_one ha).mpr (haF x))
            (fun x => div_nonneg (hpos g hg0 x) hb.le) (fun x => (div_le_one hb).mpr (hbG x))
            (fun x => div_nonneg (hpos k hk0 x) hcpos.le) haS hbS (by
              intro x y
              rw [Real.div_rpow (hpos f hf0 x) ha.le, Real.div_rpow (hpos g hg0 y) hb.le,
                div_mul_div_comm]
              apply div_le_div_of_nonneg_right _ hcpos.le
              rw [Real.mul_rpow (hφpos x).le (hf0 x), Real.mul_rpow (hφpos y).le (hg0 y)]
              calc φ x ^ θ * f x ^ θ * (φ y ^ (1 - θ) * g y ^ (1 - θ))
                  = (φ x ^ θ * φ y ^ (1 - θ)) * (f x ^ θ * g y ^ (1 - θ)) := by ring
                _ ≤ φ (θ * x + (1 - θ) * y) * k (θ * x + (1 - θ) * y) :=
                  mul_le_mul (hφconv x y) (hfgk x y)
                    (mul_nonneg (Real.rpow_nonneg (hf0 x) _) (Real.rpow_nonneg (hg0 y) _))
                    (hφpos _).le)
          rw [hconv _ (fun x => div_nonneg (hpos f hf0 x) ha.le) ((hint f hf hf0 hf1).div_const _),
            hconv _ (fun x => div_nonneg (hpos g hg0 x) hb.le) ((hint g hg hg0 hg1).div_const _),
            hconv _ (fun x => div_nonneg (hpos k hk0 x) hcpos.le) ((hint k hk hk0 hk1).div_const _),
            integral_div, integral_div, integral_div] at key
          set IF := ∫ x, φ x * f x
          set IG := ∫ x, φ x * g x
          set IK := ∫ x, φ x * k x
          have hIF0 : 0 ≤ IF := integral_nonneg (hpos f hf0)
          have hIG0 : 0 ≤ IG := integral_nonneg (hpos g hg0)
          rw [← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) (by positivity)),
            ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
          have amgm := Real.geom_mean_le_arith_mean2_weighted hθ0 (by linarith : 0 ≤ 1 - θ)
            (div_nonneg hIF0 ha.le) (div_nonneg hIG0 hb.le) (by ring)
          rw [Real.div_rpow hIF0 ha.le, Real.div_rpow hIG0 hb.le, div_mul_div_comm] at amgm
          have := amgm.trans key
          rwa [div_le_div_iff_of_pos_right hcpos] at this
        have hPLm : ∀ (m : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → ∀ (f g k : (Fin m → ℝ) → ℝ),
            Measurable f → Measurable g → Measurable k →
            (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
            (∀ x, 0 ≤ k x) → (∀ x, k x ≤ 1) →
            (∀ x y, f x ^ θ * g y ^ (1 - θ) ≤ k (θ • x + (1 - θ) • y)) →
            (∫ x, f x ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1)) ^ θ *
                (∫ x, g x ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1)) ^ (1 - θ)
              ≤ ∫ x, k x ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
          have hbnd : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
              (h : α → ℝ), Measurable h → (∀ x, 0 ≤ h x) → (∀ x, h x ≤ 1) →
              Integrable h μ ∧ 0 ≤ ∫ x, h x ∂μ ∧ ∫ x, h x ∂μ ≤ 1 := by
            intro α _ μ _ h hm h0 h1
            have hi : Integrable h μ := Integrable.of_bound hm.aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
            refine ⟨hi, integral_nonneg h0, ?_⟩
            calc ∫ x, h x ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ := integral_mono hi (integrable_const _) h1
              _ = 1 := by simp
          intro m
          induction m with
          | zero =>
            intro θ hθ0 hθ1 f g k hf hg hk hf0 hf1 hg0 hg1 hk0 hk1 hfgk
            simp only [integral_unique, probReal_univ, one_smul]
            have := hfgk default default
            rw [Subsingleton.elim (θ • (default : Fin 0 → ℝ) + (1 - θ) • default) default] at this
            convert this using 4
          | succ m ih =>
            intro θ hθ0 hθ1 f g k hf hg hk hf0 hf1 hg0 hg1 hk0 hk1 hfgk
            set γ := gaussianReal 0 1
            set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
            have hmp : MeasurePreserving e.symm (γ.prod (Measure.pi fun _ : Fin m => γ))
                (Measure.pi fun _ : Fin (m + 1) => γ) :=
              (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => γ) 0).symm
            have hsplit : ∀ h : (Fin (m + 1) → ℝ) → ℝ, Measurable h → (∀ x, 0 ≤ h x) → (∀ x, h x ≤ 1) →
                ∫ x, h x ∂(Measure.pi fun _ : Fin (m + 1) => γ)
                  = ∫ u, (∫ t, h (e.symm (t, u)) ∂γ) ∂(Measure.pi fun _ : Fin m => γ) := by
              intro h hm h0 h1
              rw [← hmp.integral_comp' (g := h)]
              exact integral_prod_symm _
                (hbnd _ (fun p => h (e.symm p)) (hm.comp e.symm.measurable) (fun _ => h0 _)
                  (fun _ => h1 _)).1
            have hF : ∀ h : (Fin (m + 1) → ℝ) → ℝ, Measurable h → (∀ x, 0 ≤ h x) → (∀ x, h x ≤ 1) →
                Measurable (fun u => ∫ t, h (e.symm (t, u)) ∂γ) ∧
                (∀ u, 0 ≤ ∫ t, h (e.symm (t, u)) ∂γ) ∧ (∀ u, ∫ t, h (e.symm (t, u)) ∂γ ≤ 1) := by
              intro h hm h0 h1
              refine ⟨?_, fun u => ?_, fun u => ?_⟩
              · exact ((hm.comp e.symm.measurable).stronglyMeasurable.integral_prod_left'
                  (μ := γ)).measurable
              · exact (hbnd γ _ (hm.comp (e.symm.measurable.comp (measurable_prodMk_right)))
                  (fun _ => h0 _) (fun _ => h1 _)).2.1
              · exact (hbnd γ _ (hm.comp (e.symm.measurable.comp (measurable_prodMk_right)))
                  (fun _ => h0 _) (fun _ => h1 _)).2.2
            have hlin : ∀ (t t' : ℝ) (u v : Fin m → ℝ),
                e.symm (θ * t + (1 - θ) * t', θ • u + (1 - θ) • v)
                  = θ • e.symm (t, u) + (1 - θ) • e.symm (t', v) := by
              intro t t' u v
              funext j
              refine Fin.cases ?_ (fun j => ?_) j
              · simp [e]
              · simp [e]
            rw [hsplit f hf hf0 hf1, hsplit g hg hg0 hg1, hsplit k hk hk0 hk1]
            obtain ⟨hFm, hF0, hF1⟩ := hF f hf hf0 hf1
            obtain ⟨hGm, hG0, hG1⟩ := hF g hg hg0 hg1
            obtain ⟨hKm, hK0, hK1⟩ := hF k hk hk0 hk1
            refine ih θ hθ0 hθ1 _ _ _ hFm hGm hKm hF0 hF1 hG0 hG1 hK0 hK1 ?_
            intro u v
            have hmeas : ∀ h : (Fin (m + 1) → ℝ) → ℝ, Measurable h → ∀ w : Fin m → ℝ,
                Measurable (fun t : ℝ => h (e.symm (t, w))) := fun h hm w =>
              hm.comp (e.symm.measurable.comp measurable_prodMk_right)
            refine hpl1 θ hθ0 hθ1 (fun t => f (e.symm (t, u))) (fun t => g (e.symm (t, v)))
              (fun t => k (e.symm (t, θ • u + (1 - θ) • v))) (hmeas f hf u) (hmeas g hg v)
              (hmeas k hk _) (fun _ => hf0 _) (fun _ => hf1 _) (fun _ => hg0 _) (fun _ => hg1 _)
              (fun _ => hk0 _) (fun _ => hk1 _) ?_
            intro t t'
            rw [hlin]
            exact hfgk _ _
        have hC1 : ∀ (m s : ℕ) (A A' : Matrix (Fin s) (Fin m) ℝ), A * Aᵀ = A' * A'ᵀ →
            (Measure.pi fun _ : Fin m => gaussianReal 0 1).map (fun v => A *ᵥ v)
              = (Measure.pi fun _ : Fin m => gaussianReal 0 1).map (fun v => A' *ᵥ v) := by
          intro m s A A' hA
          set μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1 with hμ
          let e := MeasurableEquiv.toLp 2 (Fin s → ℝ)
          have hinner : ∀ (x y : Fin s → ℝ), (inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin s)) (WithLp.toLp 2 y)) = x ⬝ᵥ y := by
            intro x y
            simp [PiLp.inner_apply, dotProduct, mul_comm]
          have hinner' : ∀ (x y : Fin m → ℝ), (inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 y)) = x ⬝ᵥ y := by
            intro x y
            simp [PiLp.inner_apply, dotProduct, mul_comm]
          have key : ∀ B : Matrix (Fin s) (Fin m) ℝ, ∀ t : EuclideanSpace ℝ (Fin s),
              charFun ((μ.map (fun v => B *ᵥ v)).map e) t
                = Complex.exp (-(((WithLp.ofLp t) ⬝ᵥ ((B * Bᵀ) *ᵥ WithLp.ofLp t) : ℝ) : ℂ) / 2) := by
            intro B t
            have h1 : charFun ((μ.map (fun v => B *ᵥ v)).map e) t
                = charFun (μ.map (WithLp.toLp 2)) (WithLp.toLp 2 (Bᵀ *ᵥ WithLp.ofLp t)) := by
              rw [Measure.map_map e.measurable (by fun_prop), charFun_apply, charFun_apply,
                integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
              congr 1
              funext v
              congr 3
              have : t = WithLp.toLp 2 (WithLp.ofLp t) := rfl
              simp only [Function.comp, e, MeasurableEquiv.coe_toLp]
              rw [this, hinner, hinner', WithLp.ofLp_toLp]
              rw [mulVec_transpose, dotProduct_comm (B *ᵥ v), dotProduct_mulVec]
              exact dotProduct_comm _ _
            rw [h1, hμ, map_pi_eq_stdGaussian, charFun_stdGaussian]
            congr 2
            rw [← Complex.ofReal_pow, ← real_inner_self_eq_norm_sq, hinner', ← mulVec_mulVec,
              dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
          have hfin : ∀ B : Matrix (Fin s) (Fin m) ℝ, IsProbabilityMeasure ((μ.map (fun v => B *ᵥ v)).map e) := by
            intro B
            have : IsProbabilityMeasure (μ.map (fun v => B *ᵥ v)) :=
              Measure.isProbabilityMeasure_map (by fun_prop)
            exact Measure.isProbabilityMeasure_map (by fun_prop)
          have hmain : (μ.map (fun v => A *ᵥ v)).map e = (μ.map (fun v => A' *ᵥ v)).map e := by
            apply Measure.ext_of_charFun
            funext t
            rw [key, key, hA]
          have := congrArg (fun ν => ν.map e.symm) hmain
          simpa only [MeasurableEquiv.map_symm_map] using this
        have hC2 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ)
            (g : Fin m → Ω → ℝ), HighDimProb.RandomVectors.IsStandardGaussianVector P g →
            P.map (fun ω r => g r ω) = Measure.pi fun _ : Fin m => gaussianReal 0 1 := by
          intro Ω _ P _ m g hg
          obtain ⟨hm, hi, hl⟩ := hg
          rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).1 hi]
          simp only [hl]
        have hC3 : ∀ (m : ℕ) (a : Fin m → ℝ) (b : ℝ), b < 0 →
            (Measure.pi fun _ : Fin m => gaussianReal 0 1).real {w | a ⬝ᵥ w ≤ b} < 1 / 2 := by
          intro m a b hb
          set μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1 with hμ
          have hinner' : ∀ (x y : Fin m → ℝ),
              (inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 y)) = x ⬝ᵥ y := by
            intro x y
            simp [PiLp.inner_apply, dotProduct, mul_comm]
          have haa : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
          set v : NNReal := Real.toNNReal (a ⬝ᵥ a) with hv
          have hvc : (v : ℝ) = a ⬝ᵥ a := Real.coe_toNNReal _ haa
          have hf : Measurable (fun w : Fin m → ℝ => a ⬝ᵥ w) := by fun_prop
          have hlaw : μ.map (fun w => a ⬝ᵥ w) = gaussianReal 0 v := by
            have : IsProbabilityMeasure (μ.map (fun w => a ⬝ᵥ w)) :=
              Measure.isProbabilityMeasure_map hf.aemeasurable
            apply Measure.ext_of_charFun
            funext t
            rw [charFun_gaussianReal, charFun_apply_real, integral_map hf.aemeasurable (by fun_prop)]
            have h1 : ∫ w, Complex.exp (t * (a ⬝ᵥ w : ℝ) * Complex.I) ∂μ
                = charFun (μ.map (WithLp.toLp 2)) (WithLp.toLp 2 (t • a)) := by
              rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
              congr 1
              funext w
              rw [hinner', dotProduct_smul, dotProduct_comm]
              simp [smul_eq_mul]
            rw [h1, hμ, map_pi_eq_stdGaussian, charFun_stdGaussian, ← Complex.ofReal_pow,
              ← real_inner_self_eq_norm_sq, hinner', hvc]
            simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
            push_cast
            ring_nf
          have hset : {w : Fin m → ℝ | a ⬝ᵥ w ≤ b} = (fun w => a ⬝ᵥ w) ⁻¹' Set.Iic b := rfl
          rw [hset, ← map_measureReal_apply hf measurableSet_Iic, hlaw]
          by_cases hv0 : v = 0
          · rw [hv0, gaussianReal_zero_var, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
            have : (0 : ℝ) ∉ Set.Iic b := by simp; linarith
            simp [this]
          · set g := gaussianReal 0 v with hg
            have hsymm : g.real (Set.Ici (-b)) = g.real (Set.Iic b) := by
              have hmap : g.map (fun x => -x) = g := by
                rw [hg, gaussianReal_map_neg, neg_zero]
              conv_lhs => rw [← hmap]
              rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
              congr 1
              ext x
              simp
            have hpos : 0 < g.real (Set.Ioo b (-b)) := by
              have hne : g (Set.Ioo b (-b)) ≠ 0 := by
                intro h0
                have := gaussianReal_absolutelyContinuous' 0 hv0 h0
                rw [Real.volume_Ioo] at this
                simp at this
                linarith
              exact ENNReal.toReal_pos hne (measure_ne_top _ _)
            have hcompl : g.real (Set.Iic b)ᶜ = 1 - g.real (Set.Iic b) := by
              rw [measureReal_compl measurableSet_Iic]
              simp
            have hunion : (Set.Iic b)ᶜ = Set.Ioo b (-b) ∪ Set.Ici (-b) := by
              rw [Set.compl_Iic, Set.Ioo_union_Ici_eq_Ioi (by linarith)]
            have hdisj : Disjoint (Set.Ioo b (-b)) (Set.Ici (-b)) :=
              Set.disjoint_left.2 fun x hx hx' => lt_irrefl _ (hx.2.trans_le hx')
            rw [hunion, measureReal_union hdisj measurableSet_Ici, hsymm] at hcompl
            linarith
        have hD : ∃ (m : ℕ) (g : Fin m → Ξ → ℝ) (A : (Fin n → ℝ) → Matrix (Fin s) (Fin m) ℝ)
            (c : (Fin n → ℝ) → Fin s → ℝ) (q : (Fin n → ℝ) → ℝ) (M : Matrix (Fin s) (Fin s) ℝ),
            HighDimProb.RandomVectors.IsStandardGaussianVector P g ∧
            (∀ (x y : Fin n → ℝ) (t : ℝ), A (t • x + (1 - t) • y) = t • A x + (1 - t) • A y) ∧
            (∀ (x y : Fin n → ℝ) (t : ℝ), c (t • x + (1 - t) • y) = t • c x + (1 - t) • c y) ∧
            (∀ x, ∀ᵐ ξ ∂P, KallMayerSLP.ICC.zetaVec T h x ξ = A x *ᵥ (fun r => g r ξ) + c x) ∧
            (∀ x, A x * (A x)ᵀ = q x • M) := by
          obtain ⟨m, B, μ, g, hg, hae⟩ := hnormal
          obtain ⟨hgm, hgind, hglaw⟩ := hg
          have hmem : ∀ r, MemLp (g r) 2 P := by
            intro r
            have h1 : MemLp id 2 (P.map (g r)) := by
              rw [hglaw r]; exact memLp_id_gaussianReal 2
            exact (memLp_map_measure_iff aestronglyMeasurable_id (hgm r).aemeasurable).mp h1
          have hcovg : ∀ r t, cov[g r, g t; P] = if r = t then 1 else 0 := by
            intro r t
            by_cases hrt : r = t
            · subst hrt
              rw [if_pos rfl, covariance_self (hgm r).aemeasurable, ← variance_id_map (hgm r).aemeasurable,
                hglaw r, variance_id_gaussianReal]
              rfl
            · rw [if_neg hrt]
              exact (hgind.indepFun hrt).covariance_eq_zero (hmem r) (hmem t)
          set Y : Fin ((n + 1) * s) → Ξ → ℝ := fun k ξ => ∑ r, B k r * g r ξ + μ k with hYdef
          have hcovY : ∀ k l, cov[Y k, Y l; P] = ∑ r, B k r * B l r := by
            intro k l
            have hint : ∀ k, Integrable (fun ξ => ∑ r, B k r * g r ξ) P := fun k =>
              integrable_finsetSum _ (fun r _ => ((hmem r).integrable one_le_two).const_mul _)
            simp only [hYdef]
            rw [covariance_add_const_left (hint k), covariance_add_const_right (hint l),
              covariance_fun_sum_fun_sum (fun r => (hmem r).const_mul _) (fun r => (hmem r).const_mul _)]
            simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcovg]
            simp [Finset.sum_ite_eq]
          have hcongr : ∀ {X X' Z Z' : Ξ → ℝ}, X =ᵐ[P] X' → Z =ᵐ[P] Z' →
              cov[X, Z; P] = cov[X', Z'; P] := by
            intro X X' Z Z' hX hZ
            unfold covariance
            rw [integral_congr_ae hX, integral_congr_ae hZ]
            apply integral_congr_ae
            filter_upwards [hX, hZ] with ξ h1 h2
            rw [h1, h2]
          have hentry : ∀ ξ (i : Fin s) (j : Fin (n + 1)),
              entryVec T h ξ (finProdFinEquiv (j, i)) = augMatrix T h ξ i j := by
            intro ξ i j
            simp [entryVec]
          have haug : ∀ i j, (fun ξ => augMatrix T h ξ i j) =ᵐ[P] Y (finProdFinEquiv (j, i)) := by
            intro i j
            filter_upwards [hae] with ξ hξ
            rw [← hentry, hξ]
            simp [hYdef, Matrix.mulVec, dotProduct]
          have caug : ∀ i k j l, cov[fun ξ => augMatrix T h ξ i k, fun ξ => augMatrix T h ξ j l; P] =
              ∑ r, B (finProdFinEquiv (k, i)) r * B (finProdFinEquiv (l, j)) r := by
            intro i k j l
            rw [hcongr (haug i k) (haug j l), hcovY]
          set xt : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun x => Fin.snoc (α := fun _ => ℝ) x (-1) with hxtdef
          have hxt : ∀ (x y : Fin n → ℝ) (t : ℝ), xt (t • x + (1 - t) • y) = t • xt x + (1 - t) • xt y := by
            intro x y t
            funext j
            refine Fin.lastCases ?_ (fun j => ?_) j
            · simp [hxtdef]; ring
            · simp [hxtdef]
          set A : (Fin n → ℝ) → Matrix (Fin s) (Fin m) ℝ :=
            fun x => Matrix.of fun i r => ∑ j, xt x j * B (finProdFinEquiv (j, i)) r with hAdef
          set c : (Fin n → ℝ) → Fin s → ℝ :=
            fun x i => ∑ j, xt x j * μ (finProdFinEquiv (j, i)) with hcdef
          have hA : ∀ (x y : Fin n → ℝ) (t : ℝ), A (t • x + (1 - t) • y) = t • A x + (1 - t) • A y := by
            intro x y t
            ext i r
            simp only [hAdef, hxt, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
          have hc : ∀ (x y : Fin n → ℝ) (t : ℝ), c (t • x + (1 - t) • y) = t • c x + (1 - t) • c y := by
            intro x y t
            funext i
            simp only [hcdef, hxt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
              Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
          have hzeta : ∀ x, ∀ᵐ ξ ∂P, KallMayerSLP.ICC.zetaVec T h x ξ = A x *ᵥ (fun r => g r ξ) + c x := by
            intro x
            filter_upwards [hae] with ξ hξ
            funext i
            have e1 : (A x *ᵥ (fun r => g r ξ) + c x) i =
                ∑ j, xt x j * entryVec T h ξ (finProdFinEquiv (j, i)) := by
              rw [hξ]
              simp only [hAdef, hcdef, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
                Finset.sum_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
            rw [e1]
            simp only [hentry]
            rw [Fin.sum_univ_castSucc]
            simp [hxtdef, augMatrix, KallMayerSLP.ICC.zetaVec, Matrix.mulVec, dotProduct, mul_comm]
            ring
          have hAA : ∀ x a b, (A x * (A x)ᵀ) a b = ∑ i, ∑ j, xt x i * xt x j *
              cov[fun ξ => augMatrix T h ξ a i, fun ξ => augMatrix T h ξ b j; P] := by
            intro x a b
            simp only [caug, hAdef, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
              Finset.sum_mul, Finset.mul_sum]
            conv_lhs => enter [2, r]; rw [Finset.sum_comm]
            conv_lhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            conv_lhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            refine Finset.sum_congr rfl (fun r _ => ?_)
            ring
          rcases hcov with ⟨S, C, -, hSC⟩ | ⟨Sbar, Cbar, -, hSC⟩
          · refine ⟨m, g, A, c, fun x => ∑ i, ∑ j, xt x i * xt x j * S i j, C, ⟨hgm, hgind, hglaw⟩,
              hA, hc, hzeta, ?_⟩
            intro x
            ext k l
            rw [hAA]
            have e : ∀ i j, cov[fun ξ => augMatrix T h ξ k i, fun ξ => augMatrix T h ξ l j; P] =
                S i j * C k l := by
              intro i j
              have := congrFun (congrFun (hSC i j) k) l
              simpa [colCov] using this
            simp only [e, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            ring
          · refine ⟨m, g, A, c, fun x => ∑ i, ∑ j, xt x i * xt x j * Cbar i j, Sbar, ⟨hgm, hgind, hglaw⟩,
              hA, hc, hzeta, ?_⟩
            intro x
            ext k l
            rw [hAA]
            have e : ∀ i j, cov[fun ξ => augMatrix T h ξ k i, fun ξ => augMatrix T h ξ l j; P] =
                Sbar k l * Cbar i j := by
              intro i j
              have := congrFun (congrFun (hSC k l) i) j
              simpa [rowCov] using this
            simp only [e, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            ring
        obtain ⟨m, g, A, c, q, M, hg, hA, hc, hae, hAA⟩ := hD
        set γ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1 with hγ
        have hα0 : 0 < α := by linarith
        have hmeasS : ∀ (B : Matrix (Fin s) (Fin m) ℝ) (d : Fin s → ℝ),
            MeasurableSet {w : Fin m → ℝ | B *ᵥ w + d ≤ 0} := by
          intro B d
          have hcont : Continuous fun w : Fin m → ℝ => B *ᵥ w :=
            (Matrix.mulVecLin B).continuous_of_finiteDimensional
          exact measurableSet_le (hcont.measurable.add_const d) measurable_const
        have hmeasS' : ∀ (B : Matrix (Fin s) (Fin m) ℝ) (z : Fin s → ℝ),
            MeasurableSet {w : Fin m → ℝ | B *ᵥ w ≤ z} := by
          intro B z
          have hcont : Continuous fun w : Fin m → ℝ => B *ᵥ w :=
            (Matrix.mulVecLin B).continuous_of_finiteDimensional
          exact measurableSet_le hcont.measurable measurable_const
        -- probability in Gaussian space
        have hp : ∀ x, P.real {ξ | KallMayerSLP.ICC.zetaVec T h x ξ ≤ 0}
            = γ.real {w | A x *ᵥ w + c x ≤ 0} := by
          intro x
          have hGm : Measurable (fun ξ (r : Fin m) => g r ξ) := measurable_pi_lambda _ (fun r => hg.1 r)
          rw [measureReal_congr (t := {ξ | A x *ᵥ (fun r => g r ξ) + c x ≤ 0})]
          · rw [hγ, ← hC2 P m g hg, map_measureReal_apply hGm (hmeasS _ _)]
            rfl
          · exact (hae x).mono (fun ξ hξ => by
              change (KallMayerSLP.ICC.zetaVec T h x ξ ≤ 0) = (A x *ᵥ (fun r => g r ξ) + c x ≤ 0)
              rw [hξ])
        -- law equality
        have hlaw : ∀ (B B' : Matrix (Fin s) (Fin m) ℝ) (d : Fin s → ℝ), B * Bᵀ = B' * B'ᵀ →
            γ.real {w | B *ᵥ w + d ≤ 0} = γ.real {w | B' *ᵥ w + d ≤ 0} := by
          intro B B' d hB
          have hE : MeasurableSet {u : Fin s → ℝ | u + d ≤ 0} :=
            measurableSet_le (measurable_id.add_const d) measurable_const
          have h1 := map_measureReal_apply (μ := γ)
            ((Matrix.mulVecLin B).continuous_of_finiteDimensional.measurable) hE
          have h2 := map_measureReal_apply (μ := γ)
            ((Matrix.mulVecLin B').continuous_of_finiteDimensional.measurable) hE
          have h3 := hC1 m s B B' hB
          have h4 : (γ.map ⇑(Matrix.mulVecLin B)) = γ.map ⇑(Matrix.mulVecLin B') := h3
          rw [h4] at h1
          exact h1.symm.trans h2
        -- key lemma in Gaussian space
        have key : ∀ x1 x2 : Fin n → ℝ, ∀ t : ℝ, 0 < t → t < 1 →
            α ≤ γ.real {w | A x1 *ᵥ w + c x1 ≤ 0} → α ≤ γ.real {w | A x2 *ᵥ w + c x2 ≤ 0} →
            α ≤ γ.real {w | A (t • x1 + (1 - t) • x2) *ᵥ w + c (t • x1 + (1 - t) • x2) ≤ 0} := by
          intro x1 x2 t ht0 ht1 h1 h2
          have hAx : A (t • x1 + (1 - t) • x2) = t • A x1 + (1 - t) • A x2 := hA x1 x2 t
          have hcx : c (t • x1 + (1 - t) • x2) = t • c x1 + (1 - t) • c x2 := hc x1 x2 t
          set x := t • x1 + (1 - t) • x2 with hx
          have hle1 : ∀ S : Set (Fin m → ℝ), γ.real S ≤ 1 := fun S => measureReal_le_one
          by_cases hz : ∀ y, A y = 0
          · have hsetp : ∀ y, c y ≤ 0 → {w : Fin m → ℝ | A y *ᵥ w + c y ≤ 0} = Set.univ := by
              intro y hcy; rw [hz y]; ext w; simp [hcy]
            have hsetn : ∀ y, ¬ c y ≤ 0 → {w : Fin m → ℝ | A y *ᵥ w + c y ≤ 0} = ∅ := by
              intro y hcy; rw [hz y]; ext w; simp [hcy]
            have hc1 : c x1 ≤ 0 := by
              by_contra hne; rw [hsetn _ hne] at h1; simp at h1; linarith
            have hc2 : c x2 ≤ 0 := by
              by_contra hne; rw [hsetn _ hne] at h2; simp at h2; linarith
            have hcx0 : c x ≤ 0 := by
              rw [hcx]; intro i
              have e1 := hc1 i; have e2 := hc2 i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 ⊢
              nlinarith
            rw [hsetp _ hcx0]; simp
            have := hle1 {w : Fin m → ℝ | A x1 *ᵥ w + c x1 ≤ 0}
            linarith
          · push_neg at hz
            obtain ⟨y0, hy0⟩ := hz
            obtain ⟨k, r0, hkr⟩ : ∃ k r, A y0 k r ≠ 0 := by
              by_contra hcon; push_neg at hcon; exact hy0 (Matrix.ext fun i j => hcon i j)
            set σ : (Fin n → ℝ) → ℝ := fun y => Real.sqrt (∑ r, A y k r ^ 2) with hσ
            have hdiag : ∀ y, (A y * (A y)ᵀ) k k = ∑ r, A y k r ^ 2 := by
              intro y; simp [Matrix.mul_apply, sq]
            have hσsq : ∀ y, σ y ^ 2 = ∑ r, A y k r ^ 2 := fun y =>
              Real.sq_sqrt (Finset.sum_nonneg fun r _ => sq_nonneg _)
            have hσ0 : ∀ y, 0 ≤ σ y := fun y => Real.sqrt_nonneg _
            have hpos : 0 < ∑ r, A y0 k r ^ 2 :=
              lt_of_lt_of_le (by positivity : 0 < A y0 k r0 ^ 2)
                (Finset.single_le_sum (f := fun r => A y0 k r ^ 2) (fun r _ => sq_nonneg _)
                  (Finset.mem_univ r0))
            have hσy0 : 0 < σ y0 := Real.sqrt_pos.2 hpos
            have hqM : ∀ y, ∑ r, A y k r ^ 2 = q y * M k k := by
              intro y; rw [← hdiag, hAA y]; simp
            have hMkk : M k k ≠ 0 := by
              intro h0; have := hqM y0; rw [h0, mul_zero] at this; linarith
            set A0 : Matrix (Fin s) (Fin m) ℝ := (σ y0)⁻¹ • A y0 with hA0
            have hlawy : ∀ y, γ.real {w | A y *ᵥ w + c y ≤ 0}
                = γ.real {w | σ y • (A0 *ᵥ w) + c y ≤ 0} := by
              intro y
              rw [hlaw (A y) (σ y • A0) (c y)]
              · simp only [Matrix.smul_mulVec]
              · have e0 : (σ y • A0) * (σ y • A0)ᵀ
                    = ((σ y * (σ y0)⁻¹) ^ 2) • (A y0 * (A y0)ᵀ) := by
                  rw [hA0]
                  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
                  congr 1; ring
                rw [e0, hAA y, hAA y0, smul_smul]
                congr 1
                have e1 : q y = σ y ^ 2 / M k k := by rw [hσsq, hqM]; field_simp
                have e2 : q y0 = σ y0 ^ 2 / M k k := by rw [hσsq, hqM]; field_simp
                rw [e1, e2]; field_simp
            have hrow : ∀ r, A x k r = t * A x1 k r + (1 - t) * A x2 k r := by
              intro r; rw [hAx]; simp
            have hσconv : σ x ≤ t * σ x1 + (1 - t) * σ x2 := by
              rw [Real.sqrt_le_iff]
              refine ⟨by have := hσ0 x1; have := hσ0 x2; nlinarith, ?_⟩
              have hexp : ∑ r, A x k r ^ 2 = t ^ 2 * ∑ r, A x1 k r ^ 2
                  + 2 * t * (1 - t) * ∑ r, A x1 k r * A x2 k r + (1 - t) ^ 2 * ∑ r, A x2 k r ^ 2 := by
                simp only [hrow, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r _ => by ring
              have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun r => A x1 k r)
                (fun r => A x2 k r)
              have hcs' : ∑ r, A x1 k r * A x2 k r ≤ σ x1 * σ x2 := hcs
              rw [hexp, ← hσsq x1, ← hσsq x2]
              have : 0 ≤ t * (1 - t) := by nlinarith
              nlinarith [mul_le_mul_of_nonneg_left hcs' this]
            have hinfo : ∀ y, α ≤ γ.real {w | σ y • (A0 *ᵥ w) + c y ≤ 0} →
                (σ y = 0 ∧ c y ≤ 0) ∨ (0 < σ y ∧ ∃ z : Fin s → ℝ, 0 ≤ z ∧
                  α ≤ γ.real {w | A0 *ᵥ w ≤ z} ∧ c y = -(σ y • z)) := by
              intro y hy
              rcases (hσ0 y).eq_or_lt with h0 | h0
              · left
                refine ⟨h0.symm, ?_⟩
                by_contra hne
                have : {w : Fin m → ℝ | σ y • (A0 *ᵥ w) + c y ≤ 0} = ∅ := by
                  ext w; simp [← h0, hne]
                rw [this] at hy; simp at hy; linarith
              · right
                refine ⟨h0, fun i => -(c y i) / σ y, ?_⟩
                have hset : {w : Fin m → ℝ | σ y • (A0 *ᵥ w) + c y ≤ 0}
                    = {w | A0 *ᵥ w ≤ fun i => -(c y i) / σ y} := by
                  ext w
                  simp only [Set.mem_setOf_eq]
                  constructor
                  · intro hw i
                    have e := hw i
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
                    show (A0 *ᵥ w) i ≤ -(c y i) / σ y
                    rw [le_div_iff₀ h0]; linarith
                  · intro hw i
                    have e : (A0 *ᵥ w) i ≤ -(c y i) / σ y := hw i
                    rw [le_div_iff₀ h0] at e
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
                    linarith
                rw [hset] at hy
                refine ⟨?_, hy, ?_⟩
                · intro i
                  by_contra hneg
                  push_neg at hneg
                  have hsub : {w : Fin m → ℝ | A0 *ᵥ w ≤ fun i => -(c y i) / σ y}
                      ⊆ {w | A0 i ⬝ᵥ w ≤ -(c y i) / σ y} := fun w hw => hw i
                  have := measureReal_mono (μ := γ) hsub
                  have := hC3 m (A0 i) _ hneg
                  linarith
                · ext i
                  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
                  field_simp
            have hmono : ∀ (σ' τ : ℝ) (z d : Fin s → ℝ), 0 ≤ σ' → σ' ≤ τ → 0 ≤ z → τ • z ≤ -d →
                γ.real {w | A0 *ᵥ w ≤ z} ≤ γ.real {w | σ' • (A0 *ᵥ w) + d ≤ 0} := by
              intro σ' τ z d h0 h1 hz hd
              refine measureReal_mono ?_ (measure_ne_top _ _)
              intro w hw i
              have e1 : (A0 *ᵥ w) i ≤ z i := hw i
              have e2 : 0 ≤ z i := hz i
              have e3 : τ * z i ≤ -d i := by simpa using hd i
              show σ' * (A0 *ᵥ w) i + d i ≤ 0
              nlinarith [mul_le_mul_of_nonneg_left e1 h0, mul_le_mul_of_nonneg_right h1 e2]
            rw [hlawy] at h1 h2 ⊢
            rcases hinfo x1 h1 with ⟨hs1, hc1⟩ | ⟨hs1, z1, hz1, hF1, hc1⟩ <;>
              rcases hinfo x2 h2 with ⟨hs2, hc2⟩ | ⟨hs2, z2, hz2, hF2, hc2⟩
            · have hσx : σ x = 0 := le_antisymm (by rw [hs1, hs2] at hσconv; linarith) (hσ0 x)
              have hcx0 : c x ≤ 0 := by
                rw [hcx]; intro i
                have e1 := hc1 i; have e2 := hc2 i
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 ⊢
                nlinarith
              have : {w : Fin m → ℝ | σ x • (A0 *ᵥ w) + c x ≤ 0} = Set.univ := by
                ext w; simp [hσx, hcx0]
              rw [this]; simp
              have := hle1 {w : Fin m → ℝ | σ x1 • (A0 *ᵥ w) + c x1 ≤ 0}
              linarith
            · refine le_trans hF2 (hmono (σ x) ((1 - t) * σ x2) z2 (c x) (hσ0 x)
                (by rw [hs1] at hσconv; linarith) hz2 ?_)
              intro i
              have e1 := hc1 i; have e2 := congrFun hc2 i; have e3 := congrFun hcx i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.neg_apply]
                at e1 e2 e3 ⊢
              rw [e3, e2]; nlinarith
            · refine le_trans hF1 (hmono (σ x) (t * σ x1) z1 (c x) (hσ0 x)
                (by rw [hs2] at hσconv; linarith) hz1 ?_)
              intro i
              have e1 := hc2 i; have e2 := congrFun hc1 i; have e3 := congrFun hcx i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.neg_apply]
                at e1 e2 e3 ⊢
              rw [e3, e2]; nlinarith
            · set τ := t * σ x1 + (1 - t) * σ x2 with hτ
              have hτpos : 0 < τ := by have := mul_pos ht0 hs1; have : 0 < 1 - t := by linarith
                                       nlinarith
              set θ := t * σ x1 / τ with hθ
              have hθτ : θ * τ = t * σ x1 := by rw [hθ]; field_simp
              have hθτ' : (1 - θ) * τ = (1 - t) * σ x2 := by rw [sub_mul, hθτ, hτ]; ring
              have hθ0 : 0 < θ := div_pos (mul_pos ht0 hs1) hτpos
              have hθ1 : θ < 1 := by
                rw [hθ, div_lt_one hτpos, hτ]
                have : 0 < (1 - t) * σ x2 := mul_pos (by linarith) hs2
                linarith
              have hFz : α ≤ γ.real {w | A0 *ᵥ w ≤ θ • z1 + (1 - θ) • z2} := by
                have hpl := hPLm m θ hθ0.le hθ1.le
                  (Set.indicator {w | A0 *ᵥ w ≤ z1} 1) (Set.indicator {w | A0 *ᵥ w ≤ z2} 1)
                  (Set.indicator {w | A0 *ᵥ w ≤ θ • z1 + (1 - θ) • z2} 1)
                  (measurable_one.indicator (hmeasS' _ _)) (measurable_one.indicator (hmeasS' _ _))
                  (measurable_one.indicator (hmeasS' _ _))
                  (fun x => by unfold Set.indicator; split_ifs <;> simp)
                  (fun x => by unfold Set.indicator; split_ifs <;> simp)
                  (fun x => by unfold Set.indicator; split_ifs <;> simp)
                  (fun x => by unfold Set.indicator; split_ifs <;> simp)
                  (fun x => by unfold Set.indicator; split_ifs <;> simp)
                  (fun x => by unfold Set.indicator; split_ifs <;> simp)
                  (by
                    intro w1 w2
                    by_cases hw1 : A0 *ᵥ w1 ≤ z1
                    · by_cases hw2 : A0 *ᵥ w2 ≤ z2
                      · have h3 : A0 *ᵥ (θ • w1 + (1 - θ) • w2) ≤ θ • z1 + (1 - θ) • z2 := by
                          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
                          exact add_le_add (smul_le_smul_of_nonneg_left hw1 hθ0.le)
                            (smul_le_smul_of_nonneg_left hw2 (by linarith))
                        simp [Set.indicator, hw1, hw2, h3]
                      · have : (1 - θ) ≠ 0 := by linarith
                        simp only [Set.indicator, Set.mem_setOf_eq, hw2, if_false, Pi.one_apply,
                          Real.zero_rpow this, mul_zero]
                        split_ifs <;> simp
                    · simp only [Set.indicator, Set.mem_setOf_eq, hw1, if_false, Pi.one_apply,
                        Real.zero_rpow hθ0.ne', zero_mul]
                      split_ifs <;> simp)
                rw [integral_indicator_one (hmeasS' _ _), integral_indicator_one (hmeasS' _ _),
                  integral_indicator_one (hmeasS' _ _)] at hpl
                calc α = α ^ θ * α ^ (1 - θ) := by rw [← Real.rpow_add hα0]; simp
                  _ ≤ (γ.real {w | A0 *ᵥ w ≤ z1}) ^ θ * (γ.real {w | A0 *ᵥ w ≤ z2}) ^ (1 - θ) :=
                      mul_le_mul (Real.rpow_le_rpow hα0.le hF1 hθ0.le)
                        (Real.rpow_le_rpow hα0.le hF2 (by linarith)) (by positivity) (by positivity)
                  _ ≤ _ := hpl
              refine le_trans hFz (hmono (σ x) τ _ (c x) (hσ0 x) hσconv
                (add_nonneg (smul_nonneg hθ0.le hz1) (smul_nonneg (by linarith) hz2)) ?_)
              intro i
              have e1 := congrFun hc1 i; have e2 := congrFun hc2 i; have e3 := congrFun hcx i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.neg_apply]
                at e1 e2 e3 ⊢
              rw [e3, e1, e2]
              have : τ * (θ * z1 i + (1 - θ) * z2 i) = (θ * τ) * z1 i + ((1 - θ) * τ) * z2 i := by ring
              rw [this, hθτ, hθτ']
              linarith
        intro x1 hx1 x2 hx2 a b ha hb hab
        simp only [setA, Set.mem_setOf_eq] at hx1 hx2 ⊢
        rw [hp] at hx1 hx2 ⊢
        obtain rfl : b = 1 - a := by linarith
        rcases ha.lt_or_eq with ha' | ha'
        · rcases (show a ≤ 1 by linarith).lt_or_eq with ha'' | ha''
          · exact key x1 x2 a ha' ha'' hx1 hx2
          · subst ha''; simpa using hx1
        · subst ha'; simpa using hx2

      )
