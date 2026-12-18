-- Prove2me | solution 1 for QLSSimOpt.theorem_7_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:37:17.502827+00:00
-- url     : https://prove2.me/submissions/2dcc0ed4-3845-4d2b-81aa-5090b5fc5c9a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_12.hex_f4.Def_QLSSimOpt_Problem
import Theorems.hex_ab.hex_80.Thm_QLSSimOpt_theorem_5_7
import Theorems.hex_43.hex_40.Thm_QLSSimOpt_lemma_7_1

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

open QLSSimOpt

namespace T72

lemma embedVec_sub {κ ι : Type*} (emb : κ ↪ ι) (u v : EuclideanSpace ℂ κ) :
    embedVec emb (u - v) = embedVec emb u - embedVec emb v := by
  ext i
  simp only [embedVec, WithLp.ofLp_sub, PiLp.sub_apply]
  by_cases hi : ∃ k, emb k = i
  · obtain ⟨k, rfl⟩ := hi
    simp [emb.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi,
      Function.extend_apply' _ _ _ hi]
    simp

lemma norm_embedVec {κ ι : Type*} [Fintype κ] [Fintype ι] (emb : κ ↪ ι)
    (v : EuclideanSpace ℂ κ) : ‖embedVec emb v‖ = ‖v‖ := by
  have h2 : ‖embedVec emb v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    classical
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [embedVec, emb.injective.extend_apply]
    · intro i _ hi
      have : ¬ ∃ k, emb k = i := by
        rintro ⟨k, rfl⟩; exact hi (Finset.mem_map_of_mem _ (Finset.mem_univ k))
      simp [embedVec, Function.extend_apply' _ _ _ this]
  have h0 : 0 ≤ ‖embedVec emb v‖ := norm_nonneg _
  have h1 : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖embedVec emb v‖ - ‖v‖), sq_nonneg (‖embedVec emb v‖ + ‖v‖)]

lemma specNorm_sub_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    specNorm (B - A) = specNorm (A - B) := by
  unfold specNorm
  let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [← norm_neg, neg_sub]

lemma specNorm_nonneg' {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ specNorm A := by
  unfold specNorm
  let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℂ) := Matrix.instL2OpNormedAddCommGroup
  exact norm_nonneg _

end T72

open T72

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d a : ℕ) (α κ ŝ ε : ℝ), 1 ≤ d → 0 < α → 2 ≤ κ → 0 < ŝ → 0 < ε → ε < 1 / 2 →
        ∃ 𝒜 : QLSAlg a (Nat.clog 2 d),
          ∀ (δA : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) (b : EuclideanSpace ℂ (Fin d))
            (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
            (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
            κ * δA / α ≤ 1 / 4 →
            IsUnit A → specNorm A ≤ α → ‖b‖ = 1 → IsBlockEncOn (dataEmb d) α δA UA A →
            IsStatePrepOn (dataEmb d) Ub b → α * specNorm A⁻¹ ≤ κ →
            α * ‖act A⁻¹ b‖ / 2 ≤ ŝ → ŝ ≤ 2 * (α * ‖act A⁻¹ b‖) →
            2 / 3 ≤ 𝒜.successProb (qlsOrc UA Ub) ∧
            (∃ xt : EuclideanSpace ℂ (Qubits (Nat.clog 2 d)),
              𝒜.condOutput (qlsOrc UA Ub) = pureDensity xt ∧
                ‖xt - solutionState A b‖ ≤ ε + 2 * κ * δA / α) ∧
            (𝒜.queries (qlsOrc UA Ub) .mat : ℝ) ≤ C * κ * Real.log (1 / ε) ∧
            (𝒜.queries (qlsOrc UA Ub) .vec : ℝ) ≤ C * κ / (α * ‖act A⁻¹ b‖) ∧
            (𝒜.maxGates : ℝ) ≤ C * (κ * (a + 1) * Real.log (1 / ε) +
              κ * (1 + Real.log d) / (α * ‖act A⁻¹ b‖)) := by
  obtain ⟨C₅, hC₅, h57⟩ := QLSSimOpt.theorem_5_7
  refine ⟨2 * C₅, by positivity, fun d a α κ ŝ ε hd hα hκ hŝ hε hε2 => ?_⟩
  obtain ⟨𝒜, h𝒜⟩ := h57 d a α (4 * κ / 3) ŝ ε hd hα (by linarith) hŝ hε hε2
  refine ⟨𝒜, fun δA A b UA Ub hρ hAu _hAn hb hBE hSP hκA hŝ1 hŝ2 => ?_⟩
  -- the matrix exactly block-encoded by `U_A`
  obtain ⟨B, hBdef⟩ : ∃ B : Matrix (Fin d) (Fin d) ℂ, B = (α : ℂ) • Matrix.of fun i j =>
      UA (zeroBits a, dataEmb d i) (zeroBits a, dataEmb d j) := ⟨_, rfl⟩
  have hBE0 : IsBlockEncOn (dataEmb d) α 0 UA B := by
    refine ⟨hα, le_rfl, hBE.2.2.1, hBE.2.2.2.1, ?_⟩
    rw [hBdef, sub_self]
    unfold specNorm
    let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℂ) := Matrix.instL2OpNormedAddCommGroup
    rw [norm_zero]
  have hδ0 : 0 ≤ δA := hBE.2.1
  have hBA : specNorm (B - A) ≤ δA := by
    rw [specNorm_sub_comm, hBdef]; exact hBE.2.2.2.2
  set ρ : ℝ := κ * δA / α with hρdef
  have hκ0 : 0 < κ := by linarith
  have hρ0 : 0 ≤ ρ := by positivity
  have hAinv : specNorm A⁻¹ ≤ κ / α := by rw [le_div_iff₀ hα]; linarith
  have hprod : specNorm A⁻¹ * specNorm (B - A) ≤ ρ := by
    calc specNorm A⁻¹ * specNorm (B - A) ≤ (κ / α) * δA :=
          mul_le_mul hAinv hBA (specNorm_nonneg' _) (by positivity)
      _ = ρ := by rw [hρdef]; ring
  have hb0 : b ≠ 0 := by intro h; rw [h, norm_zero] at hb; exact zero_ne_one hb
  obtain ⟨hBu, hBinv, hlow, hup, hdiff⟩ :=
    QLSSimOpt.lemma_7_1 d A B b ρ hAu hb0 hρ0 (by linarith) hprod
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ‖act A⁻¹ b‖ := ⟨_, rfl⟩
  obtain ⟨sB, hsB⟩ : ∃ s : ℝ, s = ‖act B⁻¹ b‖ := ⟨_, rfl⟩
  rw [← hs] at hŝ1 hŝ2 hlow hup ⊢
  rw [← hsB] at hlow hup
  have hs0 : 0 < s := by nlinarith
  have hsB_up : sB ≤ 4 * s / 3 := by
    calc sB ≤ s / (1 - ρ) := hup
      _ ≤ 4 * s / 3 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsB_low : 4 * s / 5 ≤ sB := by
    calc 4 * s / 5 ≤ s / (1 + ρ) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith
      _ ≤ sB := hlow
  have hsB0 : 0 < sB := by linarith
  have hκB : α * specNorm B⁻¹ ≤ 4 * κ / 3 := by
    have h1 : specNorm B⁻¹ ≤ specNorm A⁻¹ / (1 - ρ) := hBinv
    have h2 : specNorm A⁻¹ / (1 - ρ) ≤ (κ / α) / (3 / 4) := by
      apply div_le_div₀ (by positivity) hAinv (by norm_num) (by linarith)
    have h3 : α * ((κ / α) / (3 / 4)) = 4 * κ / 3 := by field_simp
    calc α * specNorm B⁻¹ ≤ α * ((κ / α) / (3 / 4)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hα.le
      _ = 4 * κ / 3 := h3
  have hw1 : 3 * (α * sB) / 8 ≤ ŝ := by nlinarith
  have hw2 : ŝ ≤ 5 * (α * sB) / 2 := by nlinarith
  obtain ⟨hsucc, ⟨xt, hxt, hxtB⟩, hq1, hq2, hg, -⟩ :=
    h𝒜 B b UA Ub hBu hb hBE0 hSP hκB (by rw [← hsB]; exact hw1) (by rw [← hsB]; exact hw2)
  rw [← hsB] at hq2 hg
  have hlog : 0 < Real.log (1 / ε) := by
    apply Real.log_pos; rw [lt_div_iff₀ hε]; linarith
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  refine ⟨hsucc, ⟨xt, hxt, ?_⟩, ?_, ?_, ?_⟩
  · -- output error: Theorem 5.7's error plus the perturbation bound of Lemma 7.1
    have hsol : ‖solutionState B b - solutionState A b‖ ≤ 2 * ρ := by
      unfold solutionState
      rw [← embedVec_sub, norm_embedVec]; exact hdiff
    calc ‖xt - solutionState A b‖
        = ‖(xt - solutionState B b) + (solutionState B b - solutionState A b)‖ := by
          congr 1; abel
      _ ≤ ‖xt - solutionState B b‖ + ‖solutionState B b - solutionState A b‖ := norm_add_le _ _
      _ ≤ ε + 2 * ρ := add_le_add hxtB hsol
      _ = ε + 2 * κ * δA / α := by rw [hρdef]; ring
  · calc (𝒜.queries (qlsOrc UA Ub) .mat : ℝ) ≤ C₅ * (4 * κ / 3) * Real.log (1 / ε) := hq1
      _ ≤ 2 * C₅ * κ * Real.log (1 / ε) := by
        have : C₅ * (4 * κ / 3) ≤ 2 * C₅ * κ := by nlinarith
        exact mul_le_mul_of_nonneg_right this hlog.le
  · calc (𝒜.queries (qlsOrc UA Ub) .vec : ℝ) ≤ C₅ * (4 * κ / 3) / (α * sB) := hq2
      _ ≤ 2 * C₅ * κ / (α * s) := by
        rw [div_le_div_iff₀ (mul_pos hα hsB0) (mul_pos hα hs0)]
        have h1 : α * s ≤ (5 / 4) * (α * sB) := by
          have := mul_le_mul_of_nonneg_left hsB_low hα.le; linarith
        have h3 : C₅ * (4 * κ / 3) * (α * s) ≤ C₅ * (4 * κ / 3) * ((5 / 4) * (α * sB)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h4 : 0 ≤ C₅ * κ * (α * sB) :=
          mul_nonneg (mul_nonneg hC₅.le hκ0.le) (mul_pos hα hsB0).le
        linarith
  · calc (𝒜.maxGates : ℝ) ≤ C₅ * (4 * κ / 3 * (a + 1) * Real.log (1 / ε) +
          4 * κ / 3 * (1 + Real.log d) / (α * sB)) := hg
      _ ≤ 2 * C₅ * (κ * (a + 1) * Real.log (1 / ε) + κ * (1 + Real.log d) / (α * s)) := by
        have ha1 : (0 : ℝ) ≤ a + 1 := by positivity
        have e1 : 4 * κ / 3 * (a + 1) * Real.log (1 / ε) ≤ 2 * (κ * (a + 1) * Real.log (1 / ε)) := by
          have : 0 ≤ κ * (a + 1) * Real.log (1 / ε) :=
            mul_nonneg (mul_nonneg hκ0.le ha1) hlog.le
          linarith
        have e2 : 4 * κ / 3 * (1 + Real.log d) / (α * sB) ≤
            2 * (κ * (1 + Real.log d) / (α * s)) := by
          rw [div_le_iff₀ (mul_pos hα hsB0)]
          have h1 : α * s ≤ (5 / 4) * (α * sB) := by
            have := mul_le_mul_of_nonneg_left hsB_low hα.le; linarith
          have h3 : 0 ≤ κ * (1 + Real.log d) / (α * s) :=
            div_nonneg (by positivity) (mul_pos hα hs0).le
          have h4 : κ * (1 + Real.log d) / (α * s) * (α * s) = κ * (1 + Real.log d) :=
            div_mul_cancel₀ _ (mul_pos hα hs0).ne'
          have h5 : κ * (1 + Real.log d) / (α * s) * (α * s) ≤
              κ * (1 + Real.log d) / (α * s) * ((5 / 4) * (α * sB)) :=
            mul_le_mul_of_nonneg_left h1 h3
          have h6 : 0 ≤ κ * (1 + Real.log d) / (α * s) * (α * sB) :=
            mul_nonneg h3 (mul_pos hα hsB0).le
          linarith
        have h7 : 0 ≤ C₅ := hC₅.le
        calc C₅ * (4 * κ / 3 * (a + 1) * Real.log (1 / ε) +
              4 * κ / 3 * (1 + Real.log d) / (α * sB))
            ≤ C₅ * (2 * (κ * (a + 1) * Real.log (1 / ε)) +
              2 * (κ * (1 + Real.log d) / (α * s))) :=
              mul_le_mul_of_nonneg_left (add_le_add e1 e2) h7
          _ = 2 * C₅ * (κ * (a + 1) * Real.log (1 / ε) + κ * (1 + Real.log d) / (α * s)) := by
              ring
