-- Prove2me | solution 1 for NaiveFS.Multinomial.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:28:48.801696+00:00
-- url     : https://prove2.me/submissions/6f0fc82c-68da-49be-afc9-bfbaa63a7c0d

import Mathlib
import Definitions.hex_7a.hex_d4.Def_NaiveFS_Multinomial_Model

open NaiveFS.Multinomial

namespace NaiveFSSol29

/-- The elementary inequality `a (log x - log a) ≤ x - a` for positive `a`, `x`;
it is `log t ≤ t - 1` at `t = x / a`, multiplied by `a`. -/
private lemma mul_log_sub_le (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    a * (Real.log x - Real.log a) ≤ x - a := by
  have h1 : Real.log x - Real.log a = Real.log (x / a) :=
    (Real.log_div hx.ne' ha.ne').symm
  have h2 : Real.log (x / a) ≤ x / a - 1 := Real.log_le_sub_one_of_pos (div_pos hx ha)
  have h3 : a * (x / a - 1) = x - a := by
    field_simp
  calc a * (Real.log x - Real.log a) = a * Real.log (x / a) := by rw [h1]
    _ ≤ a * (x / a - 1) := mul_le_mul_of_nonneg_left h2 ha.le
    _ = x - a := h3

/-- Three-factor version: `a (log x + log y + log z - log a) ≤ x y z - a`. -/
private lemma mul_log3_sub_le (a x y z : ℝ) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) :
    a * (Real.log x + Real.log y + Real.log z - Real.log a) ≤ x * y * z - a := by
  have h1 : Real.log (x * y * z) = Real.log x + Real.log y + Real.log z := by
    rw [Real.log_mul (mul_pos hx hy).ne' hz.ne', Real.log_mul hx.ne' hy.ne']
  have h2 := mul_log_sub_le a (x * y * z) ha (mul_pos (mul_pos hx hy) hz)
  rw [h1] at h2
  exact h2

/-- Weak duality at one point: for positive probability vectors `θ⁺`, `θ⁻`, a multiplier
`α ∈ (0,1)` and an index set `T` outside of which `θ⁺` and `θ⁻` agree,
`f⁺ᵀ log θ⁺ + f⁻ᵀ log θ⁻ ≤ C + ∑_{i ∈ T} h(α)ᵢ`. -/
private lemma objective_le {m : ℕ} (fp fm : Fin m → ℝ) (hfp : ∀ i, 0 < fp i)
    (hfm : ∀ i, 0 < fm i) (hm : 0 < m) (θp θm : Fin m → ℝ)
    (hθp : ∀ i, 0 < θp i) (hθm : ∀ i, 0 < θm i)
    (hsp : ∑ i, θp i = 1) (hsm : ∑ i, θm i = 1)
    (T : Finset (Fin m)) (hT : ∀ i, i ∉ T → θp i = θm i)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    objective fp fm θp θm ≤ C fp fm + ∑ i ∈ T, NaiveFS.Multinomial.h fp fm α i := by
  classical
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hSpos : 0 < S fp fm := by
    unfold S
    exact Finset.sum_pos (fun i _ => add_pos (hfp i) (hfm i)) Finset.univ_nonempty
  have hα1' : 0 < 1 - α := sub_pos.mpr hα1
  -- termwise bound
  have hterm : ∀ i : Fin m,
      fp i * Real.log (θp i) + fm i * Real.log (θm i)
        - ((fp i + fm i) * Real.log (fp i + fm i) - (fp i + fm i) * Real.log (S fp fm))
        - (if i ∈ T then NaiveFS.Multinomial.h fp fm α i else 0)
      ≤ S fp fm * (α * θp i + (1 - α) * θm i) - (fp i + fm i) := by
    intro i
    by_cases hi : i ∈ T
    · rw [if_pos hi]
      have e1 := mul_log3_sub_le (fp i) (θp i) α (S fp fm) (hfp i) (hθp i) hα0 hSpos
      have e2 := mul_log3_sub_le (fm i) (θm i) (1 - α) (S fp fm) (hfm i) (hθm i) hα1' hSpos
      unfold NaiveFS.Multinomial.h Ctil
      linarith [e1, e2]
    · rw [if_neg hi]
      have heq : θm i = θp i := (hT i hi).symm
      rw [heq]
      have e1 := mul_log_sub_le (fp i + fm i) (θp i * S fp fm) (add_pos (hfp i) (hfm i))
        (mul_pos (hθp i) hSpos)
      rw [Real.log_mul (hθp i).ne' hSpos.ne'] at e1
      linarith [e1]
  -- the left-hand sides add up to `objective - C - ∑_{i ∈ T} h(α)ᵢ`
  have hL : ∑ i : Fin m,
      (fp i * Real.log (θp i) + fm i * Real.log (θm i)
        - ((fp i + fm i) * Real.log (fp i + fm i) - (fp i + fm i) * Real.log (S fp fm))
        - (if i ∈ T then NaiveFS.Multinomial.h fp fm α i else 0))
      = objective fp fm θp θm - C fp fm - ∑ i ∈ T, NaiveFS.Multinomial.h fp fm α i := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_mem_eq, ← Finset.sum_mul]
    rfl
  -- the right-hand sides add up to `S (α + (1 - α)) - S = 0`
  have hR : ∑ i : Fin m, (S fp fm * (α * θp i + (1 - α) * θm i) - (fp i + fm i)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsp, hsm]
    unfold S
    ring
  have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [hL, hR] at hle
  linarith

/-- The set of sums whose supremum defines `topSum` is finite, hence bounded above. -/
private lemma topSum_bddAbove {n : ℕ} (k : ℕ) (c : Fin n → ℝ) :
    BddAbove {v : ℝ | ∃ T : Finset (Fin n), T.card = min k n ∧ v = ∑ i ∈ T, c i} := by
  have hfin : (Set.range (fun T : Finset (Fin n) => ∑ i ∈ T, c i)).Finite := Set.finite_range _
  refine (hfin.subset ?_).bddAbove
  rintro v ⟨T, _, rfl⟩
  exact ⟨T, rfl⟩

end NaiveFSSol29

theorem solution {m : ℕ} (fp fm : Fin m → ℝ) (hfp : ∀ i, 0 < fp i) (hfm : ∀ i, 0 < fm i)
    (k : ℕ) (hkm : k < m) :
    phi fp fm k ≤ psi fp fm k := by
  classical
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le k) hkm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  unfold phi psi
  apply csSup_le
  · -- the feasible set is nonempty: take both vectors uniform
    refine ⟨_, fun _ => (m : ℝ)⁻¹, fun _ => (m : ℝ)⁻¹, ?_, rfl⟩
    have hinv : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr hmR
    have hinv1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
    have hsum : ∑ _i : Fin m, (m : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hmR.ne'
    refine ⟨fun _ => ⟨hinv, hinv1⟩, fun _ => ⟨hinv, hinv1⟩, hsum, hsum, ?_⟩
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, zero_le]
  · -- every feasible value is at most `C + inf_α s_k(h(α))`
    rintro v ⟨θp, θm, ⟨hp, hmm, hsp, hsm, hcard⟩, rfl⟩
    have hmain : objective fp fm θp θm - C fp fm
        ≤ sInf ((fun α => topSum k (NaiveFS.Multinomial.h fp fm α)) '' Set.Ioo (0 : ℝ) 1) := by
      apply le_csInf
      · exact (Set.nonempty_Ioo.mpr one_pos).image _
      · rintro _ ⟨α, ⟨hα0, hα1⟩, rfl⟩
        -- enlarge the set of differing coordinates to a set `T` of exactly `k` indices
        obtain ⟨T, hDT, hTcard⟩ := Finset.exists_superset_card_eq hcard
          (by rw [Fintype.card_fin]; exact hkm.le)
        have hT : ∀ i, i ∉ T → θp i = θm i := by
          intro i hi
          by_contra hne
          exact hi (hDT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
        have h1 := NaiveFSSol29.objective_le fp fm hfp hfm hm θp θm (fun i => (hp i).1)
          (fun i => (hmm i).1) hsp hsm T hT α hα0 hα1
        have h2 : ∑ i ∈ T, NaiveFS.Multinomial.h fp fm α i
            ≤ topSum k (NaiveFS.Multinomial.h fp fm α) := by
          unfold topSum
          apply le_csSup (NaiveFSSol29.topSum_bddAbove k _)
          exact ⟨T, by rw [hTcard, min_eq_left hkm.le], rfl⟩
        show objective fp fm θp θm - C fp fm ≤ topSum k (NaiveFS.Multinomial.h fp fm α)
        linarith
    linarith
