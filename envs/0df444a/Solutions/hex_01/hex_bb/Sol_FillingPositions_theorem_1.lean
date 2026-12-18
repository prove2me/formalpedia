-- Prove2me | solution 1 for FillingPositions.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:34:34.951821+00:00
-- url     : https://prove2.me/submissions/2db707a6-c122-43b3-aab5-666877cb23f1

import Theorems.hex_41.hex_b2.Thm_FillingPositions_decomposition_identity
import Theorems.hex_5c.hex_b9.Thm_FillingPositions_multiplier_nonneg
open FillingPositions Finset
private theorem compact_feasible {N : ℕ} (f g : Fin N → ℝ) (D : ℝ) :
    IsCompact {a : Mechanism N | IsFeasible f g D a} := by
  have hc : IsClosed {a : Mechanism N | IsFeasible f g D a} := by
    unfold IsFeasible IsFeasibleUncapped IsExPostIR IsIC
    simp only [Set.setOf_and, Set.setOf_forall]
    repeat' first | apply IsClosed.inter | (apply isClosed_iInter; intro idx) | apply isClosed_le | apply isClosed_eq
    all_goals fun_prop
  apply (isCompact_Icc (a := (0 : Mechanism N)) (b := 1)).of_isClosed_subset hc
  intro a ha
  refine ⟨ha.1.1, fun i k => ?_⟩
  exact (single_le_sum (fun t _ => ha.1.1 i t) (mem_univ k)).trans (ha.1.2.2.1 i)

private theorem pool {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f)
    (hc : ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i)) (D : ℝ) (hD : 0 < D)
    (a : Mechanism N) (ha : IsFeasible f g D a) :
    ∃ b, IsFeasible f g D b ∧ IsCommonLottery b ∧ acceptedMass f D b = acceptedMass f D a := by
  classical
  let c := fun k : Fin N => ∑ j ∈ Iic k, a j k * f j / cdf f k
  have hF (k : Fin N) : 0 < cdf f k :=
    sum_pos' (fun i _ => (hf.1 i).le) ⟨k, by simp, hf.1 k⟩
  have cn (k) : 0 ≤ c k := sum_nonneg fun j _ => div_nonneg (mul_nonneg (ha.1.1 j k) (hf.1 j).le) (hF k).le
  have denom : 0 < (N : ℝ) - 1 := by apply sub_pos.mpr; exact_mod_cast (show 1 < N by omega)
  have ss (i j) : 0 ≤ scaledIC a i j := by
    have hij := ha.1.2.1 i j
    unfold IsIC gridPt at hij
    simp only [← sub_div, div_mul_eq_mul_div, ← Finset.sum_div] at hij
    have hh := (div_le_div_iff_of_pos_right denom).mp hij
    simpa [scaledIC, mul_sub, sum_sub_distrib] using sub_nonneg.mpr hh
  have cs : ∑ k, c k ≤ 1 := by
    have h := decomposition_identity hN f hf a
    have hh : 0 ≤ ∑ i, ∑ j, icMultiplier f i j * scaledIC a i j :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (multiplier_nonneg hN f hf hc i j) (ss i j)
    rw [← h] at hh
    exact (sub_nonneg.mp hh).trans (ha.1.2.2.1 _)
  let b := commonLotteryOf c
  have bn (i k) : 0 ≤ b i k := by simp only [b, commonLotteryOf]; split <;> simp [cn]
  have cols (k) : ∑ i ∈ Iic k, b i k * f i = ∑ i ∈ Iic k, a i k * f i := by
    calc
      _ = ∑ i ∈ Iic k, c k * f i := sum_congr rfl fun i hi => by simp [b, commonLotteryOf, mem_Iic.mp hi]
      _ = c k * cdf f k := by
        have e : Iic k = univ.filter (fun i : Fin N => i.val ≤ k.val) := by
          apply Finset.ext
          intro i
          simp only [mem_Iic, mem_filter, mem_univ, true_and]
          rfl
        rw [← mul_sum, e, cdf]
      _ = _ := by simp [c, ← sum_div, (hF k).ne']
  refine ⟨b, ⟨⟨bn, ?_, ?_, ?_⟩, ?_⟩, ⟨c, ⟨cn,cs⟩,rfl⟩, funext fun k => congrArg (D * ·) (cols k)⟩
  · intro i j
    apply sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_left
    · simp only [b, commonLotteryOf, if_pos (mem_Ici.mp hk)]
      split <;> simp [cn]
    · exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast mem_Ici.mp hk) denom.le)
  · intro i
    apply le_trans _ cs
    exact sum_le_sum fun k _ => by simp only [b, commonLotteryOf]; split <;> simp [cn]
  · intro i k hk
    simp [b, commonLotteryOf, not_le.mpr hk]
  · intro k
    have extcol (v : Mechanism N) (ir : IsExPostIR v) : ∑ i ∈ Iic k, v i k * f i = ∑ i, v i k * f i :=
      sum_subset (subset_univ _) fun i _ hi => by simp [ir i k (lt_of_not_ge (fun h => hi (mem_Iic.mpr h)))]
    rw [← extcol b (by intro i t ht; simp [b, commonLotteryOf, not_le.mpr ht]), cols, extcol a ha.1.2.2.2]
    exact ha.2 k
theorem solution {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (hconv : ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i)) :
    (∀ D : ℝ, 0 < D → ∀ a : Mechanism N, IsFeasible f g D a →
      ∃ a' : Mechanism N, IsFeasible f g D a' ∧ IsCommonLottery a' ∧
        acceptedMass f D a' = acceptedMass f D a) ∧
    (∀ V : (Fin N → ℝ) → ℝ, UpperSemicontinuousOn V (nonnegOrthant N) → ∀ D : ℝ, 0 < D →
      ∃ a : Mechanism N, IsOptimal V f g D a ∧ IsCommonLottery a) := by
  refine ⟨pool hN f g hf hconv, ?_⟩
  intro V husc D hD
  let S := {a : Mechanism N | IsFeasible f g D a}
  have hz : (0 : Mechanism N) ∈ S := by
    simp [S, IsFeasible, IsFeasibleUncapped, IsExPostIR, IsIC, hg.1]
  have cm : Continuous (acceptedMass f D) := by unfold acceptedMass; fun_prop
  have hs := (compact_feasible f g D).image cm
  have sub : acceptedMass f D '' S ⊆ nonnegOrthant N := by
    rintro _ ⟨a,ha,rfl⟩ k
    exact mul_nonneg hD.le (sum_nonneg fun j _ => mul_nonneg (ha.1.1 j k) (hf.1 j).le)
  obtain ⟨_,⟨a,ha,rfl⟩,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (Set.Nonempty.image (acceptedMass f D) ⟨_,hz⟩) hs (husc.mono sub)
  obtain ⟨b,hb,cb,eb⟩ := pool hN f g hf hconv D hD a ha
  refine ⟨b, ⟨hb, ?_⟩, cb⟩
  intro z hz'
  rw [eb]
  exact hm (Set.mem_image_of_mem _ hz')
