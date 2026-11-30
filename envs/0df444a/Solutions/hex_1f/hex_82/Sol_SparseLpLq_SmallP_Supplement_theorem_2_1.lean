-- Prove2me | solution 1 for SparseLpLq.SmallP.Supplement.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:25.925028+00:00
-- url     : https://prove2.me/submissions/55beacf7-2478-45e7-8fea-3950a45f9c7d

import Mathlib
import Definitions.hex_70.hex_5c.Def_SparseLpLq_SmallP_Setting

open scoped ENNReal Matrix

open SparseLpLq
open SparseLpLq.SmallP

open SparseLpLq.SmallP
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (σ : ℝ)
    (q : ℝ≥0∞) (hq : 1 ≤ q) (hσ : 0 ≤ σ) (hfeas : (FEA A b σ q).Nonempty) (hb : σ < qNorm q b)
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → ℝ) (hx : x ∈ SOL A b σ p q) :
    let J : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ 0)
    let AJ : Matrix (Fin m) J ℝ := fun i j => A i j
    let lamMax : ℝ := sSup (spectrum ℝ (AJᵀ * AJ))
    let lamMin : ℝ := sInf (spectrum ℝ (AJᵀ * AJ))
    -- (i)
    ((0 < p → qNorm q (A *ᵥ x - b) = σ) ∧
      (p = 0 → ∃ α ∈ Set.Ioc (0 : ℝ) 1, qNorm q (A *ᵥ (α • x) - b) = σ ∧
        ∀ α' ∈ Set.Icc α 1, α' • x ∈ SOL A b σ 0 q)) ∧
    -- (ii)
    (p < 1 → lpObj 0 x = (J.card : ℝ) ∧ J.card = AJ.rank) ∧
    -- (iii)
    (p < 1 →
      (qNorm q b - σ) * (m : ℝ) ^ (min (1 / 2 - (q⁻¹).toReal) 0) /
          Real.sqrt ((J.card : ℝ) * lamMax) ≤ qNorm ⊤ x ∧
        qNorm ⊤ x ≤ (σ * (m : ℝ) ^ (max (1 / 2 - (q⁻¹).toReal) 0) + qNorm 2 b) /
          Real.sqrt lamMin ∧
        (σ = 0 → (fun j : J => x j) = (AJᵀ * AJ)⁻¹ *ᵥ (AJᵀ *ᵥ b))) := by
          intro J AJ lamMax lamMin
          have : Fact (1 ≤ q) := ⟨hq⟩
          obtain ⟨hxF, hxmin⟩ := hx
          -- basic norm facts
          have hTri : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)] (u v : Fin m → ℝ), qNorm r (u + v) ≤ qNorm r u + qNorm r v := by
            intro r _ u v
            unfold qNorm
            rw [WithLp.toLp_add]
            exact norm_add_le _ _
          have hNeg : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)] (u : Fin m → ℝ), qNorm r (-u) = qNorm r u := by
            intro r _ u
            unfold qNorm
            rw [WithLp.toLp_neg, norm_neg]
          have hSmul : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)] (c : ℝ) (u : Fin m → ℝ), qNorm r (c • u) = |c| * qNorm r u := by
            intro r _ c u
            unfold qNorm
            rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
          have hNonneg : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)] (u : Fin m → ℝ), 0 ≤ qNorm r u := fun r _ u => norm_nonneg _
          have hZero : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)] (u : Fin m → ℝ), qNorm r u = 0 → u = 0 := by
            intro r _ u h
            unfold qNorm at h
            rw [norm_eq_zero] at h
            have := congrArg WithLp.ofLp h
            simpa using this
          have hCont : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)], Continuous (fun u : Fin m → ℝ => qNorm r u) := by
            intro r _
            unfold qNorm
            exact continuous_norm.comp (PiLp.continuous_toLp r _)
          have hx0 : x ≠ 0 := by
            rintro rfl
            have h1 := hxF
            simp only [FEA, Set.mem_setOf_eq, Matrix.mulVec_zero, zero_sub, hNeg] at h1
            linarith
          have hi1 : 0 < p → qNorm q (A *ᵥ x - b) = σ := by
            intro hp0
            by_contra hne
            have hlt : qNorm q (A *ᵥ x - b) < σ := lt_of_le_of_ne hxF hne
            set r := qNorm q (A *ᵥ x - b) with hr
            set N := qNorm q (A *ᵥ x) with hN
            have hN0 : 0 ≤ N := hNonneg q _
            set t := min (1/2 : ℝ) ((σ - r) / (2 * (N + 1))) with ht
            have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
            have ht1 : t ≤ 1/2 := min_le_left _ _
            have htN : t * N < σ - r := by
              have h1 : t ≤ (σ - r) / (2 * (N + 1)) := min_le_right _ _
              rw [le_div_iff₀ (by positivity)] at h1
              nlinarith
            have hfe : ((1 - t) • x) ∈ FEA A b σ q := by
              show qNorm q (A *ᵥ ((1-t) • x) - b) ≤ σ
              have : A *ᵥ ((1-t) • x) - b = (A *ᵥ x - b) + (-t) • (A *ᵥ x) := by
                rw [Matrix.mulVec_smul]; ext i; simp; ring
              rw [this]
              refine (hTri q _ _).trans ?_
              rw [hSmul, abs_neg, abs_of_pos ht0]
              linarith
            have h2 := hxmin _ hfe
            simp only [lpObj, hp0.ne', if_false] at h2
            have h3 : ∑ i, |((1-t) • x) i| ^ p = (1-t)^p * ∑ i, |x i|^p := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
                abs_of_pos (by linarith : (0:ℝ) < 1 - t)]
            have hpos : 0 < ∑ i, |x i|^p := by
              obtain ⟨k, hk⟩ := Function.ne_iff.mp hx0
              exact Finset.sum_pos' (fun i _ => by positivity)
                ⟨k, Finset.mem_univ _, Real.rpow_pos_of_pos (abs_pos.2 hk) _⟩
            have hlt1 : (1-t)^p < 1 := Real.rpow_lt_one (by linarith) (by linarith) hp0
            rw [h3] at h2
            nlinarith
          have hi2 : p = 0 → ∃ α ∈ Set.Ioc (0 : ℝ) 1, qNorm q (A *ᵥ (α • x) - b) = σ ∧
                ∀ α' ∈ Set.Icc α 1, α' • x ∈ SOL A b σ 0 q := by
            intro hp0
            set f : ℝ → ℝ := fun α => qNorm q (A *ᵥ (α • x) - b) with hf
            have hfc : Continuous f := by
              have : f = fun α : ℝ => qNorm q (α • (A *ᵥ x) - b) := by
                funext α; simp only [f, Matrix.mulVec_smul]
              rw [this]
              exact (hCont q).comp ((continuous_id.smul continuous_const).sub continuous_const)
            have hconv : ∀ a c s : ℝ, 0 ≤ s → s ≤ 1 → f ((1-s)*a + s*c) ≤ (1-s) * f a + s * f c := by
              intro a c s hs0 hs1
              have : A *ᵥ (((1-s)*a + s*c) • x) - b
                  = (1-s) • (A *ᵥ (a • x) - b) + s • (A *ᵥ (c • x) - b) := by
                simp only [Matrix.mulVec_smul]; ext i; simp; ring
              show qNorm q _ ≤ _
              rw [this]
              refine (hTri q _ _).trans ?_
              rw [hSmul, hSmul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - s), abs_of_nonneg hs0]
            have hf0 : f 0 = qNorm q b := by
              simp only [f, zero_smul, Matrix.mulVec_zero, zero_sub, hNeg]
            have hf1 : f 1 ≤ σ := by
              show qNorm q (A *ᵥ ((1:ℝ) • x) - b) ≤ σ
              rw [one_smul]; exact hxF
            obtain ⟨α, hαI, hfα⟩ : ∃ α ∈ Set.Icc (0:ℝ) 1, f α = σ :=
              intermediate_value_Icc' zero_le_one hfc.continuousOn ⟨hf1, hf0 ▸ hb.le⟩
            have hα0 : α ≠ 0 := by
              rintro rfl; rw [hf0] at hfα; linarith
            refine ⟨α, ⟨lt_of_le_of_ne hαI.1 (Ne.symm hα0), hαI.2⟩, hfα, ?_⟩
            intro α' hα'
            have hα'pos : 0 < α' := lt_of_lt_of_le (lt_of_le_of_ne hαI.1 (Ne.symm hα0)) hα'.1
            have hfeas' : f α' ≤ σ := by
              rcases eq_or_lt_of_le hαI.2 with h | h
              · have : α' = 1 := le_antisymm hα'.2 (h ▸ hα'.1)
                rw [this]; exact hf1
              · set s := (α' - α) / (1 - α) with hs
                have hs0 : 0 ≤ s := div_nonneg (by linarith [hα'.1]) (by linarith)
                have hs1 : s ≤ 1 := by rw [div_le_one (by linarith)]; linarith [hα'.2]
                have hαe : α' = (1-s)*α + s*1 := by
                  rw [hs]; field_simp; ring
                have := hconv α 1 s hs0 hs1
                rw [← hαe, hfα] at this
                nlinarith
            refine ⟨hfeas', fun y hy => ?_⟩
            have : lpObj 0 (α' • x) = lpObj 0 x := by
              simp [lpObj, hα'pos.ne']
            rw [this]
            exact hp0 ▸ hxmin y hy
          have hker : p < 1 → ∀ v : J → ℝ, AJ *ᵥ v = 0 → v = 0 := by
            intro hp1 v hv
            by_contra hv0
            obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hv0
            classical
            set d : Fin n → ℝ := fun i => if h : i ∈ J then v ⟨i, h⟩ else 0 with hd
            have hAd : A *ᵥ d = 0 := by
              ext r
              have := congrFun hv r
              simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
              rw [← this]
              calc ∑ i, A r i * d i = ∑ i ∈ J, A r i * d i :=
                    (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [d, hi])).symm
                _ = ∑ j : J, A r j * d j := (Finset.sum_coe_sort J _).symm
                _ = ∑ j : J, AJ r j * v j := Finset.sum_congr rfl (fun j _ => by simp [d, AJ, j.2])
            have hdJ : ∀ i, x i = 0 → d i = 0 := by
              intro i hi
              have : i ∉ J := by simp [J, hi]
              simp [d, this]
            have hdk : d j0 ≠ 0 := by
              simp only [d, j0.2, dif_pos]; exact hj0
            have hxk : x j0 ≠ 0 := (Finset.mem_filter.mp j0.2).2
            have hfe : ∀ t : ℝ, x + t • d ∈ FEA A b σ q := by
              intro t
              show qNorm q (A *ᵥ (x + t • d) - b) ≤ σ
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAd, smul_zero, add_zero]; exact hxF
            rcases eq_or_lt_of_le hp.1 with hp0 | hp0
            · subst hp0
              set y := x + (-(x j0 / d j0)) • d with hy
              have h1 := hxmin y (hfe _)
              simp only [lpObj, if_true] at h1
              have hsub : Finset.univ.filter (fun i => y i ≠ 0) ⊂ Finset.univ.filter (fun i => x i ≠ 0) := by
                rw [Finset.ssubset_iff_of_subset]
                · refine ⟨j0, by simp [hxk], ?_⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, y, Pi.add_apply,
                    Pi.smul_apply, smul_eq_mul]
                  field_simp; ring
                · intro i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  intro hyi hxi; apply hyi; simp [y, hxi, hdJ i hxi]
              have := Finset.card_lt_card hsub
              have : ((Finset.univ.filter (fun i => y i ≠ 0)).card : ℝ) < (Finset.univ.filter (fun i => x i ≠ 0)).card := by
                exact_mod_cast this
              linarith
            · have hconc : ∀ a c : ℝ, |c| ≤ |a| → c ≠ 0 → |a + c| ^ p + |a - c| ^ p < 2 * |a| ^ p := by
                intro a c hca hc0
                have hsum : |a + c| + |a - c| = 2 * |a| ∧ |a + c| ≠ |a - c| := by
                  rcases le_total 0 a with ha | ha
                  · rw [abs_of_nonneg ha] at hca ⊢
                    have := abs_le.mp hca
                    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
                    refine ⟨by ring, fun h => hc0 (by linarith)⟩
                  · rw [abs_of_nonpos ha] at hca ⊢
                    have := abs_le.mp hca
                    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
                    refine ⟨by ring, fun h => hc0 (by linarith)⟩
                have key := (Real.strictConcaveOn_rpow hp0 hp1).2 (Set.mem_Ici.2 (abs_nonneg (a + c)))
                  (Set.mem_Ici.2 (abs_nonneg (a - c))) hsum.2 (by norm_num : (0:ℝ) < 1/2)
                  (by norm_num : (0:ℝ) < 1/2) (by norm_num)
                simp only [smul_eq_mul] at key
                have he : 1/2 * |a + c| + 1/2 * |a - c| = |a| := by linarith [hsum.1]
                rw [he] at key
                linarith
              have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j0, Finset.mem_univ _⟩
              set g : Fin n → ℝ := fun i => if d i = 0 then 1 else |x i| / |d i| with hg
              set t := Finset.univ.inf' hU g with ht
              have ht0 : 0 < t := by
                rw [ht, Finset.lt_inf'_iff]
                intro i _
                simp only [g]
                split_ifs with h
                · norm_num
                · exact div_pos (abs_pos.2 (fun hx => h (hdJ i hx))) (abs_pos.2 h)
              have htd : ∀ i, |t * d i| ≤ |x i| := by
                intro i
                rw [abs_mul, abs_of_pos ht0]
                by_cases h : d i = 0
                · simp [h]
                · have : t ≤ g i := Finset.inf'_le _ (Finset.mem_univ i)
                  simp only [g, h, if_false] at this
                  rwa [le_div_iff₀ (abs_pos.2 h)] at this
              have h1 := hxmin _ (hfe t)
              have h2 := hxmin _ (hfe (-t))
              simp only [lpObj, hp0.ne', if_false] at h1 h2
              have hlt : ∑ i, (|(x + t • d) i|^p + |(x + (-t) • d) i|^p) < ∑ i, 2 * |x i|^p := by
                apply Finset.sum_lt_sum
                · intro i _
                  by_cases h : d i = 0
                  · simp [h]; linarith
                  · have := hconc (x i) (t * d i) (htd i) (mul_ne_zero ht0.ne' h)
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg]
                    exact this.le
                · refine ⟨j0, Finset.mem_univ _, ?_⟩
                  have := hconc (x j0) (t * d j0) (htd j0) (mul_ne_zero ht0.ne' hdk)
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, ← sub_eq_add_neg]
                  exact this
              rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hlt
              linarith
          have hJne : J.Nonempty := by
            obtain ⟨k, hk⟩ := Function.ne_iff.mp hx0
            exact ⟨k, by simpa [J] using hk⟩
          have hquad : ∀ v : J → ℝ, v ⬝ᵥ ((AJᵀ * AJ) *ᵥ v) = (AJ *ᵥ v) ⬝ᵥ (AJ *ᵥ v) := by
            intro v
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          have hdet : p < 1 → (AJᵀ * AJ).det ≠ 0 := by
            intro hp1 h
            obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
            have h1 := hquad v
            rw [hv, dotProduct_zero] at h1
            exact hv0 (hker hp1 v (dotProduct_self_eq_zero.mp h1.symm))
          have hrank : p < 1 → J.card = AJ.rank := by
            intro hp1
            rw [← Matrix.rank_transpose_mul_self, Matrix.rank_of_isUnit _
              ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hdet hp1))), Fintype.card_coe]
          refine ⟨⟨hi1, hi2⟩, fun hp1 => ⟨by simp [lpObj, J], hrank hp1⟩, fun hp1 => ?_⟩
          have hB : (AJᵀ * AJ).IsHermitian := by
            simpa using Matrix.isHermitian_conjTranspose_mul_self AJ
          have hRay : ∀ (c : ℝ) (v : J → ℝ), (∀ i, c ≤ hB.eigenvalues i) →
              c * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((AJᵀ * AJ) *ᵥ v) := by
            intro c v hc
            have hspec := hB.spectral_theorem
            rw [Unitary.conjStarAlgAut_apply] at hspec
            have hUU := Unitary.coe_mul_star_self hB.eigenvectorUnitary
            rw [Unitary.coe_star] at hUU
            have hM : AJᵀ * AJ - c • 1 = (hB.eigenvectorUnitary : Matrix J J ℝ) *
                Matrix.diagonal (fun i => hB.eigenvalues i - c) * star (hB.eigenvectorUnitary : Matrix J J ℝ) := by
              have : Matrix.diagonal (fun i => hB.eigenvalues i - c)
                  = Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) - c • (1 : Matrix J J ℝ) := by
                ext i j
                by_cases h : i = j
                · subst h; simp
                · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
              rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU,
                ← hspec]
            have hpsd : (AJᵀ * AJ - c • 1).PosSemidef := by
              rw [hM]
              have := (Matrix.PosSemidef.diagonal (fun i => sub_nonneg.2 (hc i) : 0 ≤ fun i => hB.eigenvalues i - c)).mul_mul_conjTranspose_same
                (hB.eigenvectorUnitary : Matrix J J ℝ)
              simpa [Matrix.star_eq_conjTranspose] using this
            have := hpsd.dotProduct_mulVec_nonneg v
            simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
              dotProduct_smul, smul_eq_mul] at this
            linarith
          have hRay' : ∀ (c : ℝ) (v : J → ℝ), (∀ i, hB.eigenvalues i ≤ c) →
              v ⬝ᵥ ((AJᵀ * AJ) *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
            intro c v hc
            have hspec := hB.spectral_theorem
            rw [Unitary.conjStarAlgAut_apply] at hspec
            have hUU := Unitary.coe_mul_star_self hB.eigenvectorUnitary
            rw [Unitary.coe_star] at hUU
            have hM : c • 1 - AJᵀ * AJ = (hB.eigenvectorUnitary : Matrix J J ℝ) *
                Matrix.diagonal (fun i => c - hB.eigenvalues i) * star (hB.eigenvectorUnitary : Matrix J J ℝ) := by
              have : Matrix.diagonal (fun i => c - hB.eigenvalues i)
                  = c • (1 : Matrix J J ℝ) - Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
                ext i j
                by_cases h : i = j
                · subst h; simp
                · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
              rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU,
                ← hspec]
            have hpsd : (c • 1 - AJᵀ * AJ).PosSemidef := by
              rw [hM]
              have := (Matrix.PosSemidef.diagonal (fun i => sub_nonneg.2 (hc i) : 0 ≤ fun i => c - hB.eigenvalues i)).mul_mul_conjTranspose_same
                (hB.eigenvectorUnitary : Matrix J J ℝ)
              simpa [Matrix.star_eq_conjTranspose] using this
            have := hpsd.dotProduct_mulVec_nonneg v
            simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
              dotProduct_smul, smul_eq_mul] at this
            linarith
          have hJne' : Nonempty J := hJne.to_subtype
          have hspecR : spectrum ℝ (AJᵀ * AJ) = Set.range hB.eigenvalues := hB.spectrum_real_eq_range_eigenvalues
          have hlmax : lamMax = sSup (Set.range hB.eigenvalues) := by simp only [lamMax]; rw [hspecR]
          have hlmin : lamMin = sInf (Set.range hB.eigenvalues) := by simp only [lamMin]; rw [hspecR]
          have hev_le : ∀ i, hB.eigenvalues i ≤ lamMax := fun i => by
            rw [hlmax]; exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
          have hmin_le : ∀ i, lamMin ≤ hB.eigenvalues i := fun i => by
            rw [hlmin]; exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
          have hev_pos : ∀ i, 0 < hB.eigenvalues i := by
            intro i
            have hu := hB.mulVec_eigenvectorBasis i
            set u : J → ℝ := ⇑(hB.eigenvectorBasis i) with hu_def
            have hu0 : u ≠ 0 := by
              intro h
              apply hB.eigenvectorBasis.orthonormal.ne_zero i
              ext j
              simpa using congrFun h j
            have h1 := hquad u
            rw [hu, dotProduct_smul, smul_eq_mul] at h1
            have h2 : 0 < u ⬝ᵥ u := by
              rcases (dotProduct_self_eq_zero (v := u)).not.mpr hu0 |> lt_of_le_of_ne' (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)) with h
              exact h
            have h3 : 0 < (AJ *ᵥ u) ⬝ᵥ (AJ *ᵥ u) := by
              have : AJ *ᵥ u ≠ 0 := fun h => hu0 (hker hp1 u h)
              exact lt_of_le_of_ne' (Finset.sum_nonneg fun i _ => mul_self_nonneg _) ((dotProduct_self_eq_zero).not.mpr this)
            rw [← h1] at h3
            exact pos_of_mul_pos_left h3 h2.le
          have hmin_pos : 0 < lamMin := by
            obtain ⟨i, hi⟩ := (Set.range_nonempty hB.eigenvalues).csInf_mem (Set.finite_range _)
            rw [hlmin, ← hi]; exact hev_pos i
          have hmax_nn : 0 ≤ lamMax := le_trans (hev_pos hJne'.some).le (hev_le _)
          set w : J → ℝ := fun j => x j with hw
          have hAw : AJ *ᵥ w = A *ᵥ x := by
            ext r
            simp only [Matrix.mulVec, dotProduct]
            calc ∑ j : J, AJ r j * w j = ∑ j : J, A r j * x j := rfl
              _ = ∑ i ∈ J, A r i * x i := Finset.sum_coe_sort J (fun i => A r i * x i)
              _ = ∑ i, A r i * x i := Finset.sum_subset (Finset.subset_univ _)
                    (fun i _ hi => by simp [J] at hi; simp [hi])
          have h2norm : ∀ u : Fin m → ℝ, qNorm 2 u = Real.sqrt (u ⬝ᵥ u) := by
            intro u
            unfold qNorm
            rw [PiLp.norm_eq_of_L2]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Real.norm_eq_abs, sq_abs, sq]
          have hNn : 0 ≤ qNorm ⊤ x := norm_nonneg _
          have hinf_le : ∀ i, |x i| ≤ qNorm ⊤ x := fun i => by
            unfold qNorm; simpa using PiLp.norm_apply_le (WithLp.toLp ⊤ x) i
          have hinf_ge : ∀ C, (∀ i, |x i| ≤ C) → qNorm ⊤ x ≤ C := by
            intro C hC
            have : Nonempty (Fin n) := ⟨hJne.choose⟩
            unfold qNorm; rw [PiLp.norm_eq_ciSup]
            exact ciSup_le (fun i => by simpa using hC i)
          have hww : w ⬝ᵥ w ≤ J.card * (qNorm ⊤ x)^2 := by
            calc w ⬝ᵥ w = ∑ j : J, x j * x j := rfl
              _ ≤ ∑ _j : J, (qNorm ⊤ x)^2 := Finset.sum_le_sum fun j _ => by
                  have := mul_self_le_mul_self (abs_nonneg _) (hinf_le j)
                  rw [abs_mul_abs_self] at this; nlinarith
              _ = J.card * (qNorm ⊤ x)^2 := by simp
          have hxw : qNorm ⊤ x ≤ Real.sqrt (w ⬝ᵥ w) := by
            apply hinf_ge
            intro i
            by_cases hi : x i = 0
            · rw [hi, abs_zero]; exact Real.sqrt_nonneg _
            · apply Real.abs_le_sqrt
              have hiJ : i ∈ J := by simp [J, hi]
              have := Finset.single_le_sum (f := fun j : J => x j * x j) (fun j _ => mul_self_nonneg _)
                (Finset.mem_univ (⟨i, hiJ⟩ : J))
              simp only at this
              calc x i ^ 2 = x i * x i := sq _
                _ ≤ _ := this
          have h2A : qNorm 2 (A *ᵥ x) = Real.sqrt (w ⬝ᵥ ((AJᵀ * AJ) *ᵥ w)) := by
            rw [h2norm, hquad, hAw]
          have hm : 0 < m := by
            rcases Nat.eq_zero_or_pos m with h | h
            · subst h
              have : qNorm q b = 0 := by
                have hb0 : b = 0 := Subsingleton.elim _ _
                rw [hb0]; unfold qNorm; simp
              linarith
            · exact h
          have hmono : ∀ (a c : ℝ≥0∞) [Fact (1 ≤ a)] [Fact (1 ≤ c)], a ≤ c → ∀ y : Fin m → ℝ,
              ‖WithLp.toLp c y‖ ≤ ‖WithLp.toLp a y‖ := by
            intro a c ha hc hac y
            have hN : ∀ i, |y i| ≤ ‖WithLp.toLp a y‖ := fun i => by
              simpa using PiLp.norm_apply_le (WithLp.toLp a y) i
            by_cases hcT : c = ⊤
            · subst hcT
              have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
              rw [PiLp.norm_eq_ciSup]
              exact ciSup_le (fun i => by simpa using hN i)
            have haT : a ≠ ⊤ := ne_top_of_le_ne_top hcT hac
            have ha1 : 1 ≤ a.toReal := by
              have := ha.out; rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono haT this
            have hac' : a.toReal ≤ c.toReal := ENNReal.toReal_mono hcT hac
            set A := a.toReal
            set C := c.toReal
            set N := ‖WithLp.toLp a y‖
            have hN0 : 0 ≤ N := norm_nonneg _
            have hNa : N = (∑ i, |y i| ^ A) ^ (1 / A) := by
              simp only [N]; rw [PiLp.norm_eq_sum (by linarith)]; simp [A]
            have hS : ∑ i, |y i| ^ A = N ^ A := by
              rw [hNa, ← Real.rpow_mul (Finset.sum_nonneg fun i _ => by positivity), one_div,
                inv_mul_cancel₀ (by linarith), Real.rpow_one]
            rw [PiLp.norm_eq_sum (by linarith)]
            simp only [PiLp.toLp_apply, Real.norm_eq_abs]
            have hsum : ∑ i, |y i| ^ C ≤ N ^ C := by
              calc ∑ i, |y i| ^ C = ∑ i, |y i| ^ A * |y i| ^ (C - A) := Finset.sum_congr rfl fun i _ => by
                    rw [← Real.rpow_add' (abs_nonneg _) (by linarith)]; ring_nf
                _ ≤ ∑ i, |y i| ^ A * N ^ (C - A) := Finset.sum_le_sum fun i _ =>
                    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hN i) (by linarith)) (by positivity)
                _ = N ^ A * N ^ (C - A) := by rw [← Finset.sum_mul, hS]
                _ = N ^ C := by rw [← Real.rpow_add' hN0 (by linarith)]; ring_nf
            calc (∑ i, |y i| ^ C) ^ (1 / C) ≤ (N ^ C) ^ (1 / C) :=
                  Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity) hsum (by positivity)
              _ = N := by rw [← Real.rpow_mul hN0, mul_one_div_cancel (by linarith), Real.rpow_one]
          have hhold : ∀ (a c : ℝ≥0∞) [Fact (1 ≤ a)] [Fact (1 ≤ c)], a ≤ c → ∀ y : Fin m → ℝ,
              ‖WithLp.toLp a y‖ ≤ (m : ℝ) ^ (a⁻¹.toReal - c⁻¹.toReal) * ‖WithLp.toLp c y‖ := by
            intro a c ha hc hac y
            have hm' : (0:ℝ) < m := by exact_mod_cast hm
            by_cases haT : a = ⊤
            · subst haT
              have : c = ⊤ := top_le_iff.mp hac
              subst this; simp
            have ha1 : 1 ≤ a.toReal := by
              have := ha.out; rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono haT this
            set A := a.toReal with hA
            have hainv : a⁻¹.toReal = 1 / A := by rw [ENNReal.toReal_inv, one_div]
            have hNa : ‖WithLp.toLp a y‖ = (∑ i, |y i| ^ A) ^ (1 / A) := by
              rw [PiLp.norm_eq_sum (by linarith)]; simp [A]
            have hSa0 : 0 ≤ ∑ i, |y i| ^ A := Finset.sum_nonneg fun i _ => by positivity
            by_cases hcT : c = ⊤
            · subst hcT
              set N := ‖WithLp.toLp ⊤ y‖
              have hN0 : 0 ≤ N := norm_nonneg _
              have hN : ∀ i, |y i| ≤ N := fun i => by
                rw [show |y i| = ‖(WithLp.toLp ⊤ y) i‖ by simp]; exact PiLp.norm_apply_le _ i
              have hS : ∑ i, |y i| ^ A ≤ m * N ^ A := by
                calc ∑ i, |y i| ^ A ≤ ∑ _i : Fin m, N ^ A := Finset.sum_le_sum fun i _ =>
                      Real.rpow_le_rpow (abs_nonneg _) (hN i) (by linarith)
                  _ = m * N ^ A := by simp
              rw [hNa, hainv, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]
              calc (∑ i, |y i| ^ A) ^ (1 / A) ≤ (m * N ^ A) ^ (1 / A) :=
                    Real.rpow_le_rpow hSa0 hS (by positivity)
                _ = (m:ℝ) ^ (1 / A) * N := by
                    rw [Real.mul_rpow hm'.le (by positivity), ← Real.rpow_mul hN0, mul_one_div_cancel (by linarith),
                      Real.rpow_one]
            have hac' : a.toReal ≤ c.toReal := ENNReal.toReal_mono hcT hac
            set C := c.toReal with hC
            have hcinv : c⁻¹.toReal = 1 / C := by rw [ENNReal.toReal_inv, one_div]
            have hNc : ‖WithLp.toLp c y‖ = (∑ i, |y i| ^ C) ^ (1 / C) := by
              rw [PiLp.norm_eq_sum (by linarith)]; simp [C]
            have hSc0 : 0 ≤ ∑ i, |y i| ^ C := Finset.sum_nonneg fun i _ => by positivity
            have key := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
              (f := fun i => |y i| ^ A) (p := C / A) (by rw [le_div_iff₀ (by linarith)]; linarith)
              (fun i _ => by positivity)
            simp only [Finset.card_univ, Fintype.card_fin] at key
            have e1 : ∀ i, (|y i| ^ A) ^ (C / A) = |y i| ^ C := fun i => by
              rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (by linarith)]
            simp only [e1] at key
            rw [hNa, hNc, hainv, hcinv]
            have hA0 : A ≠ 0 := (by linarith : (0:ℝ) < A).ne'
            have hC0 : C ≠ 0 := (by linarith : (0:ℝ) < C).ne'
            have e2 : (∑ i, |y i| ^ A) ^ (1 / A) = ((∑ i, |y i| ^ A) ^ (C / A)) ^ (1 / C) := by
              rw [← Real.rpow_mul hSa0]; congr 1; field_simp
            rw [e2]
            calc ((∑ i, |y i| ^ A) ^ (C / A)) ^ (1 / C) ≤ ((m:ℝ) ^ (C / A - 1) * ∑ i, |y i| ^ C) ^ (1 / C) :=
                  Real.rpow_le_rpow (by positivity) key (by positivity)
              _ = (m:ℝ) ^ (1 / A - 1 / C) * (∑ i, |y i| ^ C) ^ (1 / C) := by
                  rw [Real.mul_rpow (by positivity) hSc0, ← Real.rpow_mul hm'.le]
                  congr 2; field_simp
          have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
          have h2inv : (2:ℝ≥0∞)⁻¹.toReal = 1 / 2 := by norm_num
          have N1 : ∀ y : Fin m → ℝ, qNorm q y * (m : ℝ) ^ (min (1 / 2 - (q⁻¹).toReal) 0) ≤ qNorm 2 y := by
            intro y
            have hy0 : 0 ≤ qNorm q y := hNonneg q y
            rcases le_total q 2 with h | h
            · have h1 := hhold q 2 h y
              rw [h2inv] at h1
              calc qNorm q y * (m : ℝ) ^ (min (1 / 2 - (q⁻¹).toReal) 0)
                  ≤ qNorm q y * (m : ℝ) ^ (1 / 2 - (q⁻¹).toReal) :=
                    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (min_le_left _ _)) hy0
                _ ≤ ((m : ℝ) ^ ((q⁻¹).toReal - 1 / 2) * qNorm 2 y) * (m : ℝ) ^ (1 / 2 - (q⁻¹).toReal) :=
                    mul_le_mul_of_nonneg_right h1 (by positivity)
                _ = qNorm 2 y := by
                    rw [mul_comm, ← mul_assoc, ← Real.rpow_add (by linarith)]; ring_nf; simp
            · have h1 := hmono 2 q h y
              calc qNorm q y * (m : ℝ) ^ (min (1 / 2 - (q⁻¹).toReal) 0)
                  ≤ qNorm q y * (m : ℝ) ^ (0:ℝ) :=
                    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)) hy0
                _ ≤ qNorm 2 y := by rw [Real.rpow_zero, mul_one]; exact h1
          have N2 : ∀ y : Fin m → ℝ, qNorm 2 y ≤ (m : ℝ) ^ (max (1 / 2 - (q⁻¹).toReal) 0) * qNorm q y := by
            intro y
            have hy0 : 0 ≤ qNorm q y := hNonneg q y
            rcases le_total q 2 with h | h
            · have h1 := hmono q 2 h y
              calc qNorm 2 y ≤ (m : ℝ) ^ (0:ℝ) * qNorm q y := by rw [Real.rpow_zero, one_mul]; exact h1
                _ ≤ _ := mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_exponent_le hm1 (le_max_right _ _)) hy0
            · have h1 := hhold 2 q h y
              rw [h2inv] at h1
              exact h1.trans (mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_exponent_le hm1 (le_max_left _ _)) hy0)
          have hm0 : 0 ≤ (m : ℝ) ^ (min (1 / 2 - (q⁻¹).toReal) 0) := Real.rpow_nonneg (Nat.cast_nonneg _) _
          have hm0' : 0 ≤ (m : ℝ) ^ (max (1 / 2 - (q⁻¹).toReal) 0) := Real.rpow_nonneg (Nat.cast_nonneg _) _
          refine ⟨?_, ?_, ?_⟩
          · have hb1 : qNorm q b - σ ≤ qNorm q (A *ᵥ x) := by
              have := hTri q (A *ᵥ x) (-(A *ᵥ x - b))
              rw [hNeg] at this
              have e : A *ᵥ x + -(A *ᵥ x - b) = b := by abel
              rw [e] at this
              linarith [show qNorm q (A *ᵥ x - b) ≤ σ from hxF]
            apply div_le_of_le_mul₀ (Real.sqrt_nonneg _) hNn
            calc (qNorm q b - σ) * (m : ℝ) ^ (min (1 / 2 - (q⁻¹).toReal) 0)
                ≤ qNorm q (A *ᵥ x) * (m : ℝ) ^ (min (1 / 2 - (q⁻¹).toReal) 0) :=
                  mul_le_mul_of_nonneg_right hb1 hm0
              _ ≤ qNorm 2 (A *ᵥ x) := N1 _
              _ = Real.sqrt (w ⬝ᵥ ((AJᵀ * AJ) *ᵥ w)) := h2A
              _ ≤ Real.sqrt (lamMax * (J.card * (qNorm ⊤ x)^2)) := by
                  apply Real.sqrt_le_sqrt
                  calc _ ≤ lamMax * (w ⬝ᵥ w) := hRay' lamMax w hev_le
                    _ ≤ _ := mul_le_mul_of_nonneg_left hww hmax_nn
              _ = qNorm ⊤ x * Real.sqrt (J.card * lamMax) := by
                  rw [show lamMax * (J.card * (qNorm ⊤ x)^2) = (qNorm ⊤ x)^2 * (J.card * lamMax) by ring,
                    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNn]
          · rw [le_div_iff₀ (Real.sqrt_pos.2 hmin_pos)]
            have h1 : Real.sqrt (w ⬝ᵥ w) * Real.sqrt lamMin ≤ qNorm 2 (A *ᵥ x) := by
              have hww0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
              rw [h2A, ← Real.sqrt_mul hww0 lamMin]
              apply Real.sqrt_le_sqrt
              have := hRay lamMin w hmin_le
              linarith
            have h2 : qNorm 2 (A *ᵥ x) ≤ qNorm 2 (A *ᵥ x - b) + qNorm 2 b := by
              have := hTri 2 (A *ᵥ x - b) b
              rwa [sub_add_cancel] at this
            have h3 := N2 (A *ᵥ x - b)
            have h4 : (m : ℝ) ^ (max (1 / 2 - (q⁻¹).toReal) 0) * qNorm q (A *ᵥ x - b)
                ≤ (m : ℝ) ^ (max (1 / 2 - (q⁻¹).toReal) 0) * σ := mul_le_mul_of_nonneg_left hxF hm0'
            have h5 := mul_le_mul_of_nonneg_right hxw (Real.sqrt_nonneg lamMin)
            nlinarith
          · intro hσ0
            have hAx : A *ᵥ x = b := by
              have h0 : qNorm q (A *ᵥ x - b) = 0 := le_antisymm (hσ0 ▸ hxF) (hNonneg q _)
              exact sub_eq_zero.mp (hZero q _ h0)
            have hU : IsUnit (AJᵀ * AJ).det := isUnit_iff_ne_zero.2 (hdet hp1)
            show w = _
            rw [← hAx, ← hAw, Matrix.mulVec_mulVec w AJᵀ AJ, Matrix.mulVec_mulVec w,
              Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
