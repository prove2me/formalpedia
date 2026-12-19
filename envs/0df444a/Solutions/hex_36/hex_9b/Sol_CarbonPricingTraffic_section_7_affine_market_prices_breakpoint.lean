-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_market_prices_breakpoint
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:11:10.475678+00:00
-- url     : https://prove2.me/submissions/f6d2f775-fa05-4bba-bfcc-db41fa4e53ed

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_58.hex_4a.Thm_CarbonPricingTraffic_section_7_affine_curve_piecewise_affine
import Theorems.hex_a3.hex_27.Thm_CarbonPricingTraffic_section_7_affine_emission_price_sensitivity
import Theorems.hex_1b.hex_01.Thm_CarbonPricingTraffic_section_5_3_market_monotone_uniqueness

namespace CarbonPricingTraffic.MKT

/-- An affine curve that takes the same value at two distinct points of `I` is constant on `I`. -/
lemma const_of_two {ι : Type} (x : ℝ → ι → ℝ) (I : Set ℝ) (h : AffineOnSet x I) (a b c : ℝ)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hab : a < b) (e : x a = x b) : x c = x b := by
  obtain ⟨α, β, hαβ⟩ := h
  rw [hαβ a ha, hαβ b hb] at e
  have e2 : (b - a) • β = 0 := by
    rw [sub_smul]
    have := congrArg (fun v => v - α) e
    simp only [add_sub_cancel_left] at this
    rw [this, sub_self]
  have hβ : β = 0 := by
    rcases smul_eq_zero.mp e2 with h | h
    · exact absurd h (sub_ne_zero.mpr hab.ne')
    · exact h
  rw [hαβ c hc, hαβ b hb, hβ, smul_zero, smul_zero]

end CarbonPricingTraffic.MKT

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 * 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        AffineOnSet xf (Set.Ici (t (Fin.last n))) ∧
        ∀ B : ℝ, (∃ l, 0 ≤ l ∧ N.G1 g0 (xf l) ≤ B) →
          let M : Set ℝ := {l | 0 ≤ l ∧ N.G1 g0 (xf l) ≤ B ∧ l * (N.G1 g0 (xf l) - B) = 0}
          ∃ ls ∈ M, (∀ l ∈ M, ls ≤ l ∧ xf l = xf ls) ∧
            (M = {ls} ∨ M = Set.Ici ls ∨ ∃ k : Fin (n + 1), ls < t k ∧ M = Set.Icc ls (t k)) := by
  intro τ
  obtain ⟨xf, hu, n, hn, hcont, t, ht0, htm, hpc, htl⟩ :=
    section_7_affine_curve_piecewise_affine N A b g0 hA
  obtain ⟨m, -, hsens⟩ := section_7_affine_emission_price_sensitivity N A b g0 hA
  refine ⟨xf, hu, n, hn, t, ht0, htm, hpc, htl, ?_⟩
  intro B ⟨l₀, hl₀, hBl₀⟩ M
  set Γ : ℝ → ℝ := fun l => N.G1 g0 (xf l) with hΓ
  have hmem : ∀ l, xf l ∈ N.WE1 τ g0 l := fun l => (hu l (xf l)).mpr rfl
  have anti : ∀ l₁ l₂, l₁ ≤ l₂ → Γ l₂ ≤ Γ l₁ := fun l₁ l₂ h =>
    (hsens l₁ l₂ h (xf l₁) (hmem l₁) (xf l₂) (hmem l₂)).1
  -- monotonicity of τ
  have hdiff : ∀ x y : N.Flow, ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) =
      ∑ p, (x - y) p * ∑ q, A p q * (x - y) q := by
    intro x y
    apply Finset.sum_congr rfl
    intro p _
    simp only [τ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hstrictτ : ∀ x y : N.Flow, x ≠ y → 0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x y hxy
    rw [hdiff]; exact hA _ (sub_ne_zero.mpr hxy)
  have hmonτ : ∀ x y : N.Flow, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · exact (hstrictτ x y hxy).le
  -- equal emissions force equal flows
  have hstrict : ∀ l₁ l₂, 0 ≤ l₁ → 0 ≤ l₂ → Γ l₁ = Γ l₂ → xf l₁ = xf l₂ := by
    intro l₁ l₂ h1 h2 he
    have := section_5_3_market_monotone_uniqueness N (J := Unit) τ
      (fun x _ y _ => hmonτ x y) (fun _ => g0) (fun _ => Γ l₁) (fun _ => l₁) (fun _ => l₂)
      (xf l₁) (xf l₂) (fun _ => h1) (hmem l₁) (fun _ => le_rfl)
      (fun _ => by show l₁ * (N.G1 g0 (xf l₁) - N.G1 g0 (xf l₁)) = 0; ring)
      (fun _ => h2) (hmem l₂) (fun _ => (show N.G1 g0 (xf l₂) ≤ N.G1 g0 (xf l₁) from he.symm.le))
      (fun _ => by
        have he' : N.G1 g0 (xf l₁) = N.G1 g0 (xf l₂) := he
        show l₂ * (N.G1 g0 (xf l₂) - N.G1 g0 (xf l₁)) = 0; rw [he']; ring)
    exact this.2.2.2 (fun x _ y _ hxy => hstrictτ x y hxy)
  have hGc : ContinuousOn Γ (Set.Ici 0) := by
    have : Continuous (fun x : N.Flow => N.G1 g0 x) := by
      unfold Inst.G1
      exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_apply p)
    exact this.comp_continuousOn hcont
  set T : Set ℝ := Set.Ici 0 ∩ Γ ⁻¹' Set.Iic B with hT
  have hTc : IsClosed T := hGc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have hTne : T.Nonempty := ⟨l₀, hl₀, hBl₀⟩
  have hTbdd : BddBelow T := ⟨0, fun l hl => hl.1⟩
  set ls := sInf T with hls
  have hlsT : ls ∈ T := hTc.csInf_mem hTne hTbdd
  have hls0 : 0 ≤ ls := hlsT.1
  have hmin : ∀ l, 0 ≤ l → Γ l ≤ B → ls ≤ l := fun l h1 h2 => csInf_le hTbdd ⟨h1, h2⟩
  have hbelow : ∀ l, 0 ≤ l → l < ls → B < Γ l := by
    intro l h1 h2
    by_contra h
    push Not at h
    exact absurd (hmin l h1 h) (not_le.mpr h2)
  have htight : 0 < ls → Γ ls = B := by
    intro hpos
    apply le_antisymm hlsT.2
    have hcl : IsClosed (Set.Ici 0 ∩ Γ ⁻¹' Set.Ici B) :=
      hGc.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    have hsub : Set.Ico 0 ls ⊆ Set.Ici 0 ∩ Γ ⁻¹' Set.Ici B :=
      fun l hl => ⟨hl.1, (hbelow l hl.1 hl.2).le⟩
    have := closure_minimal hsub hcl
    rw [closure_Ico hpos.ne] at this
    exact (this ⟨hls0, le_rfl⟩).2
  have hlsM : ls ∈ M := by
    refine ⟨hls0, hlsT.2, ?_⟩
    rcases eq_or_lt_of_le hls0 with h | h
    · rw [← h]; ring
    · show ls * (Γ ls - B) = 0
      rw [htight h]; ring
  -- every market price lies above `ls` and has the same flow
  have hM : ∀ l ∈ M, ls ≤ l ∧ (ls < l → Γ ls = B ∧ xf l = xf ls) := by
    intro l ⟨h0, hB, hc⟩
    refine ⟨hmin l h0 hB, fun hlt => ?_⟩
    have hl : 0 < l := lt_of_le_of_lt hls0 hlt
    have hΓl : Γ l = B := by
      rcases mul_eq_zero.mp hc with h | h
      · exact absurd h hl.ne'
      · exact sub_eq_zero.mp h
    have hΓls : Γ ls = B := le_antisymm hlsT.2 (hΓl ▸ anti ls l hlt.le)
    exact ⟨hΓls, hstrict l ls h0 hls0 (hΓl.trans hΓls.symm)⟩
  refine ⟨ls, hlsM, fun l hl => ⟨(hM l hl).1, ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le (hM l hl).1 with h | h
    · rw [h]
    · exact ((hM l hl).2 h).2
  by_cases hBs : Γ ls < B
  · refine Or.inl ?_
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨hlsM, fun l hl => ?_⟩
    rcases eq_or_lt_of_le (hM l hl).1 with h | h
    · exact h.symm
    · exact absurd ((hM l hl).2 h).1 hBs.ne
  have hΓls : Γ ls = B := le_antisymm hlsT.2 (not_lt.mp hBs)
  -- `M` is the set of prices above `ls` with the same flow
  set K : Set ℝ := Set.Ici ls ∩ xf ⁻¹' {xf ls} with hK
  have hMK : M = K := by
    ext l
    constructor
    · intro hl
      refine ⟨(hM l hl).1, ?_⟩
      rcases eq_or_lt_of_le (hM l hl).1 with h | h
      · rw [← h]; rfl
      · exact ((hM l hl).2 h).2
    · intro ⟨h1, h2⟩
      have h2' : xf l = xf ls := h2
      have hl0 : 0 ≤ l := le_trans hls0 h1
      have : Γ l = B := by show N.G1 g0 (xf l) = B; rw [h2']; exact hΓls
      refine ⟨hl0, this.le, ?_⟩
      show l * (Γ l - B) = 0
      rw [this]; ring
  -- `K` is an interval starting at `ls`
  have hKint : ∀ u ∈ K, ∀ l, ls ≤ l → l ≤ u → l ∈ K := by
    intro u ⟨hu1, hu2⟩ l h1 h2
    have hu2' : xf u = xf ls := hu2
    have hΓu : Γ u = Γ ls := by show N.G1 g0 (xf u) = N.G1 g0 (xf ls); rw [hu2']
    have e : Γ l = Γ ls := le_antisymm (anti ls l h1) (hΓu ▸ anti l u h2)
    exact ⟨h1, hstrict l ls (le_trans hls0 h1) hls0 e⟩
  have hlsK : ls ∈ K := ⟨Set.mem_Ici.mpr le_rfl, rfl⟩
  rw [hMK]
  by_cases hbdd : BddAbove K
  swap
  · refine Or.inr (Or.inl ?_)
    ext l
    refine ⟨fun h => h.1, fun h => ?_⟩
    have h' : ls ≤ l := h
    rw [not_bddAbove_iff] at hbdd
    obtain ⟨u, hu, hlu⟩ := hbdd l
    exact hKint u hu l h' hlu.le
  have hKc : IsClosed K :=
    (hcont.mono (Set.Ici_subset_Ici.mpr hls0)).preimage_isClosed_of_isClosed isClosed_Ici
      isClosed_singleton
  set ub := sSup K with hub
  have hubK : ub ∈ K := hKc.csSup_mem ⟨ls, hlsK⟩ hbdd
  have hKIcc : K = Set.Icc ls ub := by
    ext l
    refine ⟨fun h => ⟨h.1, le_csSup hbdd h⟩, fun h => hKint ub hubK l h.1 h.2⟩
  have hlsub : ls ≤ ub := hubK.1
  rcases eq_or_lt_of_le hlsub with heq | hlt
  · refine Or.inl ?_
    rw [hKIcc, ← heq, Set.Icc_self]
  have hKub : ∀ c, c ∈ K → c ≤ ub := fun c hc => le_csSup hbdd hc
  classical
  set J := Finset.univ.filter (fun j : Fin (n + 1) => t j < ub) with hJ
  have hJne : J.Nonempty := ⟨0, by simp [hJ, ht0]; linarith⟩
  set j := J.max' hJne with hj
  have hjJ : t j < ub := by
    have := J.max'_mem hJne
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hjmax : ∀ i, t i < ub → i ≤ j := fun i hi => J.le_max' i (by simp [hJ, hi])
  set a := max ls (t j) with ha
  have hau : a < ub := max_lt hlt hjJ
  have haK : a ∈ K := hKIcc ▸ ⟨le_max_left _ _, hau.le⟩
  have hxa : xf a = xf ub := by
    have h1 : xf a = xf ls := haK.2
    have h2 : xf ub = xf ls := hubK.2
    rw [h1, h2]
  by_cases hjl : j = Fin.last n
  · exfalso
    have hc := MKT.const_of_two xf _ htl a ub (ub + 1)
      (Set.mem_Ici.mpr (hjl ▸ le_max_right _ _)) (Set.mem_Ici.mpr (hjl ▸ hjJ.le))
      (Set.mem_Ici.mpr (by rw [← hjl]; linarith)) hau hxa
    have : ub + 1 ∈ K := ⟨Set.mem_Ici.mpr (by linarith), by
      show xf (ub + 1) = xf ls; rw [hc]; exact hubK.2⟩
    linarith [hKub _ this]
  have hjlt : j.val < n := by
    have := j.isLt
    have : j.val ≠ n := fun h => hjl (Fin.ext (by simp [h]))
    omega
  set kk : Fin n := ⟨j.val, hjlt⟩ with hkk
  have hkc : kk.castSucc = j := Fin.ext rfl
  have hb : ub ≤ t kk.succ := by
    by_contra h
    push Not at h
    have := hjmax kk.succ h
    rw [Fin.le_def] at this
    simp [hkk] at this
  rcases eq_or_lt_of_le hb with hbe | hblt
  · refine Or.inr (Or.inr ⟨kk.succ, hbe ▸ hlt, ?_⟩)
    rw [hKIcc, hbe]
  · exfalso
    have hpiece := hpc kk
    rw [hkc] at hpiece
    have hc := MKT.const_of_two xf _ hpiece a ub ((ub + t kk.succ) / 2)
      ⟨le_max_right _ _, by linarith⟩ ⟨hjJ.le, hb⟩ ⟨by linarith, by linarith⟩ hau hxa
    have : (ub + t kk.succ) / 2 ∈ K := ⟨Set.mem_Ici.mpr (by linarith), by
      show xf ((ub + t kk.succ) / 2) = xf ls; rw [hc]; exact hubK.2⟩
    linarith [hKub _ this]
