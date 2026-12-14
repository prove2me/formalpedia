-- Prove2me | solution 1 for ChoiceCDLP.Efficient.efficient_iff_exists_isMax
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:24:28.004046+00:00
-- url     : https://prove2.me/submissions/10d094ca-573c-4750-acad-37e2bc3908a4

import Mathlib
import Definitions.hex_a0.hex_e1.Def_ChoiceCDLP_Efficient_ChoiceNetwork
import Definitions.hex_6d.hex_7f.Def_ChoiceCDLP_Efficient_IsEfficient
set_option autoImplicit false
namespace ChoiceCDLP.Efficient

lemma cone_closed {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq ι] (v : ι → E) (s : Finset ι) :
    ∀ H : Set E, IsClosed {x : E | ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧
      ∃ h ∈ Submodule.span ℝ H, x = ∑ i ∈ s, a i • v i + h} := by
  induction s using Finset.induction_on with
  | empty =>
    intro H
    have : {x : E | ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧
      ∃ h ∈ Submodule.span ℝ H, x = ∑ i ∈ (∅ : Finset ι), a i • v i + h} =
        (Submodule.span ℝ H : Set E) := by
      ext x
      simp only [Set.mem_setOf_eq, Finset.sum_empty, zero_add, SetLike.mem_coe]
      constructor
      · rintro ⟨a, _, h, hh, rfl⟩; exact hh
      · intro hx; exact ⟨fun _ => 0, fun _ => le_rfl, x, hx, rfl⟩
    rw [this]; exact Submodule.closed_of_finiteDimensional _
  | insert j s hj ih =>
    intro H
    set C : Set E := {x : E | ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧
      ∃ h ∈ Submodule.span ℝ H, x = ∑ i ∈ s, a i • v i + h} with hC
    have hCc : IsClosed C := ih H
    have hC'' := ih (insert (v j) H)
    have hscale : ∀ c ∈ C, ∀ r : ℝ, 0 ≤ r → r • c ∈ C := by
      rintro c ⟨a, ha, h, hh, rfl⟩ r hr
      refine ⟨fun i => r * a i, fun i => mul_nonneg hr (ha i), r • h,
        Submodule.smul_mem _ _ hh, ?_⟩
      rw [smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul]
    apply isClosed_of_closure_subset
    intro x hx
    rw [mem_closure_iff_seq_limit] at hx
    obtain ⟨y, hyC, hy⟩ := hx
    choose a ha h hh hyeq using hyC
    have hyeq' : ∀ n, y n = (∑ i ∈ s, a n i • v i + h n) + a n j • v j := by
      intro n
      rw [hyeq n, Finset.sum_insert hj]; abel
    have hcmem : ∀ n, (∑ i ∈ s, a n i • v i + h n) ∈ C := fun n => ⟨a n, ha n, h n, hh n, rfl⟩
    have hx'' : x ∈ {x : E | ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧
        ∃ h ∈ Submodule.span ℝ (insert (v j) H), x = ∑ i ∈ s, a i • v i + h} := by
      refine hC''.mem_of_tendsto hy (Filter.Eventually.of_forall fun n => ?_)
      refine ⟨a n, ha n, h n + a n j • v j, ?_, ?_⟩
      · exact Submodule.add_mem _ (Submodule.span_mono (Set.subset_insert _ _) (hh n))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      · rw [hyeq' n]; abel
    have ht0 : ∀ n, 0 ≤ a n j := fun n => ha n j
    by_cases hb : ∃ M : ℝ, ∀ n, a n j ≤ M
    · obtain ⟨M, hM⟩ := hb
      obtain ⟨τ, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (0:ℝ) M)
        (x := fun n => a n j) (fun n => ⟨ht0 n, hM n⟩)
      have hτ : 0 ≤ τ := ge_of_tendsto' hlim (fun n => ht0 _)
      have h1 : Filter.Tendsto (fun n => (∑ i ∈ s, a (φ n) i • v i + h (φ n))) Filter.atTop
          (nhds (x - τ • v j)) := by
        have := (hy.comp hφ.tendsto_atTop).sub (hlim.smul_const (v j))
        refine this.congr (fun n => ?_)
        simp only [Function.comp]
        rw [hyeq' (φ n)]; abel
      have h2 : x - τ • v j ∈ C :=
        hCc.mem_of_tendsto h1 (Filter.Eventually.of_forall fun n => hcmem (φ n))
      obtain ⟨a0, ha0, h0, hh0, he⟩ := h2
      refine ⟨Function.update a0 j τ, ?_, h0, hh0, ?_⟩
      · intro i
        by_cases hij : i = j
        · subst hij; simpa using hτ
        · rw [Function.update_of_ne hij]; exact ha0 i
      · rw [Finset.sum_insert hj, Function.update_self]
        have : ∑ i ∈ s, Function.update a0 j τ i • v i = ∑ i ∈ s, a0 i • v i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
        rw [this]
        have := eq_add_of_sub_eq he
        rw [this]; abel
    · push Not at hb
      have hBd := hy.norm.bddAbove_range
      obtain ⟨B, hB⟩ := hBd
      have hB' : ∀ n, ‖y n‖ ≤ B := fun n => hB ⟨n, rfl⟩
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' 0)
      have hneg : -v j ∈ C := by
        rw [← hCc.closure_eq]
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := hb (B / ε + 1)
        have hpos : 0 < a n j := lt_of_le_of_lt (by positivity) hn
        refine ⟨(a n j)⁻¹ • (∑ i ∈ s, a n i • v i + h n),
          hscale _ (hcmem n) _ (inv_nonneg.2 hpos.le), ?_⟩
        have e1 : (a n j)⁻¹ • (∑ i ∈ s, a n i • v i + h n)
            = (a n j)⁻¹ • y n - v j := by
          have : (∑ i ∈ s, a n i • v i + h n) = y n - a n j • v j := by
            rw [hyeq' n]; abel
          rw [this, smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        rw [dist_eq_norm, e1]
        have : -v j - ((a n j)⁻¹ • y n - v j) = -((a n j)⁻¹ • y n) := by abel
        rw [this, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
        have h3 : B < ε * a n j := by
          have : B / ε * ε = B := by field_simp
          nlinarith
        calc (a n j)⁻¹ * ‖y n‖ ≤ (a n j)⁻¹ * B :=
              mul_le_mul_of_nonneg_left (hB' n) (inv_nonneg.2 hpos.le)
          _ < ε := by
              rw [inv_mul_lt_iff₀ hpos]; linarith
      obtain ⟨a1, ha1, h1, hh1, he1⟩ := hx''
      obtain ⟨r, z, hz, hrz⟩ := Submodule.mem_span_insert.1 hh1
      obtain ⟨a0, ha0, h0, hh0, he0⟩ := hneg
      by_cases hr : 0 ≤ r
      · refine ⟨Function.update a1 j r, ?_, z, hz, ?_⟩
        · intro i
          by_cases hij : i = j
          · subst hij; simpa using hr
          · rw [Function.update_of_ne hij]; exact ha1 i
        · rw [Finset.sum_insert hj, Function.update_self]
          have : ∑ i ∈ s, Function.update a1 j r i • v i = ∑ i ∈ s, a1 i • v i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
          rw [this, he1, hrz]; abel
      · push Not at hr
        refine ⟨fun i => if i = j then 0 else a1 i + (-r) * a0 i, ?_, (-r) • h0 + z,
          Submodule.add_mem _ (Submodule.smul_mem _ _ hh0) hz, ?_⟩
        · intro i
          dsimp only
          split_ifs
          · exact le_rfl
          · exact add_nonneg (ha1 i) (mul_nonneg (by linarith) (ha0 i))
        · rw [Finset.sum_insert hj]
          simp only [if_true]
          have : ∑ i ∈ s, (if i = j then (0:ℝ) else a1 i + (-r) * a0 i) • v i
              = ∑ i ∈ s, a1 i • v i + (-r) • ∑ i ∈ s, a0 i • v i := by
            rw [Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [if_neg (ne_of_mem_of_not_mem hi hj), add_smul, mul_smul]
          rw [this]
          have e2 : ∑ i ∈ s, a0 i • v i = -v j - h0 := by rw [he0]; abel
          rw [e2, he1, hrz]
          simp only [zero_smul, zero_add, smul_add, smul_sub, smul_neg, neg_smul]
          abel

theorem main {m n : ℕ} (N : ChoiceNetwork m n) (T : Finset (Fin n)) :
    IsEfficient N T ↔
      ∃ π : Fin m → ℝ, 0 ≤ π ∧
        ∀ S : Finset (Fin n),
          revenue N S - dotProduct π (consumption N S) ≤
            revenue N T - dotProduct π (consumption N T) := by
  constructor
  · intro hEff
    classical
    let v : Finset (Fin n) ⊕ Fin m → (Fin m → ℝ) × ℝ :=
      Sum.elim (fun S => (consumption N S - consumption N T, revenue N S - revenue N T))
        (fun i => (Pi.single i 1, 0))
    let C : Set ((Fin m → ℝ) × ℝ) := {x | ∃ a : Finset (Fin n) ⊕ Fin m → ℝ, (∀ i, 0 ≤ a i) ∧
      ∃ h ∈ Submodule.span ℝ (∅ : Set ((Fin m → ℝ) × ℝ)),
        x = ∑ i ∈ Finset.univ, a i • v i + h}
    have hCc : IsClosed C := cone_closed v Finset.univ ∅
    have hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C := by
      rintro x ⟨a, ha, h, hh, rfl⟩ y ⟨b, hb, k, hk, rfl⟩
      refine ⟨a + b, fun i => add_nonneg (ha i) (hb i), h + k, Submodule.add_mem _ hh hk, ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
    have hsm : ∀ x ∈ C, ∀ r : ℝ, 0 ≤ r → r • x ∈ C := by
      rintro x ⟨a, ha, h, hh, rfl⟩ r hr
      refine ⟨fun i => r * a i, fun i => mul_nonneg hr (ha i), r • h,
        Submodule.smul_mem _ _ hh, ?_⟩
      rw [smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul]
    have hconv : Convex ℝ C := by
      intro x hx y hy p q hp hq _
      exact hadd _ (hsm _ hx _ hp) _ (hsm _ hy _ hq)
    have hv : ∀ i, v i ∈ C := by
      intro i
      refine ⟨Pi.single i 1, fun j => ?_, 0, Submodule.zero_mem _, ?_⟩
      · by_cases h : j = i
        · subst h; simp
        · simp [h]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_apply, hj]
        · simp
    have h0C : (0 : (Fin m → ℝ) × ℝ) ∈ C :=
      ⟨0, fun _ => le_rfl, 0, Submodule.zero_mem _, by simp⟩
    have hx0 : ((0 : Fin m → ℝ), (1 : ℝ)) ∉ C := by
      rintro ⟨a, ha, h, hh, he⟩
      have hh0 : h = 0 := by simpa using hh
      subst hh0
      rw [Fintype.sum_sum_type] at he
      have hfst := congrArg Prod.fst he
      have hsnd := congrArg Prod.snd he
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
        Prod.smul_snd, v, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, add_zero] at hfst hsnd
      set t : ℝ := ∑ S, a (Sum.inl S) with ht
      have ht0 : 0 ≤ t := Finset.sum_nonneg (fun S _ => ha _)
      have htpos : 0 < t := by
        rcases ht0.lt_or_eq with h | h
        · exact h
        · exfalso
          have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => ha (Sum.inl S))).1 h.symm
          have : ∑ S, a (Sum.inl S) * (revenue N S - revenue N T) = 0 :=
            Finset.sum_eq_zero (fun S hS => by rw [hz S hS]; simp)
          rw [this] at hsnd
          norm_num at hsnd
      have hR : ∑ S, a (Sum.inl S) * revenue N S = 1 + t * revenue N T := by
        have : ∑ S, a (Sum.inl S) * (revenue N S - revenue N T) =
            ∑ S, a (Sum.inl S) * revenue N S - t * revenue N T := by
          rw [ht, Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun S _ => by ring
        linarith
      apply hEff
      refine ⟨fun S => a (Sum.inl S) / t, fun S => div_nonneg (ha _) ht0, ?_, ?_, ?_⟩
      · rw [← Finset.sum_div, ← ht]; exact div_self htpos.ne'
      · have : ∑ S, a (Sum.inl S) / t * revenue N S = (1 + t * revenue N T) / t := by
          rw [← hR, Finset.sum_div]
          exact Finset.sum_congr rfl fun S _ => by ring
        rw [this, add_div, mul_div_cancel_left₀ _ htpos.ne']
        have : 0 < 1 / t := by positivity
        linarith [one_div t]
      · intro i
        have hi := congrFun hfst i
        try simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi
        have hbi : 0 ≤ a (Sum.inr i) := ha _
        have e1 : ∑ S, a (Sum.inl S) * consumption N S i =
            t * consumption N T i - a (Sum.inr i) := by
          have : ∑ S, a (Sum.inl S) * (consumption N S i - consumption N T i) =
            ∑ S, a (Sum.inl S) * consumption N S i - t * consumption N T i := by
            rw [ht, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun S _ => by ring
          simp [Pi.single_apply] at hi
          linarith
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have : ∑ S, a (Sum.inl S) / t * consumption N S i =
            (t * consumption N T i - a (Sum.inr i)) / t := by
          rw [← e1, Finset.sum_div]
          exact Finset.sum_congr rfl fun S _ => by ring
        rw [this, div_le_iff₀ htpos]
        nlinarith
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point hconv hCc hx0
    have hu0 : 0 < u := by simpa using hf 0 h0C
    have hfle : ∀ x ∈ C, f x ≤ 0 := by
      intro x hx
      by_contra hpos
      push Not at hpos
      have := hf _ (hsm x hx (u / f x) (by positivity))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
      exact lt_irrefl _ this
    set lam : ℝ := f ((0 : Fin m → ℝ), (1 : ℝ)) with hlam
    have hlampos : 0 < lam := hu0.trans hu
    set g : Fin m → ℝ := fun i => f ((Pi.single i 1 : Fin m → ℝ), (0 : ℝ)) with hg
    have hdec : ∀ (q : Fin m → ℝ) (r : ℝ), f (q, r) = ∑ i, q i * g i + r * lam := by
      intro q r
      have : (q, r) = ∑ i, q i • ((Pi.single i 1 : Fin m → ℝ), (0 : ℝ)) +
          r • ((0 : Fin m → ℝ), (1 : ℝ)) := by
        ext i
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      rw [this, map_add, map_sum, map_smul]
      simp only [map_smul, smul_eq_mul, hg, hlam]
    have hgle : ∀ i, g i ≤ 0 := fun i => hfle _ (hv (Sum.inr i))
    refine ⟨fun i => -g i / lam, fun i => div_nonneg (neg_nonneg.2 (hgle i)) hlampos.le, ?_⟩
    intro S
    have h1 := hfle _ (hv (Sum.inl S))
    simp only [v, Sum.elim_inl] at h1
    rw [hdec] at h1
    simp only [dotProduct, Pi.sub_apply] at h1 ⊢
    have e : ∑ i, (-g i / lam) * consumption N S i - ∑ i, (-g i / lam) * consumption N T i
        = (-(∑ i, (consumption N S i - consumption N T i) * g i)) / lam := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have : (revenue N S - revenue N T) ≤
        (-(∑ i, (consumption N S i - consumption N T i) * g i)) / lam := by
      rw [le_div_iff₀ hlampos]; linarith
    linarith
  · rintro ⟨π, hπ, hmax⟩ ⟨α, hα0, hα1, hrev, hcons⟩
    have h1 : ∀ S, α S * revenue N S ≤
        α S * (revenue N T - dotProduct π (consumption N T) + dotProduct π (consumption N S)) := by
      intro S
      exact mul_le_mul_of_nonneg_left (by linarith [hmax S]) (hα0 S)
    have h2 := Finset.sum_le_sum (fun S (_ : S ∈ Finset.univ) => h1 S)
    have h3 : ∑ S, α S * (revenue N T - dotProduct π (consumption N T) +
        dotProduct π (consumption N S)) =
        revenue N T - dotProduct π (consumption N T) +
          dotProduct π (∑ S, α S • consumption N S) := by
      rw [dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hα1, one_mul]
    have h4 : dotProduct π (∑ S, α S • consumption N S) ≤ dotProduct π (consumption N T) :=
      dotProduct_le_dotProduct_of_nonneg_left hcons hπ
    linarith

end ChoiceCDLP.Efficient

theorem solution {m n : ℕ} (N : ChoiceCDLP.Efficient.ChoiceNetwork m n) (T : Finset (Fin n)) :
    ChoiceCDLP.Efficient.IsEfficient N T ↔
      ∃ π : Fin m → ℝ, 0 ≤ π ∧
        ∀ S : Finset (Fin n),
          ChoiceCDLP.Efficient.revenue N S - dotProduct π (ChoiceCDLP.Efficient.consumption N S) ≤
            ChoiceCDLP.Efficient.revenue N T - dotProduct π (ChoiceCDLP.Efficient.consumption N T) :=
  ChoiceCDLP.Efficient.main N T
