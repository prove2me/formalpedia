-- Prove2me | solution 1 for GirthBethe.Sharp.edge_information_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:43:41.11375+00:00
-- url     : https://prove2.me/submissions/3fc15ce2-9b3c-4e28-980d-7736f86e6a8f

import Mathlib
import Definitions.hex_93.hex_6b.Def_GirthBethe_Sharp_MatchingLaw
import Theorems.hex_f8.hex_f6.Thm_GirthBethe_Sharp_j_vertex_identities
import Theorems.hex_36.hex_b3.Thm_GirthBethe_Sharp_local_bethe_nonnegative_concave
import Theorems.hex_4a.hex_a5.Thm_GirthBethe_Sharp_localFun_embedding_invariant

open Finset GirthBethe.Sharp

namespace GBx_INF1L

section MZ
variable {L R : Type*} [DecidableEq R]
theorem matchZ_iff {E : Finset (L × R)} (v : L ⊕ R) (e : IncEdge E v) (σ : PerfMatching E) :
    matchZ v σ = e ↔ edgeInd e.1 σ = true := by
  rcases e with ⟨⟨⟨a, b⟩, he⟩, hinc⟩
  cases v with
  | inl u =>
    simp only [Inc] at hinc
    subst hinc
    simp only [matchZ, edgeInd, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg (fun x : IncEdge E (Sum.inl a) => x.1.1.2) h
      simpa using this
    · intro h
      apply Subtype.ext; apply Subtype.ext
      simp [h]
  | inr w =>
    simp only [Inc] at hinc
    subst hinc
    simp only [matchZ, edgeInd, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg (fun x : IncEdge E (Sum.inr b) => x.1.1.1) h
      simp only at this
      rw [← this]; simp
    · intro h
      apply Subtype.ext; apply Subtype.ext
      simp only [Prod.mk.injEq, and_true]
      rw [← h]; simp


theorem law_bridge [Fintype L] [Fintype R] [DecidableEq L] {E : Finset (L × R)}
    (μ : PerfMatching E → ℝ) (v : L ⊕ R) :
    law μ (matchZ v) = localVec (edgeMarg μ) v := by
  funext e
  simp only [law, localVec, edgeMarg]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have := matchZ_iff v e σ
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem condLaw_bridge [Fintype L] [Fintype R] [DecidableEq L] {E : Finset (L × R)}
    (μ : PerfMatching E → ℝ) (v : L ⊕ R) (u : L) (w : R) :
    condLaw μ (matchZ v) (matchX u) w = localVec (condMarg μ u w) v := by
  funext e
  simp only [condLaw, localVec, condMarg]
  split_ifs with h
  · rw [law_bridge]; rfl
  · dsimp only
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have := matchZ_iff v e σ
    split_ifs <;> first | rfl | (exfalso; tauto)

end MZ


open scoped Classical

lemma sfc {α : Type*} {s : Finset α} {p q : α → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (H : ∀ x, p x ↔ q x) (f : α → ℝ) :
    @Finset.sum _ _ _ (@Finset.filter _ p dp s) f = @Finset.sum _ _ _ (@Finset.filter _ q dq s) f := by
  rw [sum_filter, sum_filter]; refine sum_congr rfl fun x _ => ?_
  by_cases h : p x
  · rw [if_pos h, if_pos ((H x).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((H x).2 h'))]

noncomputable def joint2 {Ω α β : Type*} [Fintype Ω] (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β)
    (a : α) (y : β) : ℝ :=
  ∑ ω with U ω = a ∧ Y ω = y, P ω

lemma joint2_comm {Ω α β : Type*} [Fintype Ω] (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β)
    (a : α) (y : β) : joint2 P U Y a y = joint2 P Y U y a := by
  unfold joint2; exact sfc (fun _ => and_comm) _

lemma condLaw_eq {Ω α β : Type*} [Fintype Ω] (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β)
    (y : β) (a : α) (h : law P Y y ≠ 0) : condLaw P U Y y a = joint2 P U Y a y / law P Y y := by
  unfold condLaw; rw [if_neg h]; rfl

variable {Ω β : Type*} [Fintype Ω] [Fintype β]

noncomputable def joint (μ : Ω → ℝ) (X : Ω → β) (B : Ω → Bool) (b0 : Bool) (w : β) : ℝ :=
  joint2 μ X B w b0

lemma joint_nonneg (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → β) (B : Ω → Bool) (b0 : Bool)
    (w : β) : 0 ≤ joint μ X B b0 w := by unfold joint joint2; exact sum_nonneg (fun ω _ => hμ ω)

lemma joint_le (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → β) (B : Ω → Bool) (b0 : Bool)
    (w : β) : joint μ X B b0 w ≤ law μ X w := by
  unfold joint joint2 law
  rw [sum_filter, sum_filter]
  refine sum_le_sum fun ω _ => ?_
  by_cases h1 : X ω = w
  · by_cases h2 : B ω = b0
    · rw [if_pos ⟨h1, h2⟩, if_pos h1]
    · rw [if_neg (fun h => h2 h.2), if_pos h1]; exact hμ ω
  · rw [if_neg (fun h => h1 h.1), if_neg h1]

lemma joint_add (μ : Ω → ℝ) (X : Ω → β) (B : Ω → Bool) (w : β) :
    joint μ X B true w + joint μ X B false w = law μ X w := by
  unfold joint joint2 law
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h1 : X ω = w
  · cases hb : B ω <;> simp [h1]
  · simp [h1]

lemma sum_joint (μ : Ω → ℝ) (X : Ω → β) (B : Ω → Bool) (b0 : Bool) :
    ∑ w, joint μ X B b0 w = law μ B b0 := by
  unfold joint joint2 law
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hb : B ω = b0
  · simp [hb]
  · simp [hb]

lemma sum_law (μ : Ω → ℝ) (X : Ω → β) : ∑ w, law μ X w = ∑ ω, μ ω := by
  unfold law
  simp only [sum_filter]
  rw [sum_comm]
  simp

lemma law_bool (μ : Ω → ℝ) (B : Ω → Bool) : law μ B true + law μ B false = ∑ ω, μ ω := by
  rw [← sum_law μ B]
  simp

lemma gibbs_term (s P : ℝ) (hs : 0 ≤ s) (hP : 0 ≤ P) (h : 0 < s → 0 < P) :
    s - P ≤ s * Real.log (s / P) := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0; simp; linarith
  · have hP' := h hpos
    have h1 := Real.log_le_sub_one_of_pos (div_pos hP' hpos)
    rw [Real.log_div hP'.ne' hpos.ne'] at h1
    rw [Real.log_div hpos.ne' hP'.ne']
    have h2 : s * (P / s) = P := by field_simp
    nlinarith

lemma kl_bayes (μ : Ω → ℝ) (hμ : μ ∈ stdSimplex ℝ Ω) (X : Ω → β) (B : Ω → Bool) (b0 : Bool) :
    (if law μ B b0 = 0 then 0 else law μ B b0 * (klDiv (condLaw μ X B b0) (law μ X)).toReal) =
      Real.negMulLog (law μ B b0) +
        ∑ w, joint μ X B b0 w * Real.log (joint μ X B b0 w / law μ X w) := by
  have hnn : ∀ ω, 0 ≤ μ ω := hμ.1
  have hJ0 := joint_nonneg μ hnn X B b0
  have hJP := joint_le μ hnn X B b0
  have hsumJ := sum_joint μ X B b0
  have hsumP : ∑ w, law μ X w = 1 := (sum_law μ X).trans hμ.2
  split_ifs with hc
  · have h0 : ∀ w, joint μ X B b0 w = 0 := fun w =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hJ0 w)).1 (hsumJ.trans hc) w (mem_univ _)
    simp [h0, hc]
  · set c := law μ B b0 with hcdef
    have hcpos : 0 < c := lt_of_le_of_ne (hsumJ ▸ sum_nonneg fun w _ => hJ0 w) (Ne.symm hc)
    have hcond : condLaw μ X B b0 = fun w => joint μ X B b0 w / c := by
      funext w; rw [condLaw_eq _ _ _ _ _ hc]; rfl
    set S : β → ℝ := fun w => joint μ X B b0 w / c with hS
    have hSpos : ∀ w, 0 < S w → 0 < law μ X w := fun w h => by
      have : 0 < joint μ X B b0 w := by
        rcases (hJ0 w).eq_or_lt with h' | h'
        · simp [hS, ← h'] at h
        · exact h'
      exact lt_of_lt_of_le this (hJP w)
    have hgibbs : 0 ≤ ∑ w, S w * Real.log (S w / law μ X w) := by
      have hsumS : ∑ w, S w = 1 := by
        simp only [hS, ← sum_div, hsumJ]; exact div_self hc
      have := sum_le_sum fun w (_ : w ∈ univ) =>
        gibbs_term (S w) (law μ X w) (div_nonneg (hJ0 w) hcpos.le)
          (le_trans (hJ0 w) (hJP w)) (hSpos w)
      rw [sum_sub_distrib, hsumS, hsumP, sub_self] at this
      exact this
    have hkl : (klDiv S (law μ X)).toReal = ∑ w, S w * Real.log (S w / law μ X w) := by
      unfold klDiv RobustKellyTV.kl
      rw [if_neg]
      · rw [EReal.toReal_coe_ennreal, ENNReal.toReal_ofReal]
        · exact Equiv.sum_comp (Fintype.equivFin β).symm (fun w => S w * Real.log (S w / law μ X w))
        · rw [Equiv.sum_comp (Fintype.equivFin β).symm (fun w => S w * Real.log (S w / law μ X w))]
          exact hgibbs
      · rintro ⟨i, hi1, hi2⟩
        have := hSpos _ hi1
        simp only at hi2
        linarith
    rw [hcond, hkl, mul_sum]
    have hterm : ∀ w, c * (S w * Real.log (S w / law μ X w)) =
        joint μ X B b0 w * Real.log (joint μ X B b0 w / law μ X w) -
          joint μ X B b0 w * Real.log c := by
      intro w
      rcases (hJ0 w).eq_or_lt with h' | h'
      · simp [hS, ← h']
      · have hP := lt_of_lt_of_le h' (hJP w)
        simp only [hS]
        rw [show joint μ X B b0 w / c / law μ X w = (joint μ X B b0 w / law μ X w) / c by
          rw [div_div, div_div, mul_comm]]
        rw [Real.log_div (div_pos h' hP).ne' hcpos.ne']
        field_simp
    rw [sum_congr rfl (fun w _ => hterm w), sum_sub_distrib, ← sum_mul, hsumJ, Real.negMulLog]
    ring


lemma sum_joint2 {α : Type*} [Fintype α] {β' : Type*} (P : Ω → ℝ) (U : Ω → α) (Y : Ω → β')
    (y : β') : ∑ a, joint2 P U Y a y = law P Y y := by
  unfold joint2 law
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hb : Y ω = y
  · simp [hb]
  · simp [hb]

lemma xlogdiv {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · rw [Real.log_div h.ne' (lt_of_lt_of_le h hxy).ne']; ring

lemma logsum {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hab : ∀ i ∈ s, a i ≤ b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  set A := ∑ i ∈ s, a i with hAdef
  set B := ∑ i ∈ s, b i with hBdef
  have hA0 : 0 ≤ A := sum_nonneg ha
  have hAB : A ≤ B := sum_le_sum hab
  have hb0 : ∀ i ∈ s, 0 ≤ b i := fun i hi => le_trans (ha i hi) (hab i hi)
  rcases hA0.eq_or_lt with hA | hA
  · have h0 : ∀ i ∈ s, a i = 0 := (sum_eq_zero_iff_of_nonneg ha).1 hA.symm
    rw [← hA, zero_mul]
    rw [sum_eq_zero (fun i hi => by rw [h0 i hi, zero_mul])]
  · have hB : 0 < B := lt_of_lt_of_le hA hAB
    have key : ∀ i ∈ s, a i - b i * (A / B) ≤ a i * Real.log (a i / b i) - a i * Real.log (A / B) := by
      intro i hi
      rcases (ha i hi).eq_or_lt with h0 | hpos
      · rw [← h0]; simp only [zero_sub, zero_mul, sub_zero]
        have := mul_nonneg (hb0 i hi) (div_nonneg hA0 hB.le); linarith
      · have hbi : 0 < b i := lt_of_lt_of_le hpos (hab i hi)
        have ht : 0 < b i * (A / B) := mul_pos hbi (div_pos hA hB)
        have hg := gibbs_term (a i) (b i * (A / B)) hpos.le ht.le (fun _ => ht)
        have e1 : Real.log (a i / (b i * (A / B))) =
            Real.log (a i / b i) - Real.log (A / B) := by
          rw [Real.log_div hpos.ne' ht.ne', Real.log_mul hbi.ne' (div_pos hA hB).ne',
            Real.log_div hpos.ne' hbi.ne']; ring
        rw [e1] at hg; linarith
    have hsum := sum_le_sum key
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← hAdef, ← hBdef,
      mul_div_cancel₀ _ hB.ne', sub_self] at hsum
    linarith

lemma part2_abs {F W : Type*} [Fintype W] (s : Finset F) (a : F → W → ℝ) (P : W → ℝ)
    (ha : ∀ f ∈ s, ∀ w, 0 ≤ a f w) (hP : ∀ w, ∑ f ∈ s, a f w ≤ P w) :
    Real.negMulLog (∑ f ∈ s, ∑ w, a f w) +
        ∑ w, (∑ f ∈ s, a f w) * Real.log ((∑ f ∈ s, a f w) / P w) ≤
      ∑ f ∈ s, (Real.negMulLog (∑ w, a f w) + ∑ w, a f w * Real.log (a f w / P w)) := by
  set A : W → ℝ := fun w => ∑ f ∈ s, a f w with hAdef
  set c : F → ℝ := fun f => ∑ w, a f w with hcdef
  have hA0 : ∀ w, 0 ≤ A w := fun w => sum_nonneg fun f hf => ha f hf w
  have haA : ∀ f ∈ s, ∀ w, a f w ≤ A w := fun f hf w =>
    single_le_sum (f := fun f => a f w) (fun g hg => ha g hg w) hf
  have hac : ∀ f ∈ s, ∀ w, a f w ≤ c f := fun f hf w =>
    single_le_sum (f := fun w => a f w) (fun w _ => ha f hf w) (mem_univ w)
  have hC : ∑ f ∈ s, c f = ∑ w, A w := by simp only [hcdef, hAdef]; rw [sum_comm]
  have hAC : ∀ w, A w ≤ ∑ f ∈ s, c f := fun w => by
    rw [hC]; exact single_le_sum (f := A) (fun w _ => hA0 w) (mem_univ w)
  -- rewrite logs
  have hL : ∑ w, A w * Real.log (A w / P w) =
      ∑ w, A w * Real.log (A w) - ∑ w, A w * Real.log (P w) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun w _ => xlogdiv (hA0 w) (hP w)
  have hR : ∀ f ∈ s, ∑ w, a f w * Real.log (a f w / P w) =
      ∑ w, a f w * Real.log (a f w) - ∑ w, a f w * Real.log (P w) := fun f hf => by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun w _ => xlogdiv (ha f hf w) (le_trans (haA f hf w) (hP w))
  have hlogP : ∑ w, A w * Real.log (P w) = ∑ f ∈ s, ∑ w, a f w * Real.log (P w) := by
    simp only [hAdef, sum_mul]; rw [sum_comm]
  -- main per-w inequality
  have hmain : ∀ w, A w * Real.log (A w) - A w * Real.log (∑ f ∈ s, c f) ≤
      ∑ f ∈ s, (a f w * Real.log (a f w) - a f w * Real.log (c f)) := fun w => by
    rw [← xlogdiv (hA0 w) (hAC w)]
    rw [← sum_congr rfl fun f hf => xlogdiv (ha f hf w) (hac f hf w)]
    exact logsum s (fun f => a f w) c (fun f hf => ha f hf w) (fun f hf => hac f hf w)
  have hm := sum_le_sum fun w (_ : w ∈ univ) => hmain w
  have p1 : ∑ w ∈ univ, (A w * Real.log (A w) - A w * Real.log (∑ f ∈ s, c f)) =
      ∑ w, A w * Real.log (A w) - (∑ f ∈ s, c f) * Real.log (∑ f ∈ s, c f) := by
    rw [sum_sub_distrib, ← sum_mul, ← hC]
  have p2 : ∑ w ∈ univ, ∑ f ∈ s, (a f w * Real.log (a f w) - a f w * Real.log (c f)) =
      ∑ w, ∑ f ∈ s, a f w * Real.log (a f w) - ∑ f ∈ s, c f * Real.log (c f) := by
    simp only [sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [← sum_mul]
  rw [p1, p2] at hm
  change Real.negMulLog (∑ f ∈ s, c f) + ∑ w, A w * Real.log (A w / P w) ≤
    ∑ f ∈ s, (Real.negMulLog (c f) + ∑ w, a f w * Real.log (a f w / P w))
  rw [hL, sum_add_distrib, sum_congr rfl hR, sum_sub_distrib, ← hlogP]
  simp only [Real.negMulLog, neg_mul, sum_neg_distrib]
  have : ∑ f ∈ s, ∑ w, a f w * Real.log (a f w) = ∑ w, ∑ f ∈ s, a f w * Real.log (a f w) := sum_comm
  linarith

end GBx_INF1L

open GBx_INF1L in
open scoped Classical in
theorem solution {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R))
    (μ : PerfMatching E → ℝ) (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) (star : L) (v : L ⊕ R) :
    jMinusV μ star v ≤ jPlusV μ star v ∧
      ∀ e : Edge E, Inc v e.1 →
        jMinus μ star e ≤ ∑ f with Inc v f.1 ∧ f ≠ e, jPlus μ star f := by
  have hnn : ∀ σ, 0 ≤ μ σ := hμ.1
  have hbool : ∀ e : Edge E, law μ (edgeInd e) false = 1 - edgeMarg μ e := fun e => by
    have := law_bool μ (edgeInd e); rw [hμ.2] at this
    simp only [edgeMarg]; linarith
  have hPsum : ∑ w, law μ (matchX star) w = 1 := (sum_law μ _).trans hμ.2
  have hP0 : ∀ w, 0 ≤ law μ (matchX star) w := fun w => sum_nonneg fun σ _ => hnn σ
  -- P_w * condMarg = joint
  have hPc : ∀ (e : Edge E) (w : R), law μ (matchX star) w * condMarg μ star w e =
      joint μ (matchX star) (edgeInd e) true w := by
    intro e w
    by_cases hP : law μ (matchX star) w = 0
    · have h1 := joint_le μ hnn (matchX star) (edgeInd e) true w
      have h2 := joint_nonneg μ hnn (matchX star) (edgeInd e) true w
      rw [hP] at h1 ⊢; rw [zero_mul]; linarith
    · simp only [condMarg]
      rw [condLaw_eq _ _ _ _ _ hP, joint2_comm]
      change law μ (matchX star) w * (joint μ (matchX star) (edgeInd e) true w /
        law μ (matchX star) w) = _
      field_simp
  constructor
  · -- Part 1: Jensen
    obtain ⟨hjp, hjm⟩ := j_vertex_identities E μ hμ star v
    have hpv : localVec (edgeMarg μ) v ∈ stdSimplex ℝ (IncEdge E v) := by
      rw [← law_bridge]
      exact ⟨fun e => sum_nonneg fun σ _ => hnn σ, (sum_law μ _).trans hμ.2⟩
    have hqv : ∀ w, localVec (condMarg μ star w) v ∈ stdSimplex ℝ (IncEdge E v) := by
      intro w
      rw [← condLaw_bridge]
      by_cases hP : law μ (matchX star) w = 0
      · have : condLaw μ (matchZ v) (matchX star) w = law μ (matchZ v) := by
          unfold condLaw; rw [if_pos hP]
        rw [this]
        exact ⟨fun e => sum_nonneg fun σ _ => hnn σ, (sum_law μ _).trans hμ.2⟩
      · refine ⟨fun e => ?_, ?_⟩
        · rw [condLaw_eq _ _ _ _ _ hP]
          exact div_nonneg (sum_nonneg fun σ _ => hnn σ) (hP0 w)
        · simp only [condLaw_eq _ _ _ _ _ hP]
          rw [← sum_div, sum_joint2, div_self hP]
    set eqv := Fintype.equivFin (IncEdge E v) with heqv
    set d := Fintype.card (IncEdge E v) with hd
    have hd1 : 1 ≤ d := by
      rcases isEmpty_or_nonempty (IncEdge E v) with h | h
      · exfalso; have := hpv.2; simp at this
      · exact Fintype.card_pos
    have hlb : ∀ q : IncEdge E v → ℝ, localBethe (q ∘ eqv.symm) = localBethe q := fun q => by
      have := (localFun_embedding_invariant eqv.symm.toEmbedding q
        (fun x hx => absurd ⟨eqv x, by simp⟩ hx)).2.2.1
      simpa using this
    have hconc := (local_bethe_nonnegative_concave d hd1).2
    have hmem : ∀ w ∈ (univ : Finset R),
        localVec (condMarg μ star w) v ∘ eqv.symm ∈ stdSimplex ℝ (Fin d) := by
      intro w _
      refine ⟨fun i => (hqv w).1 _, ?_⟩
      rw [← (hqv w).2]
      exact Equiv.sum_comp eqv.symm (localVec (condMarg μ star w) v)
    have hJ := hconc.le_map_sum (t := univ) (w := law μ (matchX star))
      (p := fun w => localVec (condMarg μ star w) v ∘ eqv.symm)
      (fun w _ => hP0 w) hPsum hmem
    have hcomb : ∑ w, law μ (matchX star) w • (localVec (condMarg μ star w) v ∘ eqv.symm) =
        localVec (edgeMarg μ) v ∘ eqv.symm := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, localVec]
      rw [sum_congr rfl fun w _ => hPc _ w]
      exact sum_joint μ (matchX star) _ true
    rw [hcomb, hlb] at hJ
    simp only [hlb, smul_eq_mul] at hJ
    have hsplitS : ∑ w, law μ (matchX star) w * localBethe (localVec (condMarg μ star w) v) =
        ∑ w, law μ (matchX star) w * shannon (localVec (condMarg μ star w) v) -
          ∑ w, law μ (matchX star) w * compEntropy (localVec (condMarg μ star w) v) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      rw [localBethe, mul_sub]
    rw [hsplitS, localBethe] at hJ
    rw [hjp, hjm]
    linarith
  · -- Part 2
    intro e he
    set a : Edge E → R → ℝ := fun f w => joint μ (matchX star) (edgeInd f) true w with hadef
    have hsplit : ∀ w, joint μ (matchX star) (edgeInd e) false w =
        ∑ f with Inc v f.1 ∧ f ≠ e, a f w := by
      intro w
      have key : ∀ σ : PerfMatching E, ∀ f : Edge E, Inc v f.1 → edgeInd f σ = true →
          (matchZ v σ).1 = f := fun σ f hf h => by
        have := (matchZ_iff v ⟨f, hf⟩ σ).2 h
        rw [this]
      have hz : ∀ σ : PerfMatching E, edgeInd (matchZ v σ).1 σ = true := fun σ =>
        (matchZ_iff v (matchZ v σ) σ).1 rfl
      have hite : ∀ (c : Prop) [Decidable c] (g : PerfMatching E → ℝ),
          (if c then ∑ σ, g σ else 0) = ∑ σ, if c then g σ else 0 := by
        intro c _ g; split_ifs <;> simp
      simp only [hadef, joint, joint2]
      simp only [sum_filter]
      simp only [hite]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_filter]
      by_cases hX : matchX star σ = w
      · simp only [hX, true_and]
        by_cases hze : (matchZ v σ).1 = e
        · have h1 : edgeInd e σ = true := hze ▸ hz σ
          rw [if_neg (by rw [h1]; decide)]
          refine (sum_eq_zero fun f hf => ?_).symm
          rw [mem_filter] at hf
          rw [if_neg]
          intro h
          exact hf.2.2 ((key σ f hf.2.1 h).symm.trans hze)
        · have h1 : edgeInd e σ = false := by
            cases h : edgeInd e σ
            · rfl
            · exact absurd (key σ e he h) hze
          rw [if_pos h1]
          have hmem : (matchZ v σ).1 ∈ (univ.filter fun f : Edge E => Inc v f.1 ∧ f ≠ e) := by
            rw [mem_filter]; exact ⟨mem_univ _, (matchZ v σ).2, hze⟩
          rw [sum_eq_single_of_mem _ hmem]
          · rw [if_pos (hz σ)]
          · intro f hf hne
            rw [mem_filter] at hf
            rw [if_neg]
            intro h
            exact hne (key σ f hf.2.1 h).symm
      · simp [hX]
    have hJm : jMinus μ star e = Real.negMulLog (1 - edgeMarg μ e) +
        ∑ w, joint μ (matchX star) (edgeInd e) false w *
          Real.log (joint μ (matchX star) (edgeInd e) false w / law μ (matchX star) w) := by
      have := kl_bayes μ hμ (matchX star) (edgeInd e) false
      rw [hbool e] at this
      rw [← this]
      unfold jMinus
      by_cases h : edgeMarg μ e = 1
      · simp [h]
      · rw [if_neg h, if_neg (sub_ne_zero.mpr (Ne.symm h))]
    have h1m : 1 - edgeMarg μ e = ∑ f with Inc v f.1 ∧ f ≠ e, ∑ w, a f w := by
      rw [← hbool e, ← sum_joint μ (matchX star) (edgeInd e) false, sum_comm]
      exact sum_congr rfl fun w _ => hsplit w
    have hJp : ∀ f : Edge E, jPlus μ star f = Real.negMulLog (∑ w, a f w) +
        ∑ w, a f w * Real.log (a f w / law μ (matchX star) w) := fun f => by
      rw [hadef]; dsimp only
      rw [sum_joint]
      exact kl_bayes μ hμ (matchX star) (edgeInd f) true
    have hL2 : ∑ w, joint μ (matchX star) (edgeInd e) false w *
          Real.log (joint μ (matchX star) (edgeInd e) false w / law μ (matchX star) w) =
        ∑ w, (∑ f with Inc v f.1 ∧ f ≠ e, a f w) *
          Real.log ((∑ f with Inc v f.1 ∧ f ≠ e, a f w) / law μ (matchX star) w) :=
      sum_congr rfl fun w _ => by rw [hsplit w]
    rw [hJm, hL2, h1m, sum_congr rfl fun f _ => hJp f]
    refine part2_abs _ a _ (fun f _ w => joint_nonneg μ hnn _ _ _ w) (fun w => ?_)
    rw [← hsplit w]
    exact joint_le μ hnn _ _ _ w
