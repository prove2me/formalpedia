-- Prove2me | solution 1 for RobustTrust.bo_region_connected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:49:58.734158+00:00
-- url     : https://prove2.me/submissions/f71bd53d-cc74-4780-bcfa-bbddd3baa7de

import Mathlib
import Definitions.hex_4e.hex_f3.Def_RobustTrust_LP
import Theorems.hex_6e.hex_a2.Thm_RobustTrust_remark_2
open MeasureTheory ProbabilityTheory Set
namespace RobustTrust
set_option linter.unusedSectionVars false
variable {Ω : Type} [Fintype Ω]

lemma preconnected_of_fibers {E F : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace F]
    (G : Set (E × F)) (hG : IsCompact G) (hX : IsPreconnected (Prod.fst '' G))
    (hfib : ∀ x ∈ Prod.fst '' G, IsPreconnected {y | (x, y) ∈ G}) : IsPreconnected G := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov ⟨p, hpG, hpt⟩ ⟨p', hpG', hpt'⟩
  have hA : IsClosed (Prod.fst '' (G ∩ t)) :=
    ((hG.inter_right ht).image continuous_fst).isClosed
  have hB : IsClosed (Prod.fst '' (G ∩ t')) :=
    ((hG.inter_right ht').image continuous_fst).isClosed
  obtain ⟨x, hxX, hxA, hxB⟩ := isPreconnected_closed_iff.1 hX _ _ hA hB
    (by rintro _ ⟨q, hq, rfl⟩
        rcases hcov hq with h | h
        · exact Or.inl ⟨q, ⟨hq, h⟩, rfl⟩
        · exact Or.inr ⟨q, ⟨hq, h⟩, rfl⟩)
    ⟨p.1, ⟨p, hpG, rfl⟩, ⟨p, ⟨hpG, hpt⟩, rfl⟩⟩ ⟨p'.1, ⟨p', hpG', rfl⟩, ⟨p', ⟨hpG', hpt'⟩, rfl⟩⟩
  obtain ⟨q, ⟨hqG, hqt⟩, rfl⟩ := hxA
  obtain ⟨q', ⟨hqG', hqt'⟩, hq'⟩ := hxB
  have hmk : Continuous (Prod.mk q.1 : F → E × F) := Continuous.prodMk_right q.1
  obtain ⟨y, hyF, hyt, hyt'⟩ := isPreconnected_closed_iff.1 (hfib q.1 hxX) _ _
    (ht.preimage hmk) (ht'.preimage hmk) (fun y hy => hcov hy)
    ⟨q.2, by simpa using hqG, by simpa using hqt⟩
    ⟨q'.2, by rw [← hq']; simpa using hqG', by rw [← hq']; simpa using hqt'⟩
  exact ⟨(q.1, y), hyF, hyt, hyt'⟩

lemma dot_add_smul (m x y : Ω → ℝ) (a b : ℝ) :
    dot m (a • x + b • y) = a * dot m x + b * dot m y := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ω _; ring

lemma dot_add_smul_left (m m' w : Ω → ℝ) (a b : ℝ) :
    dot (a • m + b • m') w = a * dot m w + b * dot m' w := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ω _; ring

lemma dot_cont : Continuous fun p : (Ω → ℝ) × (Ω → ℝ) => dot p.1 p.2 := by
  unfold dot; fun_prop

lemma dot_lt_of_lt' (μ : Belief Ω) (w v : Ω → ℝ) (h : ∀ ω, w ω < v ω) :
    dot μ.1 w < dot μ.1 v := by
  have hsum : ∑ ω, μ.1 ω = 1 := μ.2.2
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < μ.1 ω := by
    by_contra hc
    push Not at hc
    have : ∑ ω, μ.1 ω ≤ 0 := Finset.sum_nonpos fun ω _ => hc ω
    linarith
  unfold dot
  apply Finset.sum_lt_sum
  · intro ω _; exact mul_le_mul_of_nonneg_left (h ω).le (μ.2.1 ω)
  · exact ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (h ω₀) hω₀⟩

theorem bo_region_connected_proof [Nonempty Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    (C : Set (Ω → ℝ)) (hCW : C ⊆ feasibleProfiles D) (hne : C.Nonempty) (hC : IsCompact C)
    (hconv : Convex ℝ C)
    (hup : ∀ w ∈ C, ∀ v ∈ feasibleProfiles D, (∀ ω, w ω ≤ v ω) → v ∈ C) :
    IsConnected {μ : Belief Ω | ∃ w ∈ C, IsBayesOptimalProfile D μ w} := by
  classical
  set S : Set (Ω → ℝ) := stdSimplex ℝ Ω
  have hS : IsCompact S := isCompact_stdSimplex ℝ Ω
  have hSc : Convex ℝ S := convex_stdSimplex ℝ Ω
  -- first graph: argmax over C
  set G1 : Set ((Ω → ℝ) × (Ω → ℝ)) :=
    {p | p.1 ∈ S ∧ p.2 ∈ C ∧ ∀ w' ∈ C, dot p.1 w' ≤ dot p.1 p.2} with hG1def
  have hG1 : IsCompact G1 := by
    apply (hS.prod hC).of_isClosed_subset
    · have : G1 = (S ×ˢ C) ∩ ⋂ w' ∈ C, {p : (Ω → ℝ) × (Ω → ℝ) | dot p.1 w' ≤ dot p.1 p.2} := by
        ext p; simp [G1, S, and_assoc]
      rw [this]
      refine ((hS.prod hC).isClosed).inter (isClosed_biInter fun w' _ => isClosed_le ?_ ?_)
      · exact dot_cont.comp (continuous_fst.prodMk continuous_const)
      · exact dot_cont
    · intro p hp; exact ⟨hp.1, hp.2.1⟩
  have hG1fst : Prod.fst '' G1 = S := by
    apply subset_antisymm
    · rintro _ ⟨p, hp, rfl⟩; exact hp.1
    · intro m hm
      obtain ⟨w, hwC, hwmax⟩ := hC.exists_isMaxOn hne
        (dot_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      exact ⟨(m, w), ⟨hm, hwC, fun w' hw' => hwmax hw'⟩, rfl⟩
  have hG1c : IsPreconnected G1 := by
    apply preconnected_of_fibers G1 hG1 (by rw [hG1fst]; exact hSc.isPreconnected)
    intro m _
    apply Convex.isPreconnected
    intro y1 hy1 y2 hy2 a b ha hb hab
    refine ⟨hy1.1, hconv hy1.2.1 hy2.2.1 ha hb hab, fun w' hw' => ?_⟩
    show dot m w' ≤ dot m (a • y1 + b • y2)
    rw [dot_add_smul]
    have h1 := mul_le_mul_of_nonneg_left (hy1.2.2 w' hw') ha
    have h2 := mul_le_mul_of_nonneg_left (hy2.2.2 w' hw') hb
    have e : dot m w' = a * dot m w' + b * dot m w' := by rw [← add_mul, hab, one_mul]
    linarith
  set D' := Prod.snd '' G1 with hD'def
  have hD'c : IsPreconnected D' := hG1c.image _ continuous_snd.continuousOn
  have hD'k : IsCompact D' := hG1.image continuous_snd
  -- second graph: Bayes-optimality beliefs
  set G2 : Set ((Ω → ℝ) × (Ω → ℝ)) :=
    {p | p.1 ∈ D' ∧ p.2 ∈ S ∧ ∀ w' ∈ feasibleProfiles D, dot p.2 w' ≤ dot p.2 p.1} with hG2def
  have hG2 : IsCompact G2 := by
    apply (hD'k.prod hS).of_isClosed_subset
    · have : G2 = (D' ×ˢ S) ∩ ⋂ w' ∈ feasibleProfiles D,
          {p : (Ω → ℝ) × (Ω → ℝ) | dot p.2 w' ≤ dot p.2 p.1} := by
        ext p; simp [G2, S, and_assoc]
      rw [this]
      refine ((hD'k.prod hS).isClosed).inter (isClosed_biInter fun w' _ => isClosed_le ?_ ?_)
      · exact dot_cont.comp (continuous_snd.prodMk continuous_const)
      · exact dot_cont.comp (continuous_snd.prodMk continuous_fst)
    · intro p hp; exact ⟨hp.1, hp.2.1⟩
  have hG2fst : Prod.fst '' G2 = D' := by
    apply subset_antisymm
    · rintro _ ⟨p, hp, rfl⟩; exact hp.1
    · rintro w ⟨⟨m, w'⟩, ⟨hmS, hwC, hwmax⟩, rfl⟩
      simp only at hmS hwC hwmax
      have hwW := hCW hwC
      have hnd : ¬ ∃ v ∈ feasibleProfiles D, ∀ ω, w' ω < v ω := by
        rintro ⟨v, hvW, hlt⟩
        have hvC : v ∈ C := hup w' hwC v hvW fun ω => (hlt ω).le
        have := dot_lt_of_lt' ⟨m, hmS⟩ w' v hlt
        linarith [hwmax v hvC]
      obtain ⟨σ, μ, hσw, hbo⟩ := (remark_2 D hD w' hwW).2 hnd
      refine ⟨(w', μ.1), ⟨⟨(m, w'), ⟨hmS, hwC, hwmax⟩, rfl⟩, μ.2, ?_⟩, rfl⟩
      rintro _ ⟨σ', rfl⟩
      have := hbo σ'
      simpa [privPayoff, hσw] using this
  have hG2c : IsPreconnected G2 := by
    apply preconnected_of_fibers G2 hG2 (by rw [hG2fst]; exact hD'c)
    intro w _
    apply Convex.isPreconnected
    intro y1 hy1 y2 hy2 a b ha hb hab
    refine ⟨hy1.1, hSc hy1.2.1 hy2.2.1 ha hb hab, fun w' hw' => ?_⟩
    show dot (a • y1 + b • y2) w' ≤ dot (a • y1 + b • y2) w
    rw [dot_add_smul_left, dot_add_smul_left]
    have h1 := mul_le_mul_of_nonneg_left (hy1.2.2 w' hw') ha
    have h2 := mul_le_mul_of_nonneg_left (hy2.2.2 w' hw') hb
    linarith
  have hR : Subtype.val '' {μ : Belief Ω | ∃ w ∈ C, IsBayesOptimalProfile D μ w} =
      Prod.snd '' G2 := by
    ext x; constructor
    · rintro ⟨μ, ⟨w, hwC, hbo⟩, rfl⟩
      refine ⟨(w, μ.1), ⟨⟨(μ.1, w), ⟨μ.2, hwC, fun w' hw' => hbo.2 w' (hCW hw')⟩, rfl⟩,
        μ.2, hbo.2⟩, rfl⟩
    · rintro ⟨⟨w, x⟩, ⟨hwD, hxS, hbo⟩, rfl⟩
      obtain ⟨⟨m, w''⟩, ⟨_, hwC, _⟩, rfl⟩ := hwD
      exact ⟨⟨x, hxS⟩, ⟨w'', hwC, hCW hwC, hbo⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨m⟩ : Nonempty (Belief Ω) := ⟨⟨fun _ => 1 / Fintype.card Ω, fun _ => by positivity,
      by simp [Finset.card_univ]⟩⟩
    obtain ⟨w, hw⟩ : (D').Nonempty := by
      have : (Prod.fst '' G1).Nonempty := by rw [hG1fst]; exact ⟨m.1, m.2⟩
      obtain ⟨_, ⟨p, hp, rfl⟩⟩ := this
      exact ⟨p.2, p, hp, rfl⟩
    have : (Prod.fst '' G2).Nonempty := by rw [hG2fst]; exact ⟨w, hw⟩
    obtain ⟨_, ⟨p, hp, rfl⟩⟩ := this
    have hx : p.2 ∈ Prod.snd '' G2 := ⟨p, hp, rfl⟩
    rw [← hR] at hx
    obtain ⟨μ, hμ, _⟩ := hx
    exact ⟨μ, hμ⟩
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hR]
    exact hG2c.image _ continuous_snd.continuousOn

end RobustTrust

open RobustTrust in
theorem solution {Ω : Type} [Fintype Ω] [Nonempty Ω] (D : DecisionProblem Ω)
    (hD : D.IsAdmissible) (C : Set (Ω → ℝ)) (hCW : C ⊆ feasibleProfiles D) (hne : C.Nonempty)
    (hC : IsCompact C) (hconv : Convex ℝ C)
    (hup : ∀ w ∈ C, ∀ v ∈ feasibleProfiles D, (∀ ω, w ω ≤ v ω) → v ∈ C) :
    IsConnected {μ : Belief Ω | ∃ w ∈ C, IsBayesOptimalProfile D μ w} :=
  bo_region_connected_proof D hD C hCW hne hC hconv hup
