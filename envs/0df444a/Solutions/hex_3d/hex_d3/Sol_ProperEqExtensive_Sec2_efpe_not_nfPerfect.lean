-- Prove2me | solution 1 for ProperEqExtensive.Sec2.efpe_not_nfPerfect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:33:12.565003+00:00
-- url     : https://prove2.me/submissions/74739528-53c9-4d36-9bd4-eee0a111c172

import Mathlib
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE
import Theorems.hex_d9.hex_2d.Thm_ProperEqExtensive_Sec21_expUtil_eq_U

noncomputable section

namespace ProperEqExtensive.ENP

open ProperEqExtensive

abbrev p1 : TFDP where
  m := 5
  k := 2
  root := 0
  parent := ![0, 1]
  dec := ![none, some 0, some 0, some 1, some 1]
  dec_eq_none_iff := by decide
  actions_nonempty := by decide
  depth := ![0, 1, 1, 2, 2]
  depth_lt := by decide

abbrev p2 : TFDP where
  m := 3
  k := 1
  root := 0
  parent := ![0]
  dec := ![none, some 0, some 0]
  dec_eq_none_iff := by decide
  actions_nonempty := by decide
  depth := ![0, 1, 1]
  depth_lt := by decide

abbrev T : Fin 2 → TFDP
  | 0 => p1
  | 1 => p2

abbrev sq (s1 : Fin 5) (s2 : Fin 3) : ∀ i : Fin 2, Fin (T i).m
  | 0 => s1
  | 1 => s2

abbrev game : EFG where
  n := 2
  T := T
  terms := [⟨![1, 0], sq 3 0⟩, ⟨![1, 1], sq 2 1⟩]

abbrev xstar : game.Profile
  | 0 => ![1, 0, 1, 0, 0]
  | 1 => ![1, 1, 0]

abbrev prof (e : ℝ) : game.Profile
  | 0 => ![1, e, 1 - e, e * (1 - e), e * e]
  | 1 => ![1, 1 - e * e, e * e]

lemma erase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
lemma erase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide

lemma uvec0 (x : game.Profile) : game.uvec 0 x = ![0, 0, x 1 1, x 1 0, 0] := by
  funext σ
  fin_cases σ <;> simp [EFG.uvec, erase0, List.filter, sq]

lemma uvec1 (x : game.Profile) : game.uvec 1 x = ![0, x 0 2, 0] := by
  funext σ
  fin_cases σ <;> simp [EFG.uvec, erase1, List.filter, sq]

section anc
variable (S : TFDP)
lemma anc_step {a b : Fin S.m} {j : Fin S.k} (h : S.dec b = some j) (hp : S.parent j = a) :
    S.Anc a b := Relation.ReflTransGen.single ⟨j, h, hp⟩

lemma anc_depth_le {a b : Fin S.m} (h : S.Anc a b) : S.depth a ≤ S.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (S.depth_lt _ j hj).le

lemma anc_cases {a b : Fin S.m} (h : S.Anc a b) (hne : a ≠ b) :
    ∃ j, S.dec b = some j ∧ S.Anc a (S.parent j) := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact ⟨j', hj', hd⟩

lemma not_anc_depth {a b : Fin S.m} (h : S.depth b < S.depth a) : ¬ S.Anc a b :=
  fun h' => absurd (anc_depth_le S h') (not_le.2 h)

lemma not_anc_eq {a b : Fin S.m} (hne : a ≠ b) (h : S.depth a = S.depth b) : ¬ S.Anc a b := by
  intro h'
  obtain ⟨j, hj, h2⟩ := anc_cases S h' hne
  have := anc_depth_le S h2
  have := S.depth_lt b j hj
  omega

lemma not_anc_up {a b : Fin S.m} {j : Fin S.k} (hd : S.dec b = some j) (hne : a ≠ b)
    (h : ¬ S.Anc a (S.parent j)) : ¬ S.Anc a b := by
  intro h'
  obtain ⟨j', hj', h2⟩ := anc_cases S h' hne
  rw [hd] at hj'; cases hj'
  exact h h2
end anc

open Classical in
lemma sub1 (σ : Fin 5) : Finset.univ.filter (fun τ => p1.Anc σ τ) =
    (![Finset.univ, {1, 3, 4}, {2}, {3}, {4}] : Fin 5 → Finset (Fin 5)) σ := by
  fin_cases σ <;> ext τ <;> fin_cases τ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Fin.isValue, iff_true, iff_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;>
    first
    | (apply iff_of_true; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (apply iff_of_false; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide)))

open Classical in
lemma sub2 (σ : Fin 3) : Finset.univ.filter (fun τ => p2.Anc σ τ) =
    (![Finset.univ, {1}, {2}] : Fin 3 → Finset (Fin 3)) σ := by
  fin_cases σ <;> ext τ <;> fin_cases τ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Fin.isValue, iff_true, iff_false, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] <;>
    first
    | (apply iff_of_true; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (apply iff_of_false; (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide))); decide)
    | (first | exact Relation.ReflTransGen.refl | exact anc_step _ rfl rfl | (refine Relation.ReflTransGen.tail ?_ ⟨_, rfl, rfl⟩; exact anc_step _ rfl rfl) | exact not_anc_depth _ (by decide) | exact not_anc_eq _ (by decide) (by decide) | exact not_anc_up _ rfl (by decide) (not_anc_eq _ (by decide) (by decide)) | exact not_anc_up _ rfl (by decide) (not_anc_depth _ (by decide)))

lemma acts1_0 : p1.acts 0 = {1, 2} := by decide
lemma acts1_1 : p1.acts 1 = {3, 4} := by decide
lemma acts2_0 : p2.acts 0 = {1, 2} := by decide

lemma W1 (u x : Fin 5 → ℝ) (σ : Fin 5) : p1.subVal u x σ =
    (∑ τ ∈ (![Finset.univ, {1, 3, 4}, {2}, {3}, {4}] : Fin 5 → Finset (Fin 5)) σ, u τ * x τ) / x σ := by
  unfold TFDP.subVal; rw [sub1]

lemma W2 (u x : Fin 3 → ℝ) (σ : Fin 3) : p2.subVal u x σ =
    (∑ τ ∈ (![Finset.univ, {1}, {2}] : Fin 3 → Finset (Fin 3)) σ, u τ * x τ) / x σ := by
  unfold TFDP.subVal; rw [sub2]

lemma mem1 (x : Fin 5 → ℝ) (h0 : x 0 = 1) (e0 : x 0 = x 1 + x 2) (e1 : x 1 = x 3 + x 4)
    (hnn : ∀ σ, 0 ≤ x σ) : x ∈ p1.seqPoly := by
  refine ⟨h0, fun j => ?_, hnn⟩
  fin_cases j
  · show x 0 = ∑ σ ∈ p1.acts 0, x σ
    rw [acts1_0, Finset.sum_insert (by decide), Finset.sum_singleton]; exact e0
  · show x 1 = ∑ σ ∈ p1.acts 1, x σ
    rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton]; exact e1

lemma mem2 (x : Fin 3 → ℝ) (h0 : x 0 = 1) (e0 : x 0 = x 1 + x 2)
    (hnn : ∀ σ, 0 ≤ x σ) : x ∈ p2.seqPoly := by
  refine ⟨h0, fun j => ?_, hnn⟩
  fin_cases j
  show x 0 = ∑ σ ∈ p2.acts 0, x σ
  rw [acts2_0, Finset.sum_insert (by decide), Finset.sum_singleton]; exact e0

lemma prof_eps {e : ℝ} (he : 0 < e) (he1 : e ≤ 1 / 2) : game.IsEpsExtPerfectEq e (prof e) := by
  have hp0 : prof e 0 = ![1, e, 1 - e, e * (1 - e), e * e] := rfl
  have hp1 : prof e 1 = ![1, 1 - e * e, e * e] := rfl
  have h1e : 0 < 1 - e := by linarith
  have hee : e * e < e := by nlinarith
  intro i
  fin_cases i
  · show p1.IsAgentPerfectBR (game.uvec 0 (prof e)) e (prof e 0)
    have hu : game.uvec 0 (prof e) = ![0, 0, 1 - e * e, 1, 0] := by
      rw [uvec0, hp1]; funext σ; fin_cases σ <;> simp
    rw [hu, hp0]
    have w1 : p1.subVal ![0, 0, 1 - e * e, 1, 0] ![1, e, 1 - e, e * (1 - e), e * e] 1 = 1 - e := by
      rw [W1]; simp [Finset.sum_insert]; field_simp
    have w2 : p1.subVal ![0, 0, 1 - e * e, 1, 0] ![1, e, 1 - e, e * (1 - e), e * e] 2 = 1 - e * e := by
      rw [W1]; simp; field_simp
    have w3 : p1.subVal ![0, 0, 1 - e * e, 1, 0] ![1, e, 1 - e, e * (1 - e), e * e] 3 = 1 := by
      rw [W1]; simp; exact ⟨he.ne', h1e.ne'⟩
    have w4 : p1.subVal ![0, 0, 1 - e * e, 1, 0] ![1, e, 1 - e, e * (1 - e), e * e] 4 = 0 := by
      rw [W1]; simp
    refine ⟨mem1 _ (by simp) (by simp) (by simp; ring) (fun σ => by
      fin_cases σ <;> simp <;> nlinarith), fun σ => by fin_cases σ <;> simp <;> nlinarith, ?_⟩
    intro j a ha a' ha' hlt
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue] at ha ha'
      rw [acts1_0] at ha ha'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
      · exact absurd hlt (lt_irrefl _)
      · show e ≤ e * 1; linarith
      · rw [w1, w2] at hlt; linarith
      · exact absurd hlt (lt_irrefl _)
    · simp only [Fin.mk_one, Fin.isValue] at ha ha'
      rw [acts1_1] at ha ha'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
      · exact absurd hlt (lt_irrefl _)
      · rw [w3, w4] at hlt; linarith
      · show e * e ≤ e * e; exact le_refl _
      · exact absurd hlt (lt_irrefl _)
  · show p2.IsAgentPerfectBR (game.uvec 1 (prof e)) e (prof e 1)
    have hu : game.uvec 1 (prof e) = ![0, 1 - e, 0] := by
      rw [uvec1, hp0]; funext σ; fin_cases σ <;> simp
    rw [hu, hp1]
    have w1 : p2.subVal ![0, 1 - e, 0] ![1, 1 - e * e, e * e] 1 = 1 - e := by
      have hne : (1:ℝ) - e ^ 2 ≠ 0 := by nlinarith
      have hne' : (1:ℝ) - e * e ≠ 0 := by nlinarith
      rw [W2]; simp; field_simp
    have w2 : p2.subVal ![0, 1 - e, 0] ![1, 1 - e * e, e * e] 2 = 0 := by
      rw [W2]; simp
    refine ⟨mem2 _ (by simp) (by simp) (fun σ => by
      fin_cases σ <;> simp <;> nlinarith), fun σ => by fin_cases σ <;> simp <;> nlinarith, ?_⟩
    intro j a ha a' ha' hlt
    fin_cases j
    simp only [Fin.zero_eta, Fin.isValue] at ha ha'
    rw [acts2_0] at ha ha'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha'
    rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · rw [w1, w2] at hlt; linarith
    · show e * e ≤ e * 1; nlinarith
    · exact absurd hlt (lt_irrefl _)

open Filter Topology in
lemma prof_cont : Continuous (fun e : ℝ => prof e) := by
  refine continuous_pi fun i => continuous_pi fun σ => ?_
  fin_cases i <;> fin_cases σ <;> simp <;> fun_prop

open Filter Topology in
lemma xstar_efpe : game.IsExtPerfectEq xstar := by
  set et : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 1) / 2 with het
  have hpos : ∀ t, 0 < et t := fun t => by simp only [het]; positivity
  have hle : ∀ t, et t ≤ 1 / 2 := by
    intro t
    simp only [het]
    have : 1 / ((t : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have := (Nat.cast_nonneg t : (0:ℝ) ≤ t); linarith
    linarith
  have hlim : Tendsto et atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).div_const (2 : ℝ)
    simpa [het] using this
  have h0 : prof 0 = xstar := by
    funext i σ; fin_cases i <;> fin_cases σ <;> simp
  refine ⟨fun t => prof (et t), et, hpos, hlim, ?_, fun t => prof_eps (hpos t) (hle t)⟩
  have := (prof_cont.tendsto 0).comp hlim
  rw [h0] at this
  exact this

section NF
open Classical NFGame

theorem U_update_eq_ip (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    Γ.U i (Function.update x i y) = ip (Γ.uvec i x) y := by
  unfold EFG.U EFG.uvec ip
  have hp : ∀ t : EFGTerm Γ.n Γ.T, (∏ j, Function.update x i y j (t.seq j)) =
      y (t.seq i) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j) := by
    intro t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hp]
  induction Γ.terms with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih]
    have : ∀ σ : Fin (Γ.T i).m,
        (((if decide (t.seq i = σ) = true then t :: L.filter (fun t => decide (t.seq i = σ))
            else L.filter (fun t => decide (t.seq i = σ))).map
          (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))).sum) * y σ =
        (if t.seq i = σ then (t.pay i : ℝ) * (∏ j ∈ Finset.univ.erase i, x j (t.seq j)) * y σ else 0) +
          ((L.filter (fun t => decide (t.seq i = σ))).map
            (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))).sum * y σ := by
      intro σ
      by_cases h : t.seq i = σ <;> simp [h, add_mul]
    rw [Finset.sum_congr rfl (fun σ _ => this σ), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    ring

theorem dev_eq_ip (Γ : EFG) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ) (i : Fin Γ.n) (a : ↥((Γ.T i).pure)) :
    Γ.toVGame.toNF.devUtil i a π =
      ip (Γ.uvec i (fun j => Γ.toVGame.expect π j)) (a : Fin (Γ.T i).m → ℝ) := by
  rw [← U_update_eq_ip]
  unfold NFGame.devUtil
  rw [Sec21.expUtil_eq_U]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    unfold VGame.expect
    simp only [Function.update_self, pureMixed]
    refine (Fintype.sum_eq_single a (fun b hb => ?_)).trans ?_
    · rw [ite_smul, if_neg (by exact hb), zero_smul]
    · rw [ite_smul, if_pos (by rfl), one_smul]
  · simp only [Function.update_of_ne hj]
    unfold VGame.expect
    simp [hj]

lemma pure_facts (S : TFDP) {s : Fin S.m → ℝ} (hs : s ∈ S.pure) :
    s ∈ S.seqPoly ∧ ∀ σ, s σ = 0 ∨ s σ = 1 := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hs
  refine ⟨(Finset.mem_filter.1 hb).2, fun σ => ?_⟩
  unfold TFDP.toReal
  split <;> simp

lemma vAa_mem : (![1, 1, 0, 1, 0] : Fin 5 → ℝ) ∈ p1.pure := by
  have e : p1.toReal ![true, true, false, true, false] = ![1, 1, 0, 1, 0] := by
    funext σ; fin_cases σ <;> simp [TFDP.toReal]
  refine Finset.mem_image.2 ⟨![true, true, false, true, false], Finset.mem_filter.2
    ⟨Finset.mem_univ _, ?_⟩, e⟩
  rw [e]
  exact mem1 _ (by simp) (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)

lemma vd_mem : (![1, 0, 1] : Fin 3 → ℝ) ∈ p2.pure := by
  have e : p2.toReal ![true, false, true] = ![1, 0, 1] := by
    funext σ; fin_cases σ <;> simp [TFDP.toReal]
  refine Finset.mem_image.2 ⟨![true, false, true], Finset.mem_filter.2
    ⟨Finset.mem_univ _, ?_⟩, e⟩
  rw [e]
  exact mem2 _ (by simp) (by simp) (fun σ => by fin_cases σ <;> simp)

lemma expect_apply (π : ∀ j, ↥(game.toVGame.V j) → ℝ) (i : Fin 2) (σ : Fin (game.T i).m) :
    game.toVGame.expect π i σ = ∑ s : ↥(game.toVGame.V i), π i s * (s : Fin (game.T i).m → ℝ) σ := by
  unfold VGame.expect
  rw [Finset.sum_apply]
  simp [smul_eq_mul]

lemma dev0 (π : ∀ j, ↥(game.toVGame.V j) → ℝ) (a : ↥(game.toVGame.V 0)) :
    game.toVGame.toNF.devUtil 0 a π =
      (a : Fin 5 → ℝ) 2 * game.toVGame.expect π 1 1 + (a : Fin 5 → ℝ) 3 * game.toVGame.expect π 1 0 := by
  have h := dev_eq_ip game π 0 a
  rw [h, uvec0]
  simp [ip, Fin.sum_univ_five]
  ring

open Filter Topology in
lemma not_nf : ¬ ∃ π : ∀ i, ↥(game.toVGame.V i) → ℝ,
    game.toVGame.toNF.IsPerfectEq π ∧ ∀ i, xstar i = game.toVGame.expect π i := by
  rintro ⟨π, ⟨πt, εt, hpos, hε, hπ, hperf⟩, hx⟩
  have hfl2 : ∀ s : ↥(game.toVGame.V 1), (s : Fin 3 → ℝ) 0 = 1 ∧
      (s : Fin 3 → ℝ) 0 = (s : Fin 3 → ℝ) 1 + (s : Fin 3 → ℝ) 2 ∧ ∀ σ, 0 ≤ (s : Fin 3 → ℝ) σ := by
    intro s
    have h := (pure_facts p2 s.2).1
    refine ⟨h.1, ?_, h.2.2⟩
    have := h.2.1 0
    rw [acts2_0, Finset.sum_insert (by decide), Finset.sum_singleton] at this
    exact this
  have hfl1 : ∀ s : ↥(game.toVGame.V 0), (s : Fin 5 → ℝ) 0 = 1 ∧
      (s : Fin 5 → ℝ) 0 = (s : Fin 5 → ℝ) 1 + (s : Fin 5 → ℝ) 2 ∧
      (s : Fin 5 → ℝ) 1 = (s : Fin 5 → ℝ) 3 + (s : Fin 5 → ℝ) 4 ∧ ∀ σ, 0 ≤ (s : Fin 5 → ℝ) σ := by
    intro s
    have h := (pure_facts p1 s.2).1
    refine ⟨h.1, ?_, ?_, h.2.2⟩
    · have := h.2.1 0
      rw [acts1_0, Finset.sum_insert (by decide), Finset.sum_singleton] at this
      exact this
    · have := h.2.1 1
      rw [acts1_1, Finset.sum_insert (by decide), Finset.sum_singleton] at this
      exact this
  have hY0 : ∀ t, game.toVGame.expect (πt t) 1 0 = 1 := by
    intro t
    rw [expect_apply]
    have h1 := (hperf t 1).1.2
    rw [← h1]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have h := (hfl2 s).1
    simp only [h, mul_one]
  have hY1 : ∀ t, game.toVGame.expect (πt t) 1 1 < 1 := by
    intro t
    have h1 := (hperf t 1).1.2
    have hsum : game.toVGame.expect (πt t) 1 1 + game.toVGame.expect (πt t) 1 2 = 1 := by
      rw [expect_apply, expect_apply, ← Finset.sum_add_distrib, ← h1]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      have h := hfl2 s
      have e : (s : Fin 3 → ℝ) 1 + (s : Fin 3 → ℝ) 2 = 1 := by rw [← h.2.1, h.1]
      calc πt t 1 s * (s : Fin 3 → ℝ) 1 + πt t 1 s * (s : Fin 3 → ℝ) 2
          = πt t 1 s * ((s : Fin 3 → ℝ) 1 + (s : Fin 3 → ℝ) 2) := by ring
        _ = πt t 1 s := by rw [e, mul_one]
    have hp2 : 0 < game.toVGame.expect (πt t) 1 2 := by
      rw [expect_apply]
      have hv : (0:ℝ) < πt t 1 ⟨_, vd_mem⟩ * (![1, 0, 1] : Fin 3 → ℝ) 2 := by
        simp only [Matrix.cons_val, mul_one]
        exact (hperf t 1).1.1 _
      refine lt_of_lt_of_le hv ?_
      exact Finset.single_le_sum (f := fun s : ↥(game.toVGame.V 1) =>
        πt t 1 s * (s : Fin 3 → ℝ) 2)
        (fun s _ => mul_nonneg ((hperf t 1).1.1 s).le ((hfl2 s).2.2 2)) (Finset.mem_univ _)
    linarith
  have hdom : ∀ t (s : ↥(game.toVGame.V 0)), (s : Fin 5 → ℝ) 2 = 1 → πt t 0 s ≤ εt t := by
    intro t s hs2
    obtain ⟨h0, h01, h13, hnn⟩ := hfl1 s
    have hs3 : (s : Fin 5 → ℝ) 3 = 0 := by
      have := hnn 3; have := hnn 4; have := hnn 1; linarith
    apply (hperf t 0).2 s ⟨(![1, 1, 0, 1, 0] : Fin 5 → ℝ), vAa_mem⟩
    rw [dev0, dev0]
    simp only [hs2, hs3, hY0]
    simp
    exact hY1 t
  have hE : ∀ t, game.toVGame.expect (πt t) 0 2 ≤
      (Fintype.card ↥(game.toVGame.V 0) : ℝ) * εt t := by
    intro t
    rw [expect_apply]
    calc ∑ s : ↥(game.toVGame.V 0), πt t 0 s * (s : Fin 5 → ℝ) 2
        ≤ ∑ s : ↥(game.toVGame.V 0), εt t := by
          apply Finset.sum_le_sum
          intro s _
          rcases (pure_facts p1 s.2).2 2 with h | h
          · change πt t 0 s * (s : Fin 5 → ℝ) 2 ≤ εt t
            rw [h, mul_zero]; exact (hpos t).le
          · change πt t 0 s * (s : Fin 5 → ℝ) 2 ≤ εt t
            rw [h, mul_one]; exact hdom t s h
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlimE : Tendsto (fun t => game.toVGame.expect (πt t) 0 2) atTop
      (𝓝 (game.toVGame.expect π 0 2)) := by
    have hl : Tendsto (fun t => ∑ s : ↥(game.toVGame.V 0), πt t 0 s * (s : Fin 5 → ℝ) 2) atTop
        (𝓝 (∑ s : ↥(game.toVGame.V 0), π 0 s * (s : Fin 5 → ℝ) 2)) :=
      tendsto_finset_sum _ (fun s _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hπ 0) s).mul_const _)
    rw [expect_apply]
    exact hl.congr (fun t => (expect_apply _ _ _).symm)
  have hval : game.toVGame.expect π 0 2 = 1 := by rw [← hx 0]; rfl
  have hlimB : Tendsto (fun t => (Fintype.card ↥(game.toVGame.V 0) : ℝ) * εt t) atTop
      (𝓝 ((Fintype.card ↥(game.toVGame.V 0) : ℝ) * 0)) := hε.const_mul _
  have := le_of_tendsto_of_tendsto' hlimE hlimB hE
  rw [hval, mul_zero] at this
  linarith

end NF

end ProperEqExtensive.ENP

open ProperEqExtensive in
theorem solution :
    ∃ (Γ : EFG) (x : Γ.Profile), Γ.IsExtPerfectEq x ∧
      ¬ ∃ π : ∀ i, ↥(Γ.toVGame.V i) → ℝ,
          Γ.toVGame.toNF.IsPerfectEq π ∧ ∀ i, x i = Γ.toVGame.expect π i :=
  ⟨ProperEqExtensive.ENP.game, ProperEqExtensive.ENP.xstar, ProperEqExtensive.ENP.xstar_efpe,
    ProperEqExtensive.ENP.not_nf⟩
