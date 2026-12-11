-- Prove2me | solution 1 for JinQLearning.Bernstein.lemma_C_3
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:14:02.191708+00:00
-- url     : https://prove2.me/submissions/078d74a6-3293-4f41-84aa-ea404800c2d2

import Definitions.hex_a6.hex_4e.Def_JinQLearning_Bernstein_Statistics
import Theorems.hex_a3.hex_12.Thm_VLearning_CCE_lemma_10
import Theorems.hex_97.hex_7b.Thm_AdaDiscRL_lemma_J_1_sum_weights

open scoped BigOperators
open Classical
open JinQLearning.Bernstein

noncomputable section

namespace JinQLearning.Bernstein

variable {S A H K : ℕ} [NeZero A]

private theorem transition_nonneg (M : Model S A H) (h : Fin H) (x : Fin S) (a : Fin A)
    (y : Fin S) : 0 ≤ transition M h x a y := by
  exact M.base.p_nonneg _ _ _ _

private theorem transition_sum (M : Model S A H) (h : Fin H) (x : Fin S) (a : Fin A) :
    ∑ y, transition M h x a y = 1 := by
  exact M.base.p_sum_one _ _ _

private theorem optimalValueAux_bounds (M : Model S A H) (n h : ℕ) (x : Fin S) :
    0 ≤ optimalValueAux M n h x ∧ optimalValueAux M n h x ≤ n := by
  induction n generalizing h x with
  | zero => simp [optimalValueAux]
  | succ n ih =>
    rw [optimalValueAux]
    split_ifs with hh
    · let g : Fin A → ℝ := fun a => reward M ⟨h, hh⟩ x a +
          expectation M ⟨h, hh⟩ x a (optimalValueAux M n (h + 1))
      change 0 ≤ actionMax g ∧ actionMax g ≤ ↑(n + 1)
      have hlo (a : Fin A) : 0 ≤ g a := by
        exact add_nonneg (M.reward_bounds ⟨h, hh⟩ x a).1
          (Finset.sum_nonneg fun y _ => mul_nonneg (transition_nonneg M ⟨h, hh⟩ x a y)
            (ih _ _).1)
      have hhi (a : Fin A) : g a ≤ ↑(n + 1) := by
        have he : expectation M ⟨h, hh⟩ x a (optimalValueAux M n (h + 1)) ≤ ↑n := by
          calc
            _ ≤ ∑ y, transition M ⟨h, hh⟩ x a y * ↑n :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _ _).2
                (transition_nonneg M ⟨h, hh⟩ x a y)
            _ = _ := by rw [← Finset.sum_mul, transition_sum, one_mul]
        push_cast
        exact add_le_add (M.reward_bounds ⟨h, hh⟩ x a).2 he |>.trans_eq (add_comm (1 : ℝ) (n : ℝ))
      exact ⟨(hlo 0).trans (Finset.le_sup' g (Finset.mem_univ 0)),
        Finset.sup'_le _ _ (fun a _ => hhi a)⟩
    · exact ⟨le_refl _, by positivity⟩

private theorem optimalValue_bounds (M : Model S A H) (h : ℕ) (x : Fin S) :
    0 ≤ optimalValue M h x ∧ optimalValue M h x ≤ H :=
  ⟨(optimalValueAux_bounds M (H - h) h x).1,
    (optimalValueAux_bounds M (H - h) h x).2.trans (by exact_mod_cast Nat.sub_le H h)⟩

private theorem optimalValue_at (M : Model S A H) (h : Fin H) (x : Fin S) :
    optimalValue M h.val x = actionMax (optimalQ M h x) := by
  unfold optimalValue
  have hn : H - h.val = (H - (h.val + 1)) + 1 := by omega
  rw [hn, optimalValueAux, dif_pos h.isLt]
  rfl

private theorem tableValue_le (q : Tables S A H) (h : ℕ) (x : Fin S) :
    tableValue q h x ≤ H := by
  unfold tableValue
  split
  · exact min_le_left _ _
  · positivity

private theorem optimalValue_le_tableValue (M : Model S A H) (q : Tables S A H)
    (hq : ∀ (h : Fin H) x a, optimalQ M h x a ≤ q.Q h x a) (h : ℕ) (x : Fin S) :
    optimalValue M h x ≤ tableValue q h x := by
  unfold tableValue
  split_ifs with hh
  · rw [optimalValue_at M ⟨h, hh⟩ x]
    apply le_min (by simpa only [← optimalValue_at M ⟨h, hh⟩ x] using
      (optimalValue_bounds M h x).2)
    exact Finset.sup'_le _ _ fun a ha => (hq ⟨h, hh⟩ x a).trans (Finset.le_sup' _ ha)
  · unfold optimalValue
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hh)]
    rfl

private theorem stageFold_other (M : Model S A H) (c₁ c₂ ℓ : ℝ) (e : Episode S A H)
    (h : Fin H) (stages : List (Fin H)) (hn : h ∉ stages) (q : Tables S A H) :
    let q' := stages.foldl (fun q i =>
      update M c₁ c₂ ℓ q i (e.2 i.castSucc) (episodeAction e i) (e.2 i.succ)) q
    q'.Q h = q.Q h ∧ q'.observations h = q.observations h := by
  induction stages generalizing q with
  | nil => exact ⟨rfl, rfl⟩
  | cons i is ih =>
    have hne : h ≠ i := fun eq => hn (by simp [eq])
    have hnot : h ∉ is := fun hi => hn (List.mem_cons_of_mem _ hi)
    simp only [List.foldl_cons]
    refine ⟨(ih hnot _).1.trans ?_, (ih hnot _).2.trans ?_⟩
    all_goals funext x a; simp [update, hne]

private theorem tableValue_eq_of_stage (q q' : Tables S A H) (h : ℕ)
    (hq : ∀ hh : h < H, q.Q ⟨h, hh⟩ = q'.Q ⟨h, hh⟩) (x : Fin S) :
    tableValue q h x = tableValue q' h x := by
  unfold tableValue
  split
  · rw [hq]
  · rfl

private theorem observations_episodeUpdate (M : Model S A H) (c₁ c₂ ℓ : ℝ)
    (e : Episode S A H) (q : Tables S A H) (h : Fin H) (x : Fin S) (a : Fin A) :
    (episodeUpdate M c₁ c₂ ℓ q e).observations h x a = q.observations h x a ++
      (if e.2 h.castSucc = x ∧ episodeAction e h = a then
        [tableValue q (h.val + 1) (e.2 h.succ)] else []) := by
  classical
  let step := fun (q : Tables S A H) (i : Fin H) =>
    update M c₁ c₂ ℓ q i (e.2 i.castSucc) (episodeAction e i) (e.2 i.succ)
  have memh : h ∈ List.finRange H := List.mem_finRange h
  obtain ⟨pre, post, he⟩ := List.append_of_mem memh
  have nd : (List.finRange H).Nodup := List.nodup_finRange H
  rw [he, List.nodup_append] at nd
  have npre : h ∉ pre := fun hm => nd.2.2 h hm h (by simp) rfl
  have npost : h ∉ post := (List.nodup_cons.mp nd.2.1).1
  have nnext (hh : h.val + 1 < H) : (⟨h.val + 1, hh⟩ : Fin H) ∉ pre := by
    intro hm
    have hsorted : (List.finRange H).Pairwise (· < ·) := List.pairwise_lt_finRange H
    rw [he, List.pairwise_append] at hsorted
    have hlt := hsorted.2.2 _ hm h (by simp)
    exact (Nat.not_lt_of_ge (Nat.le_succ h.val)) hlt
  change ((List.finRange H).foldl step q).observations h x a = _
  rw [he, List.foldl_append, List.foldl_cons, (stageFold_other M c₁ c₂ ℓ e h post npost _).2]
  have obs := (stageFold_other M c₁ c₂ ℓ e h pre npre q).2
  have val := tableValue_eq_of_stage (pre.foldl step q) q (h.val + 1)
    (fun hh => (stageFold_other M c₁ c₂ ℓ e ⟨_, hh⟩ pre (nnext hh) q).1) (e.2 h.succ)
  rw [show (step (pre.foldl step q) h).observations h x a =
      if x = e.2 h.castSucc ∧ a = episodeAction e h then
        (pre.foldl step q).observations h (e.2 h.castSucc) (episodeAction e h) ++
          [tableValue (pre.foldl step q) (h.val + 1) (e.2 h.succ)]
      else (pre.foldl step q).observations h x a by simp [step, update]]
  rw [obs, val]
  split_ifs with hv hw hw
  · rw [hv.1, hv.2]
  · exact (hw ⟨hv.1.symm, hv.2.symm⟩).elim
  · exact (hv ⟨hw.1.symm, hw.2.symm⟩).elim
  · simp

private theorem snapshot_succ (M : Model S A H) (c₁ c₂ ℓ : ℝ) (ω : Path S A H K)
    (j : Fin K) : snapshot M c₁ c₂ ℓ ω (j.val + 1) =
      episodeUpdate M c₁ c₂ ℓ (snapshot M c₁ c₂ ℓ ω j.val) (ω j) := by
  have hj : j.val < (List.ofFn ω).length := by simpa using j.isLt
  simp [snapshot, pastEpisodes, replay, List.take_succ_eq_append_getElem hj, List.foldl_append]

private def previous (P : Fin K → Prop) (n : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun j => j.val < n ∧ P j)

@[simp] private theorem mem_previous {P : Fin K → Prop} {n : ℕ} {j : Fin K} :
    j ∈ previous P n ↔ j.val < n ∧ P j := by
  simp [previous]

private theorem previous_succ (P : Fin K → Prop) (j : Fin K) :
    previous P (j.val + 1) = if P j then insert j (previous P j.val) else previous P j.val := by
  classical
  have ha (i : Fin K) : i.val < j.val + 1 ↔ i.val < j.val ∨ i = j := by
    rw [← Fin.val_inj]
    omega
  by_cases hj : P j
  · ext i
    simp only [if_pos hj, mem_previous, Finset.mem_insert, ha]
    constructor
    · rintro ⟨h | rfl, hp⟩
      · exact Or.inr ⟨h,hp⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hl,hp⟩)
      · exact ⟨Or.inr rfl, hj⟩
      · exact ⟨Or.inl hl,hp⟩
  · ext i
    simp only [if_neg hj, mem_previous, ha]
    constructor
    · rintro ⟨h | rfl, hp⟩
      · exact ⟨h,hp⟩
      · exact (hj hp).elim
    · exact fun ⟨hl,hp⟩ => ⟨Or.inl hl,hp⟩

private def visits (ω : Path S A H K) (h : Fin H) (x : Fin S) (a : Fin A) (j : Fin K) : Prop :=
  (ω j).2 h.castSucc = x ∧ episodeAction (ω j) h = a

private theorem obs_count_sum (M : Model S A H) (c₁ c₂ ℓ : ℝ) (ω : Path S A H K)
    (h : Fin H) (x : Fin S) (a : Fin A) (f : ℝ → ℝ) (n : ℕ) (hn : n ≤ K) :
    let ys := (snapshot M c₁ c₂ ℓ ω n).observations h x a
    let v := previous (visits ω h x a) n
    ys.length = v.card ∧
      (ys.map f).sum = ∑ j ∈ v, f (tableValue (snapshot M c₁ c₂ ℓ ω j.val) (h.val + 1) ((ω j).2 h.succ)) := by
  classical
  induction n with
  | zero => simp [snapshot, pastEpisodes, replay, initialTables, previous]
  | succ n ih =>
    let j : Fin K := ⟨n, by omega⟩
    have hs := snapshot_succ M c₁ c₂ ℓ ω j
    have hv := previous_succ (visits ω h x a) j
    change snapshot M c₁ c₂ ℓ ω (n+1) = _ at hs
    change previous (visits ω h x a) (n+1) = _ at hv
    have hj : j ∉ previous (visits ω h x a) j.val := by simp [j]
    obtain ⟨ih₁, ih₂⟩ := ih (by omega)
    dsimp only
    rw [hs, observations_episodeUpdate, hv]
    by_cases hm : visits ω h x a j
    · simp only [if_pos hm, if_pos (show (ω j).2 h.castSucc = x ∧ episodeAction (ω j) h = a from hm), List.length_append, List.length_singleton, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
        Finset.card_insert_of_notMem hj, Finset.sum_insert hj]
      exact ⟨congrArg (· + 1) ih₁, by rw [ih₂, add_comm]⟩
    · simpa only [if_neg hm, if_neg (show ¬ ((ω j).2 h.castSucc = x ∧ episodeAction (ω j) h = a) from hm), List.append_nil] using And.intro ih₁ ih₂

private theorem count_card (M : Model S A H) (c₁ c₂ ℓ : ℝ) (ω : Path S A H K)
    (h : Fin H) (x : Fin S) (a : Fin A) (n : ℕ) (hn : n ≤ K) :
    count M c₁ c₂ ℓ ω n h x a = (previous (visits ω h x a) n).card :=
  (obs_count_sum M c₁ c₂ ℓ ω h x a id n hn).1

private theorem rank_strict {P : Fin K → Prop} {i j : Fin K} (hij : i.val < j.val) (hi : P i) :
    (previous P i.val).card < (previous P j.val).card := by
  have hni : i ∉ previous P i.val := by simp
  have hsub : insert i (previous P i.val) ⊆ previous P j.val := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_previous.mpr ⟨hij,hi⟩
    · exact mem_previous.mpr ⟨(mem_previous.mp hx).1.trans hij, (mem_previous.mp hx).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hni] at hcard
  omega

private theorem rank_injective (P : Fin K → Prop) : Set.InjOn
    (fun j => (previous P j.val).card) {j | P j} := by
  intro i hi j hj heq
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (Nat.ne_of_lt (rank_strict hij hi) heq).elim
  · exact hij
  · exact (Nat.ne_of_lt (rank_strict hij hj) heq.symm).elim

private theorem rank_image (P : Fin K → Prop) (j : Fin K) :
    ((previous P j.val).image fun i => (previous P i.val).card + 1) =
      Finset.Icc 1 (previous P j.val).card := by
  have hinj : Set.InjOn (fun i : Fin K => (previous P i.val).card + 1) (previous P j.val) := by
    intro i hi i' hi' heq
    exact rank_injective P (mem_previous.mp hi).2 (mem_previous.mp hi').2 (Nat.add_right_cancel heq)
  apply Finset.eq_of_subset_of_card_le
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    have hm : i.val < j.val ∧ P i := mem_previous.mp hi
    have hr := rank_strict hm.1 hm.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega

private theorem lrW_nonneg (H t i : ℕ) (hi : 0 < i) : 0 ≤ VLearning.CCE.lrW H t i := by
  rw [VLearning.CCE.lrW, if_neg hi.ne']
  refine mul_nonneg (by unfold VLearning.CCE.lr; positivity) (Finset.prod_nonneg fun j hj => ?_)
  have hj' := (Finset.mem_Ioc.mp hj).1
  unfold VLearning.CCE.lr
  apply sub_nonneg.mpr
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  apply (div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) H])).2
  linarith


/-- Eliminate the final coordinate of a finite sequence. -/
private theorem sum_snoc {α : Type} [Fintype α] {n : ℕ} (f : (Fin (n + 1) → α) → ℝ) :
    ∑ w, f w = ∑ v : Fin n → α, ∑ a : α, f (Fin.snoc v a) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodComm _ _ |>.trans (Fin.snocEquiv (fun _ => α))).symm _ _
    (fun w => by simp [← Function.comp_apply (f := f)])

private theorem pmf_sum_real {α : Type} [Fintype α] (p : PMF α) :
    ∑ a, (p a).toReal = 1 := by
  have hs : (∑ a : α, p a) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), hs, ENNReal.toReal_one]

private theorem exp_centered {α : Type} [Fintype α] (p f : α → ℝ) (B lam : ℝ)
    (hB : 0 < B) (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ B) :
    ∑ a, p a * Real.exp (lam * (f a - ∑ b, p b * f b) - (lam * B) ^ 2 / 2) ≤ 1 := by
  let μ := ∑ b, p b * f b
  have hm₀ : 0 ≤ μ := Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (hf a).1
  have hm₁ : μ ≤ B := calc
    _ ≤ ∑ a, p a * B := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a).2 (hp a)
    _ = B := by rw [← Finset.sum_mul, hp₁, one_mul]
  have hzero : (∑ a, p a * ((f a - μ) / B)) = 0 := by
    simp_rw [← mul_div_assoc, mul_sub]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hp₁, one_mul, sub_self, zero_div]
  have hbound (a : α) : |(f a - μ) / B| ≤ 1 := by
    rw [abs_le, le_div_iff₀ hB, div_le_iff₀ hB]
    constructor <;> linarith [(hf a).1, (hf a).2]
  let d := (lam * B)^2 / 2
  have hexp (a : α) : Real.exp (lam * (f a - μ)) ≤
      Real.cosh (lam * B) + ((f a - μ) / B) * Real.sinh (lam * B) := by
    convert Real.exp_mul_le_cosh_add_mul_sinh (hbound a) (lam * B) using 2
    field_simp
    <;> ring
  change ∑ a, p a * Real.exp (lam * (f a - μ) - d) ≤ 1
  simp_rw [Real.exp_sub, ← mul_div_assoc]
  rw [← Finset.sum_div, div_le_one (Real.exp_pos d)]
  calc
    _ ≤ ∑ a, p a * (Real.cosh (lam * B) + ((f a - μ) / B) * Real.sinh (lam * B)) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hexp a) (hp a)
    _ = Real.cosh (lam * B) := by
      simp_rw [mul_add, ← mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp₁, hzero]
      ring
    _ ≤ _ := Real.cosh_le_exp_half_sq _


private theorem chain_sum_le {α : Type} [Fintype α] (g : α → ℝ) (r : ℕ → α → α → ℝ)
    (hg : ∀ a, 0 ≤ g a) (hr : ∀ i x y, 0 ≤ r i x y)
    (hrs : ∀ i x, ∑ y, r i x y ≤ 1) (n : ℕ) :
    (∑ v : Fin (n + 1) → α, g (v 0) * ∏ i : Fin n, r i.val (v i.castSucc) (v i.succ)) ≤ ∑ a, g a := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact le_of_eq (Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ fun _ => rfl)
  | succ n ih =>
    rw [sum_snoc]
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) ih
    calc
      _ = (g (v 0) * ∏ i : Fin n, r i.val (v i.castSucc) (v i.succ)) * ∑ a, r n (v (Fin.last n)) a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Fin.prod_univ_castSucc]
        simp only [← Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc,
          Fin.snoc_last, Fin.val_castSucc, Fin.val_last, mul_assoc]
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hg _) (Finset.prod_nonneg fun i _ => hr _ _ _)) (hrs _ _)

private theorem chain_sum_eq {α : Type} [Fintype α] (g : α → ℝ) (r : ℕ → α → α → ℝ)
    (hrs : ∀ i x, ∑ y, r i x y = 1) (n : ℕ) :
    (∑ v : Fin (n + 1) → α, g (v 0) * ∏ i : Fin n, r i.val (v i.castSucc) (v i.succ)) = ∑ a, g a := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ fun _ => rfl
  | succ n ih =>
    rw [sum_snoc, ← ih]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc
      _ = (g (v 0) * ∏ i : Fin n, r i.val (v i.castSucc) (v i.succ)) * ∑ a, r n (v (Fin.last n)) a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Fin.prod_univ_castSucc]
        simp only [← Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc,
          Fin.snoc_last, Fin.val_castSucc, Fin.val_last, mul_assoc]
      _ = _ := by rw [hrs, mul_one]

private def episodeMass (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) (past : List (Episode S A H)) (e : Episode S A H) : ℝ :=
  (start past (e.2 0)).toReal * (tie.law past (e.2 0) (replay M c₁ c₂ ℓ past) e.1).toReal *
    ∏ i : Fin H, transition M i (e.2 i.castSucc) (episodeAction e i) (e.2 i.succ)

private theorem episodeMass_nonneg (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) (past : List (Episode S A H)) (e : Episode S A H) :
    0 ≤ episodeMass M c₁ c₂ ℓ start tie past e := by
  unfold episodeMass
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => transition_nonneg ..)

private theorem episodeMass_sum (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) (past : List (Episode S A H)) :
    ∑ e, episodeMass M c₁ c₂ ℓ start tie past e = 1 := by
  rw [Fintype.sum_prod_type]
  let r (π : Policy S A H) (i : ℕ) (x y : Fin S) :=
    if hi : i < H then transition M ⟨i, hi⟩ x (π ⟨i, hi⟩ x) y
    else (start past y).toReal
  let g (π : Policy S A H) (x : Fin S) :=
    (start past x).toReal * (tie.law past x (replay M c₁ c₂ ℓ past) π).toReal
  have hrs (π : Policy S A H) (i : ℕ) (x : Fin S) : ∑ y, r π i x y = 1 := by
    by_cases hi : i < H
    · simpa [r, hi] using transition_sum M ⟨i,hi⟩ x (π ⟨i,hi⟩ x)
    · simpa [r, hi] using pmf_sum_real (start past)
  calc
    _ = ∑ π, ∑ x, g π x := by
      apply Finset.sum_congr rfl
      intro π _
      simpa [episodeMass, episodeAction, g, r] using chain_sum_eq (g π) (r π) (hrs π) H
    _ = 1 := by
      rw [Finset.sum_comm]
      simp_rw [g, ← Finset.mul_sum, pmf_sum_real, mul_one]
      exact pmf_sum_real (start past)

private theorem past_snoc {α : Type} {n : ℕ} (v : Fin n → α) (a : α) (j : ℕ) (hj : j ≤ n) :
    (List.ofFn (Fin.snoc v a)).take j = (List.ofFn v).take j := by
  rw [List.ofFn_succ_last]
  simpa using List.take_append_of_le_length (l₁ := List.ofFn v) (l₂ := [a]) (by simpa using hj)

private theorem pathMass_snoc (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) (v : Path S A H K) (a : Episode S A H) :
    pathMass M c₁ c₂ ℓ start tie (Fin.snoc v a) =
      pathMass M c₁ c₂ ℓ start tie v * episodeMass M c₁ c₂ ℓ start tie (List.ofFn v) a := by
  unfold pathMass
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    simp only [Fin.snoc_castSucc, snapshot, pastEpisodes, Fin.val_castSucc, past_snoc v a j.val j.isLt.le]
  · have ht : (List.ofFn v).take K = List.ofFn v := List.take_of_length_le (by simp)
    simp only [snapshot, pastEpisodes, episodeMass, Fin.val_last, past_snoc v a K le_rfl,
      Fin.snoc_last, ht]

private def visitRank {L : Type} [DecidableEq L] (label : Fin K → L) (j : Fin K) : ℕ :=
  (previous (fun i => label i = label j) j.val).card

private def visitWeight {L : Type} [DecidableEq L] (H : ℕ) (label : Fin K → L) (j i : Fin K) : ℝ :=
  if i.val < j.val ∧ label i = label j then
    VLearning.CCE.lrW H (visitRank label j) (visitRank label i + 1) else 0

private theorem visitWeight_nonneg {L : Type} [DecidableEq L] (label : Fin K → L) (j i : Fin K) :
    0 ≤ visitWeight H label j i := by
  unfold visitWeight
  split_ifs
  · exact lrW_nonneg _ _ _ (by omega)
  · rfl

private theorem visitWeight_row {L : Type} [DecidableEq L] (label : Fin K → L) (j : Fin K) :
    ∑ i, visitWeight H label j i ≤ 1 := by
  classical
  let P := fun i => label i = label j
  let r := fun i : Fin K => (previous P i.val).card + 1
  have hinj : Set.InjOn r (previous P j.val) := by
    intro i hi i' hi' heq
    apply rank_injective P (mem_previous.mp (show i ∈ previous P j.val from hi)).2
      (mem_previous.mp (show i' ∈ previous P j.val from hi')).2
    exact Nat.add_right_cancel heq
  calc
    _ = ∑ i ∈ previous P j.val, VLearning.CCE.lrW H (visitRank label j) (r i) := by
      rw [previous, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      unfold visitWeight
      split_ifs with hi
      · have hP : (fun i' => label i' = label i) = P := by funext i'; simp [P, hi.2]
        simp [visitRank, r, hP]
      · rfl
    _ = ∑ n ∈ Finset.Icc 1 (visitRank label j), VLearning.CCE.lrW H (visitRank label j) n := by
      rw [← Finset.sum_image hinj, rank_image P j]
      rfl
    _ ≤ 1 := by
      by_cases ht : 1 ≤ visitRank label j
      · rw [AdaDiscRL.lemma_J_1_sum_weights H _ ht]
      · have he : Finset.Icc 1 (visitRank label j) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
        simp [he]

private theorem visitWeight_col {L : Type} [DecidableEq L] (label : Fin K → L) (i : Fin K)
    (hH : 1 ≤ H) : ∑ j, visitWeight H label j i ≤ 1 + 1 / (H : ℝ) := by
  classical
  let P := fun j => label j = label i
  let s := Finset.univ.filter fun j : Fin K => i.val < j.val ∧ P j
  let r := fun j : Fin K => (previous P j.val).card - (visitRank label i + 1)
  have hmem (j : Fin K) (hj : j ∈ s) : i.val < j.val ∧ P j := (Finset.mem_filter.mp hj).2
  have hle (j : Fin K) (hj : j ∈ s) : visitRank label i + 1 ≤ (previous P j.val).card :=
    rank_strict (hmem j hj).1 (show P i by rfl)
  have hinj : Set.InjOn r s := by
    intro j hj j' hj' heq
    have ha := hle j hj
    have hb := hle j' hj'
    apply rank_injective P (hmem j hj).2 (hmem j' hj').2
    dsimp [r] at heq ⊢
    omega
  let t := visitRank label i + 1
  let f := fun n => VLearning.CCE.lrW H (t + n) t
  calc
    _ = ∑ j ∈ s, f (r j) := by
      have hsum : (∑ j, visitWeight H label j i) = ∑ j ∈ s, visitWeight H label j i := by
        dsimp only [s]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : i.val < j.val ∧ P j
        · rw [if_pos hj]
        · rw [if_neg hj]
          exact if_neg (fun h => hj ⟨h.1, h.2.symm⟩)
      rw [hsum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hP : (fun l => label l = label j) = P := by funext l; simp [P, (hmem j hj).2]
      have he := Nat.add_sub_of_le (hle j hj)
      rw [visitWeight, if_pos ⟨(hmem j hj).1, (hmem j hj).2.symm⟩]
      change VLearning.CCE.lrW H (visitRank label j) t =
        VLearning.CCE.lrW H (t + ((previous P j.val).card - t)) t
      rw [he]
      simp [visitRank, hP]
    _ = ∑ n ∈ s.image r, f n := (Finset.sum_image hinj).symm
    _ ≤ _ := sum_le_hasSum _ (fun n _ => lrW_nonneg _ _ _ (by dsimp [t]; omega))
      ((VLearning.CCE.lemma_10 H hH).2.2 t (by dsimp [t]; omega))


private theorem episodeMoment_le (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) (past : List (Episode S A H)) (h : Fin H) (x : Fin S) (a : Fin A)
    (f : Fin S → ℝ) (B lam : ℝ) (hB : 0 < B) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ B) :
    ∑ e, episodeMass M c₁ c₂ ℓ start tie past e *
      (if e.2 h.castSucc = x ∧ episodeAction e h = a then
        Real.exp (lam * (f (e.2 h.succ) - expectation M h x a f) - (lam * B)^2 / 2) else 1) ≤ 1 := by
  rw [Fintype.sum_prod_type]
  let r (π : Policy S A H) (i : ℕ) (u y : Fin S) :=
    if hi : i < H then
      transition M ⟨i, hi⟩ u (π ⟨i, hi⟩ u) y *
        (if i = h.val ∧ u = x ∧ π h u = a then
          Real.exp (lam * (f y - expectation M h x a f) - (lam * B)^2 / 2) else 1)
    else (start past y).toReal
  let g (π : Policy S A H) (u : Fin S) :=
    (start past u).toReal * (tie.law past u (replay M c₁ c₂ ℓ past) π).toReal
  have hr (π : Policy S A H) (i : ℕ) (u y : Fin S) : 0 ≤ r π i u y := by
    unfold r
    split_ifs
    · exact mul_nonneg (transition_nonneg ..) (Real.exp_pos _).le
    · exact mul_nonneg (transition_nonneg ..) zero_le_one
    · positivity
  have hrs (π : Policy S A H) (i : ℕ) (u : Fin S) : ∑ y, r π i u y ≤ 1 := by
    by_cases hi : i < H
    · by_cases hm : i = h.val ∧ u = x ∧ π h u = a
      · have hh : (⟨i, hi⟩ : Fin H) = h := Fin.ext hm.1
        simp only [r, dif_pos hi, if_pos hm, hh]
        have hua : π h x = a := hm.2.1 ▸ hm.2.2
        rw [hm.2.1, hua]
        exact exp_centered (transition M h x a) f B lam hB (transition_nonneg M h x a)
          (transition_sum M h x a) hf
      · simpa only [r, dif_pos hi, if_neg hm, mul_one] using
          (transition_sum M ⟨i, hi⟩ u (π ⟨i, hi⟩ u)).le
    · simpa [r, hi] using (pmf_sum_real (start past)).le
  calc
    _ = ∑ π, ∑ v : Fin (H + 1) → Fin S, g π (v 0) *
        ∏ i : Fin H, r π i.val (v i.castSucc) (v i.succ) := by
      apply Finset.sum_congr rfl
      intro π _
      apply Finset.sum_congr rfl
      intro v _
      simp only [episodeMass, g, r, Fin.isLt, dite_true, episodeAction, Finset.prod_mul_distrib, mul_assoc]
      congr 1
      congr 1
      apply congrArg (fun z => (∏ i : Fin H, transition M i (v i.castSucc)
        (π i (v i.castSucc)) (v i.succ)) * z)
      rw [Finset.prod_eq_single h]
      · simp only [true_and, eq_self]; rfl
      · intro i _ hi
        have hne : i.val ≠ h.val := fun he => hi (Fin.ext he)
        simp [hne]
      · simp
    _ ≤ ∑ π, ∑ u, g π u := Finset.sum_le_sum fun π _ =>
      chain_sum_le (g π) (r π) (fun u => by dsimp [g]; positivity) (hr π) (hrs π) H
    _ = 1 := by
      rw [Finset.sum_comm]
      simp_rw [g, ← Finset.mul_sum, pmf_sum_real, mul_one]
      exact pmf_sum_real (start past)

private theorem pathMass_nonneg (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) (v : Path S A H K) : 0 ≤ pathMass M c₁ c₂ ℓ start tie v :=
  Finset.prod_nonneg fun j _ => episodeMass_nonneg M c₁ c₂ ℓ start tie (pastEpisodes v j.val) (v j)

private theorem pathMass_sum (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) (n : ℕ) : ∑ v : Path S A H n, pathMass M c₁ c₂ ℓ start tie v = 1 := by
  induction n with
  | zero => simp [pathMass]
  | succ n ih =>
    rw [sum_snoc]
    simp_rw [pathMass_snoc, ← Finset.mul_sum, episodeMass_sum, mul_one]
    exact ih

private def moment (M : Model S A H) (h : Fin H) (x : Fin S) (a : Fin A)
    (f : Fin S → ℝ) (B lam : ℝ) (e : Episode S A H) : ℝ :=
  if e.2 h.castSucc = x ∧ episodeAction e h = a then
    Real.exp (lam * (f (e.2 h.succ) - expectation M h x a f) - (lam * B)^2 / 2) else 1

private theorem pathMoment_le (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) (h : Fin H) (x : Fin S) (a : Fin A) (f : Fin S → ℝ)
    (B lam : ℝ) (hB : 0 < B) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ B) (n cutoff : ℕ) :
    ∑ v : Path S A H n, pathMass M c₁ c₂ ℓ start tie v *
      (∏ j : Fin n, if j.val < cutoff then moment M h x a f B lam (v j) else 1) ≤ 1 := by
  induction n with
  | zero => simp [pathMass]
  | succ n ih =>
    rw [sum_snoc]
    refine (Finset.sum_le_sum fun v _ => ?_).trans ih
    simp_rw [pathMass_snoc, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last,
      Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [show ∀ w e u z : ℝ, w * e * (u * z) = (w * u) * (e * z) by intros; ring,
      ← Finset.mul_sum]
    apply mul_le_of_le_one_right
    · exact mul_nonneg (pathMass_nonneg ..) (Finset.prod_nonneg fun j _ => by
        unfold moment
        split_ifs <;> positivity)
    · by_cases hc : n < cutoff
      · simpa only [if_pos hc, moment] using
          episodeMoment_le M c₁ c₂ ℓ start tie (List.ofFn v) h x a f B lam hB hf
      · simp only [if_neg hc, mul_one, episodeMass_sum, le_refl]


private def centeredTotal (M : Model S A H) (h : Fin H) (x : Fin S) (a : Fin A)
    (f : Fin S → ℝ) (cutoff : ℕ) (v : Path S A H K) : ℝ :=
  ∑ j ∈ previous (visits v h x a) cutoff, (f ((v j).2 h.succ) - expectation M h x a f)

private theorem moment_product (M : Model S A H) (h : Fin H) (x : Fin S) (a : Fin A)
    (f : Fin S → ℝ) (B lam : ℝ) (cutoff : ℕ) (v : Path S A H K) :
    (∏ j : Fin K, if j.val < cutoff then moment M h x a f B lam (v j) else 1) =
      Real.exp (lam * centeredTotal M h x a f cutoff v -
        ((previous (visits v h x a) cutoff).card : ℝ) * ((lam * B)^2 / 2)) := by
  classical
  have hprod : (∏ j : Fin K, if j.val < cutoff then moment M h x a f B lam (v j) else 1) =
      ∏ j ∈ previous (visits v h x a) cutoff,
        Real.exp (lam * (f ((v j).2 h.succ) - expectation M h x a f) - (lam * B)^2 / 2) := by
    rw [previous, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j.val < cutoff
    · by_cases hv : visits v h x a j <;> simp [hj, moment, visits] at hv ⊢ <;> simp [hv]
    · simp [hj]
  rw [hprod, ← Real.exp_sum]
  congr 1
  simp only [centeredTotal, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]


private theorem tail_oneSide (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) (h : Fin H) (x : Fin S) (a : Fin A) (f : Fin S → ℝ) (B : ℝ)
    (hB : 0 < B) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ B) (hl : 0 ≤ ℓ) (cutoff t : ℕ)
    (ht : 0 < t) (sgn : ℝ) (hs : sgn = 1 ∨ sgn = -1) :
    probability (K := K) M c₁ c₂ ℓ start tie (fun v =>
      (previous (visits v h x a) cutoff).card = t ∧
      3 * B * Real.sqrt (t * ℓ) < sgn * centeredTotal M h x a f cutoff v) ≤ Real.exp (-4 * ℓ) := by
  let r := Real.sqrt ((t : ℝ) * ℓ)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₂ : r ^ 2 = (t : ℝ) * ℓ := Real.sq_sqrt (by positivity)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  let u := 3 * r / ((t : ℝ) * B)
  let lam := sgn * u
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hcalc : u * (3 * B * r) - (t : ℝ) * ((lam * B)^2 / 2) = 9 * ℓ / 2 := by
    rcases hs with h | h <;> dsimp [lam, u] <;> rw [h] <;>
      field_simp <;> rw [hr₂] <;> ring
  let E := fun v : Path S A H K => (previous (visits v h x a) cutoff).card = t ∧
    3 * B * r < sgn * centeredTotal M h x a f cutoff v
  have hmass : Real.exp (4 * ℓ) * probability M c₁ c₂ ℓ start tie E ≤ 1 := by
    unfold probability
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun v _ => ?_).trans
      (pathMoment_le M c₁ c₂ ℓ start tie h x a f B lam hB hf K cutoff)
    rw [moment_product]
    by_cases he : E v
    · rw [if_pos he]
      apply (mul_le_mul_of_nonneg_left ?_ (pathMass_nonneg M c₁ c₂ ℓ start tie v)).trans_eq' (mul_comm _ _)
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left he.2.le hu
      have hc := he.1
      rw [hc]
      dsimp only [lam] at hcalc ⊢
      nlinarith only [hh, hcalc, hl]
    · rw [if_neg he, mul_zero]
      exact mul_nonneg (pathMass_nonneg ..) (Real.exp_pos _).le
  rw [show -4 * ℓ = -(4 * ℓ) by ring, Real.exp_neg, ← one_div]
  apply (le_div_iff₀ (Real.exp_pos (4 * ℓ))).2
  exact (mul_comm _ _).le.trans hmass


private theorem probability_compl (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) (E : Path S A H K → Prop) :
    probability M c₁ c₂ ℓ start tie E = 1 - probability M c₁ c₂ ℓ start tie (fun v => ¬ E v) := by
  have hm := pathMass_sum M c₁ c₂ ℓ start tie K
  unfold probability
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← hm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : E v <;> simp [h]

private theorem probability_mono (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) {E F : Path S A H K → Prop} (hEF : ∀ v, E v → F v) :
    probability M c₁ c₂ ℓ start tie E ≤ probability M c₁ c₂ ℓ start tie F := by
  apply Finset.sum_le_sum
  intro v _
  by_cases he : E v
  · simp [he, hEF v he]
  · by_cases hf : F v
    · simpa only [if_neg he, if_pos hf] using pathMass_nonneg M c₁ c₂ ℓ start tie v
    · simp [he, hf]

private theorem probability_exists (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) {ι : Type} [Fintype ι] (E : ι → Path S A H K → Prop) :
    probability M c₁ c₂ ℓ start tie (fun v => ∃ i, E i v) ≤
      ∑ i, probability M c₁ c₂ ℓ start tie (E i) := by
  unfold probability
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v _
  have hs i : 0 ≤ if E i v then pathMass M c₁ c₂ ℓ start tie v else 0 := by
    split_ifs
    · exact pathMass_nonneg ..
    · rfl
  by_cases h : ∃ i, E i v
  · obtain ⟨i, hi⟩ := h
    simpa only [if_pos (show ∃ i, E i v from ⟨i, hi⟩), if_pos hi] using
      Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)
  · simpa only [if_neg h] using Finset.sum_nonneg (fun i _ => hs i)

private theorem optimalSample_good (M : Model S A H) (c₁ c₂ ℓ : ℝ) (start : StartRule S A H)
    (tie : TieRule S A H) (hH : 0 < H) (hl : 0 ≤ ℓ) (k : Fin K) :
    let E := fun v : Path S A H K => ∀ (h : Fin H) (x : Fin S) (a : Fin A) (d : Fin 2),
      let f := fun y => optimalValue M (h.val + 1) y ^ (d.val + 1)
      let n := (previous (visits v h x a) k.val).card
      |centeredTotal M h x a f k.val v| ≤ 3 * (H : ℝ)^(d.val + 1) * Real.sqrt (n * ℓ)
    1 - (4 * H * S * A * K : ℝ) * Real.exp (-4 * ℓ) ≤ probability M c₁ c₂ ℓ start tie E := by
  dsimp only
  rw [probability_compl]
  apply sub_le_sub_left
  let J := Fin H × Fin S × Fin A × Fin 2 × Fin K × Fin 2
  let bad : J → Path S A H K → Prop := fun (h, x, a, d, t, side) v =>
    (previous (visits v h x a) k.val).card = t.val ∧
    3 * (H : ℝ)^(d.val+1) * Real.sqrt (t.val * ℓ) <
      (if side.val = 0 then 1 else -1) *
        centeredTotal M h x a (fun y => optimalValue M (h.val+1) y^(d.val+1)) k.val v
  refine (probability_mono M c₁ c₂ ℓ start tie (F := fun v => ∃ i, bad i v) ?_).trans
    ((probability_exists M c₁ c₂ ℓ start tie bad).trans ?_)
  · intro v hv
    push Not at hv
    obtain ⟨h, x, a, d, hb⟩ := hv
    let s := previous (visits v h x a) k.val
    have ht : s.card < K := by
      have hsub : s ⊆ previous (fun _ => True) k.val := fun j hj =>
        mem_previous.mpr ⟨(mem_previous.mp hj).1, trivial⟩
      have hcard : (previous (fun _ : Fin K => True) k.val).card = k.val := by
        simp only [previous, and_true, Fin.card_filter_val_lt]
        omega
      exact ((Finset.card_le_card hsub).trans_eq hcard).trans_lt k.isLt
    let t : Fin K := ⟨s.card, ht⟩
    rcases lt_abs.mp hb with hh | hh
    · exact ⟨(h, x, a, d, t, 0), rfl, by simpa [bad, t] using hh⟩
    · exact ⟨(h, x, a, d, t, 1), rfl, by simpa [bad, t] using hh⟩
  · calc
      _ ≤ ∑ _ : J, Real.exp (-4 * ℓ) := by
        apply Finset.sum_le_sum
        rintro ⟨h,x,a,d,t,b⟩ _
        by_cases ht : t.val = 0
        · have hz : ∀ v : Path S A H K, ¬ bad (h,x,a,d,t,b) v := by
            intro v hv
            have he := Finset.card_eq_zero.mp (hv.1.trans ht)
            have hh := hv.2
            simp [ht, centeredTotal, he] at hh
          simpa [probability, hz] using (Real.exp_pos (-4 * ℓ)).le
        · exact tail_oneSide M c₁ c₂ ℓ start tie h x a _ _ (by positivity) (fun y =>
            ⟨pow_nonneg (optimalValue_bounds M _ y).1 _, pow_le_pow_left₀
              (optimalValue_bounds M _ y).1 (optimalValue_bounds M _ y).2 _⟩)
            hl k.val t.val (Nat.pos_of_ne_zero ht) _ (by split_ifs <;> simp)
      _ = _ := by simp [J]; ring


private theorem invSqrt_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, (Real.sqrt (↑(j + 1) : ℝ))⁻¹) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    apply (add_le_add_left ih _).trans
    have hn : (0 : ℝ) < ↑(n + 1) := by positivity
    have h0 := Real.sqrt_nonneg (n : ℝ)
    have h1 := Real.sqrt_pos.2 hn
    have hs₀ : (Real.sqrt n)^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    have hs₁ : (Real.sqrt ↑(n + 1))^2 = (↑(n + 1) : ℝ) := Real.sq_sqrt hn.le
    rw [inv_eq_one_div, ← le_sub_iff_add_le', div_le_iff₀ h1]
    have : 0 ≤ (Real.sqrt ↑(n + 1) - Real.sqrt n)^2 := sq_nonneg _
    push_cast at hs₁ ⊢
    nlinarith only [hs₀, hs₁, this]

private theorem weighted_invSqrt {α : Type} [Fintype α] (w : α → ℝ) (W : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hW : 0 ≤ W) (hm : ∀ j, w j ≤ W)
    (s : Finset α) (r : α → ℕ) (hinj : Set.InjOn r s) :
    ∑ j ∈ s, w j / Real.sqrt (↑(r j + 1) : ℝ) ≤ 3 * Real.sqrt (W * ∑ j ∈ s, w j) := by
  let m := ∑ j ∈ s, w j
  have hm₀ : 0 ≤ m := Finset.sum_nonneg fun j _ => hw j
  by_cases hWp : W = 0
  · have hzero (j : α) : w j = 0 := le_antisymm (hWp ▸ hm j) (hw j)
    simp [hzero, hWp]
  have hWp' : 0 < W := lt_of_le_of_ne hW (Ne.symm hWp)
  let n := ⌊m / W⌋₊
  let u := s.filter (fun j => r j < n)
  let v := s.filter (fun j => n ≤ r j)
  have hsplit : u ∪ v = s := by
    ext j
    by_cases hr : r j < n
    · simp [u, v, hr]
    · simp [u, v, hr, Nat.le_of_not_gt hr]
  have hdis : Disjoint u v := by
    refine Finset.disjoint_left.mpr fun j hu hv => ?_
    exact (Nat.not_lt_of_ge (Finset.mem_filter.mp hv).2) (Finset.mem_filter.mp hu).2
  have hsubu : u ⊆ s := Finset.filter_subset ..
  have hsubv : v ⊆ s := Finset.filter_subset ..
  have hnu : (n : ℝ) ≤ m / W := Nat.floor_le (by positivity)
  have hnv : m / W < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsqrt : Real.sqrt (W * m) = W * Real.sqrt (m / W) := by
    calc
      _ = Real.sqrt (W^2 * (m / W)) := by congr 1; field_simp
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg W), Real.sqrt_sq hW]
  have hsmall : (∑ j ∈ u, w j / Real.sqrt (↑(r j + 1) : ℝ)) ≤ 2 * Real.sqrt (W * m) := by
    calc
      _ ≤ ∑ j ∈ u, W * (Real.sqrt (↑(r j + 1) : ℝ))⁻¹ := by
        simp only [← div_eq_mul_inv]
        exact Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hm j) (Real.sqrt_nonneg _)
      _ = W * ∑ i ∈ u.image r, (Real.sqrt (↑(i + 1) : ℝ))⁻¹ := by
        rw [Finset.mul_sum, Finset.sum_image (hinj.mono hsubu)]
      _ ≤ W * ∑ i ∈ Finset.range n, (Real.sqrt (↑(i + 1) : ℝ))⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hW
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      _ ≤ 2 * Real.sqrt (W * m) := by
        rw [hsqrt, ← mul_assoc, mul_comm 2 W, mul_assoc]
        gcongr
        exact (invSqrt_sum n).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnu) (by norm_num))
  have hlarge : (∑ j ∈ v, w j / Real.sqrt (↑(r j + 1) : ℝ)) ≤ Real.sqrt (W * m) := by
    let d := Real.sqrt (↑(n + 1) : ℝ)
    have hd : 0 < d := by dsimp [d]; positivity
    calc
      _ ≤ ∑ j ∈ v, w j / d := by
        apply Finset.sum_le_sum
        intro j hj
        exact div_le_div_of_nonneg_left (hw j) hd (Real.sqrt_le_sqrt (by
          exact_mod_cast Nat.succ_le_succ (Finset.mem_filter.mp hj).2))
      _ ≤ m / d := by
        simp_rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsubv (fun j _ _ => hw j)) hd.le
      _ ≤ _ := by
        apply (div_le_iff₀ hd).2
        have hp := Real.sqrt_le_sqrt (le_of_lt (show m / W < (↑(n + 1) : ℝ) by simpa using hnv))
        have hr := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ W * Real.sqrt (m / W))
        rw [hsqrt]
        have he : (W * Real.sqrt (m / W)) * Real.sqrt (m / W) = m := by
          rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
          field_simp
        rw [he] at hr
        exact hr
  conv_lhs => rw [← hsplit, Finset.sum_union hdis]
  change _ ≤ 3 * Real.sqrt (W * m)
  linarith only [hsmall, hlarge]


private def stageLabel (ω : Path S A H K) (h : Fin H) (j : Fin K) : Fin S × Fin A :=
  ((ω j).2 h.castSucc, episodeAction (ω j) h)

private theorem rank_count (M : Model S A H) (c₁ c₂ ℓ : ℝ) (ω : Path S A H K)
    (h : Fin H) (j i : Fin K) :
    (previous (fun z => stageLabel ω h z = stageLabel ω h i) j.val).card =
      count M c₁ c₂ ℓ ω j.val h (stageLabel ω h i).1 (stageLabel ω h i).2 := by
  rw [count_card M c₁ c₂ ℓ ω h _ _ _ j.isLt.le]
  exact congrArg Finset.card (congrArg (fun P : Fin K → Prop => previous P j.val)
    (funext fun z => Prod.mk.injEq _ _ _ _))

private theorem visitWeight_sum_eq (M : Model S A H) (c₁ c₂ ℓ : ℝ) (ω : Path S A H K)
    (h : Fin H) (j : Fin K) (f : Fin K → ℝ) :
    visitSum M c₁ c₂ ℓ ω j h (stageLabel ω h j).1 (stageLabel ω h j).2 f =
      ∑ i, visitWeight H (stageLabel ω h) j i * f i := by
  unfold visitSum visitWeight
  apply Finset.sum_congr rfl
  intro i _
  have heq : (stageLabel ω h i = stageLabel ω h j) ↔
      (ω i).2 h.castSucc = (stageLabel ω h j).1 ∧ episodeAction (ω i) h = (stageLabel ω h j).2 := by
    simp [stageLabel, Prod.mk.injEq]
  simp only [heq]
  split_ifs with hi
  · have hl : stageLabel ω h i = stageLabel ω h j := heq.mpr hi.2
    simp only [visitRank, rank_count M c₁ c₂ ℓ ω, hl]
  · rw [zero_mul]

private theorem lrW_zero (H t : ℕ) (ht : 0 < t) : VLearning.CCE.lrW H t 0 = 0 := by
  rw [VLearning.CCE.lrW, if_pos rfl]
  apply Finset.prod_eq_zero (i := 1) (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩)
  have : (↑H : ℝ) + 1 ≠ 0 := by positivity
  simp [VLearning.CCE.lr, this]

private def stageError (M : Model S A H) (c₁ c₂ ℓ : ℝ) (ω : Path S A H K)
    (s : Fin (H+1)) (j : Fin K) : ℝ :=
  tableValue (snapshot M c₁ c₂ ℓ ω j.val) s.val ((ω j).2 s) - optimalValue M s.val ((ω j).2 s)

private theorem stageError_last (M : Model S A H) (c₁ c₂ ℓ : ℝ) (ω : Path S A H K) (j : Fin K) :
    stageError M c₁ c₂ ℓ ω (Fin.last H) j = 0 := by
  simp [stageError, tableValue, optimalValue, optimalValueAux]

private def stageCost {L : Type} [DecidableEq L] (H : ℕ) (D : ℝ) (label : Fin K → L) (j : Fin K) : ℝ :=
  if visitRank label j = 0 then H else D / Real.sqrt (visitRank label j)

private theorem stageError_le (M : Model S A H) (c₁ c₂ ℓ : ℝ) (ω : Path S A H K)
    (hc : CoarseBound M c₁ c₂ ℓ ω) (h : Fin H) (j : Fin K) (hℓ : 0 ≤ ℓ) :
    stageError M c₁ c₂ ℓ ω h.castSucc j ≤
      stageCost H (4 * c₂ * Real.sqrt ((H : ℝ)^3 * ℓ)) (stageLabel ω h) j +
        ∑ i, visitWeight H (stageLabel ω h) j i * stageError M c₁ c₂ ℓ ω h.succ i := by
  by_cases ht : visitRank (stageLabel ω h) j = 0
  · have hzero : ∀ i, visitWeight H (stageLabel ω h) j i = 0 := by
      intro i
      unfold visitWeight
      split_ifs with hi
      · have hr : (previous (fun z => stageLabel ω h z = stageLabel ω h j) i.val).card <
            visitRank (stageLabel ω h) j :=
          rank_strict hi.1 (show (fun z => stageLabel ω h z = stageLabel ω h j) i from hi.2)
        omega
      · rfl
    simp only [stageCost, if_pos ht, hzero, zero_mul, Finset.sum_const_zero, add_zero, stageError]
    exact sub_le_self _ (optimalValue_bounds M _ _).1 |>.trans (tableValue_le ..)
  · have hcount := rank_count M c₁ c₂ ℓ ω h j j
    have hpos : 0 < count M c₁ c₂ ℓ ω j.val h (stageLabel ω h j).1 (stageLabel ω h j).2 := by
      rw [← hcount]
      exact Nat.pos_of_ne_zero ht
    have hh := hc j h (stageLabel ω h j).1 (stageLabel ω h j).2 hpos
    unfold errorBase at hh
    rw [lrW_zero H _ hpos, zero_mul, zero_add, visitWeight_sum_eq M c₁ c₂ ℓ ω h j] at hh
    rw [← hcount, Real.sqrt_div (by positivity), ← mul_div_assoc, add_comm] at hh
    rw [stageCost, if_neg ht]
    exact hh


private theorem stageCost_weighted {L : Type} [Fintype L] [DecidableEq L] (label : Fin K → L)
    (D W m : ℝ) (hD : 0 ≤ D) (hW : 0 ≤ W) (hm : 0 ≤ m)
    (w : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j) (hwW : ∀ j, w j ≤ W) (hwm : ∑ j, w j ≤ m) :
    ∑ j, w j * stageCost H D label j ≤
      (Fintype.card L : ℝ) * W * H + 6 * D * Real.sqrt ((Fintype.card L : ℝ) * W * m) := by
  let f := fun l => Finset.univ.filter (fun j => label j = l)
  let r := fun (l : L) (j : Fin K) => (previous (fun i => label i = l) j.val).card
  let mass := fun l => ∑ j ∈ f l, w j
  have hm₀ (l : L) : 0 ≤ mass l := Finset.sum_nonneg fun j _ => hw j
  have hm₁ : ∑ l, mass l = ∑ j, w j := Finset.sum_fiberwise Finset.univ label w
  have hc (l : L) : (∑ j ∈ f l, w j * stageCost H D label j) ≤
      W * H + 6 * D * Real.sqrt (W * mass l) := by
    let s := (f l).filter (fun j => r l j = 0)
    have hcard : s.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro j hj i hi
      have hj' := (Finset.mem_filter.mp hj)
      have hi' := (Finset.mem_filter.mp hi)
      exact rank_injective (fun i => label i = l) (Finset.mem_filter.mp hj'.1).2
        (Finset.mem_filter.mp hi'.1).2 (hj'.2.trans hi'.2.symm)
    have hs : ∑ j ∈ s, w j * H ≤ W * H := calc
      _ ≤ ∑ _ ∈ s, W * H := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hwW j) (by positivity)
      _ = (s.card : ℝ) * (W * H) := by simp
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_right
          (by exact_mod_cast hcard : (s.card : ℝ) ≤ 1) (by positivity : 0 ≤ W * H)
    have hfib (j : Fin K) (hj : j ∈ f l) : visitRank label j = r l j := by
      have he := (Finset.mem_filter.mp hj).2
      simp [visitRank, r, he]
    have hh : (∑ j ∈ f l, w j / Real.sqrt (↑(r l j + 1) : ℝ)) ≤
        3 * Real.sqrt (W * mass l) :=
      weighted_invSqrt w W hw hW hwW _ _ (fun j hj i hi he =>
        rank_injective (fun x => label x = l) (Finset.mem_filter.mp (show j ∈ f l from hj)).2
          (Finset.mem_filter.mp (show i ∈ f l from hi)).2 he)
    calc
      _ ≤ ∑ j ∈ f l, ((if r l j = 0 then w j * H else 0) +
          (Real.sqrt 2 * D) * (w j / Real.sqrt (↑(r l j + 1) : ℝ))) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [stageCost, hfib j hj]
        by_cases hz : r l j = 0
        · simp only [if_pos hz]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity)
            (div_nonneg (hw j) (Real.sqrt_nonneg _)))
        · simp only [if_neg hz, zero_add]
          have hn : (0 : ℝ) < r l j := by exact_mod_cast Nat.pos_of_ne_zero hz
          have hsq : Real.sqrt (↑(r l j + 1) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (r l j) := by
            rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            apply Real.sqrt_le_sqrt
            have ht : (1 : ℝ) ≤ r l j := by exact_mod_cast Nat.pos_of_ne_zero hz
            push_cast
            linarith
          rw [show w j * (D / Real.sqrt ↑(r l j)) = (D * w j) / Real.sqrt ↑(r l j) by ring,
            ← mul_div_assoc]
          apply (div_le_div_iff₀ (Real.sqrt_pos.2 hn) (by positivity)).2
          nlinarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg hD (hw j))]
      _ = (∑ j ∈ s, w j * H) + (Real.sqrt 2 * D) * ∑ j ∈ f l,
          w j / Real.sqrt (↑(r l j + 1) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact (Finset.sum_filter ..).symm
      _ ≤ W * H + 6 * D * Real.sqrt (W * mass l) := by
        have h2 : Real.sqrt 2 ≤ 2 := by
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hD' : 0 ≤ Real.sqrt 2 * D := by positivity
        apply add_le_add hs
        refine (mul_le_mul_of_nonneg_left hh hD').trans ?_
        nlinarith only [mul_le_mul_of_nonneg_right h2
          (show 0 ≤ 3 * D * Real.sqrt (W * mass l) by positivity)]
  have hcs : ∑ l, Real.sqrt (W * mass l) ≤
      Real.sqrt ((Fintype.card L : ℝ) * W * m) := by
    have hh := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset L)
      (fun _ => 1) (fun l => Real.sqrt (W * mass l))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      ] at hh
    have hsq (l : L) := Real.sq_sqrt (mul_nonneg hW (hm₀ l))
    simp_rw [hsq] at hh
    rw [← Real.sqrt_mul (by positivity), ← Finset.mul_sum, hm₁, ← mul_assoc] at hh
    exact hh.trans (Real.sqrt_le_sqrt (by gcongr))
  calc
    _ = ∑ l, ∑ j ∈ f l, w j * stageCost H D label j :=
      (Finset.sum_fiberwise Finset.univ label _).symm
    _ ≤ ∑ l, (W * H + 6 * D * Real.sqrt (W * mass l)) := Finset.sum_le_sum fun l _ => hc l
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        ← Finset.mul_sum, ← mul_assoc (↑(Fintype.card L) : ℝ)]
      gcongr


private theorem propagatedWeights {L : Type} [DecidableEq L] (H : ℕ) (hH : 1 ≤ H)
    (label : Fin K → L) (w : Fin K → ℝ) (W m : ℝ) (hw : ∀ j, 0 ≤ w j)
    (hwW : ∀ j, w j ≤ W) (hwm : ∑ j, w j ≤ m) :
    let w' := fun i => ∑ j, w j * visitWeight H label j i
    (∀ i, 0 ≤ w' i) ∧ (∀ i, w' i ≤ (1 + 1 / (H : ℝ)) * W) ∧ ∑ i, w' i ≤ m := by
  dsimp only
  refine ⟨fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (visitWeight_nonneg label j i), ?_, ?_⟩
  · intro i
    calc
      _ ≤ ∑ j, W * visitWeight H label j i := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hwW j) (visitWeight_nonneg label j i)
      _ = W * ∑ j, visitWeight H label j i := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        rw [mul_comm (1 + 1 / (H : ℝ)) W]
        exact mul_le_mul_of_nonneg_left (visitWeight_col label i hH) (hwW i |>.trans' (hw i))
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hw j) (visitWeight_row label j)).trans hwm

private theorem accumulatedError (M : Model S A H) (c₁ c₂ ℓ : ℝ) (ω : Path S A H K)
    (hc : CoarseBound M c₁ c₂ ℓ ω) (hH : 1 ≤ H) (hc₂ : 0 ≤ c₂) (hl : 0 ≤ ℓ)
    (s : Fin (H+1)) (w : Fin K → ℝ) (W m : ℝ) (hW : 0 ≤ W) (hm : 0 ≤ m)
    (hw : ∀ j, 0 ≤ w j) (hwW : ∀ j, w j ≤ W) (hwm : ∑ j, w j ≤ m) :
    let q := 1 + 1 / (H : ℝ)
    let n := H - s.val
    let D := 4 * c₂ * Real.sqrt ((H : ℝ)^3 * ℓ)
    (∑ j, w j * stageError M c₁ c₂ ℓ ω s j) ≤
      (n : ℝ) * ((S : ℝ) * A * (q ^ n * W) * H +
        6 * D * Real.sqrt ((S : ℝ) * A * (q ^ n * W) * m)) := by
  dsimp only
  let q : ℝ := 1 + 1 / (H : ℝ)
  let D := 4 * c₂ * Real.sqrt ((H : ℝ)^3 * ℓ)
  have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have hD : 0 ≤ D := by positivity
  let F := fun T : ℝ => (S : ℝ) * A * T * H + 6 * D * Real.sqrt ((S : ℝ) * A * T * m)
  have hF : Monotone F := by
    intro b c hbc
    dsimp [F]
    gcongr
  change _ ≤ ((H - s.val : ℕ) : ℝ) * F (q ^ (H - s.val) * W)
  generalize hn : H - s.val = n
  induction n generalizing s w W with
  | zero =>
    have he : s = Fin.last H := Fin.ext (by have hh := s.isLt; simp; omega)
    simp [he, stageError_last]
  | succ n ih =>
    let h : Fin H := ⟨s.val, by omega⟩
    have hcast : h.castSucc = s := Fin.ext rfl
    have hnext : H - h.succ.val = n := by change H - (s.val + 1) = n; omega
    let label := stageLabel ω h
    let w' := fun i => ∑ j, w j * visitWeight H label j i
    obtain ⟨hw'₀, hw'₁, hw'₂⟩ := propagatedWeights H hH label w W m hw hwW hwm
    have hb := ih h.succ w' (q * W) (by positivity) hw'₀ hw'₁ hw'₂ hnext
    have he : q ^ n * (q * W) = q ^ (n + 1) * W := by rw [pow_succ, mul_assoc]
    rw [he] at hb
    have hcost : ∑ j, w j * stageCost H D label j ≤ F W := by
      simpa [F, Fintype.card_prod, Nat.cast_mul] using
        stageCost_weighted label D W m hD hW hm w hw hwW hwm
    have hmono : F W ≤ F (q ^ (n + 1) * W) := hF (le_mul_of_one_le_left hW (one_le_pow₀ hq))
    calc
      _ = ∑ j, w j * stageError M c₁ c₂ ℓ ω h.castSucc j := by rw [hcast]
      _ ≤ ∑ j, w j * (stageCost H D label j +
          ∑ i, visitWeight H label j i * stageError M c₁ c₂ ℓ ω h.succ i) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (stageError_le M c₁ c₂ ℓ ω hc h j hl) (hw j)
      _ = (∑ j, w j * stageCost H D label j) + ∑ i, w' i * stageError M c₁ c₂ ℓ ω h.succ i := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        simp_rw [w', Finset.mul_sum, ← mul_assoc, Finset.sum_mul]
        exact Finset.sum_comm
      _ ≤ F (q ^ (n + 1) * W) + (n : ℝ) * F (q ^ (n + 1) * W) := add_le_add (hcost.trans hmono) hb
      _ = _ := by push_cast; ring


private theorem error_visits (M : Model S A H) (c₁ c₂ ℓ : ℝ) (ω : Path S A H K)
    (hc : CoarseBound M c₁ c₂ ℓ ω) (hH : 1 ≤ H) (hc₂ : 0 ≤ c₂) (hl : 0 ≤ ℓ)
    (h : Fin H) (x : Fin S) (a : Fin A) (k : Fin K) :
    let s := previous (visits ω h x a) k.val
    (∑ j ∈ s, nextError M c₁ c₂ ℓ ω j h) ≤
      3 * (S : ℝ) * A * H^2 + 48 * c₂ * (H : ℝ) *
        Real.sqrt ((H : ℝ)^3 * ℓ) * Real.sqrt ((S : ℝ) * A * s.card) := by
  dsimp only
  let s := previous (visits ω h x a) k.val
  let w := fun j => if j ∈ s then (1 : ℝ) else 0
  have hw : ∀ j, 0 ≤ w j := fun j => by dsimp [w]; split_ifs <;> norm_num
  have hw1 : ∀ j, w j ≤ 1 := fun j => by dsimp [w]; split_ifs <;> norm_num
  have hsum : ∑ j, w j = (s.card : ℝ) := by simp [w, Finset.sum_boole]
  have hb := accumulatedError M c₁ c₂ ℓ ω hc hH hc₂ hl h.succ w 1 s.card zero_le_one
    (by positivity) hw hw1 hsum.le
  dsimp only at hb
  let q : ℝ := 1 + 1 / (H : ℝ)
  let n := H - h.succ.val
  let R := Real.sqrt ((H : ℝ)^3 * ℓ)
  change (∑ j, w j * stageError M c₁ c₂ ℓ ω h.succ j) ≤
    (n : ℝ) * ((S : ℝ) * A * (q ^ n * 1) * H +
      6 * (4 * c₂ * R) * Real.sqrt ((S : ℝ) * A * (q ^ n * 1) * s.card)) at hb
  have hq₁ : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have hn : n ≤ H := Nat.sub_le ..
  have hq : q ^ n ≤ 3 := ((pow_le_pow_right₀ hq₁ hn).trans (by
    simpa [q, one_div] using (Real.one_add_inv_pow_le_exp (n := H)))).trans Real.exp_one_lt_three.le
  have hs : Real.sqrt ((S : ℝ) * A * (q ^ n * 1) * s.card) ≤
      2 * Real.sqrt ((S : ℝ) * A * s.card) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (sq_nonneg (2 : ℝ))]
    apply Real.sqrt_le_sqrt
    rw [show (2 : ℝ)^2 * ((S : ℝ) * A * s.card) = (S : ℝ) * A * 4 * s.card by ring, mul_one]
    gcongr
    exact hq.trans (by norm_num)
  have he : (∑ j, w j * stageError M c₁ c₂ ℓ ω h.succ j) =
      ∑ j ∈ s, nextError M c₁ c₂ ℓ ω j h := by
    rw [show s = Finset.univ.filter (fun j => j ∈ s) by ext; simp, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ s <;> simp [w, hj, stageError, nextError]
  rw [he] at hb
  refine hb.trans ?_
  calc
    _ ≤ (H : ℝ) * ((S : ℝ) * A * 3 * H +
        6 * (4 * c₂ * R) * (2 * Real.sqrt ((S : ℝ) * A * s.card))) := by
      gcongr <;> first | exact_mod_cast hn | simpa only [mul_one] using hq
    _ ≤ _ := by
      change _ ≤ 3 * (S : ℝ) * A * H^2 + 48 * c₂ * (H : ℝ) * R * _
      ring_nf
      rfl


private theorem expectation_bounds (M : Model S A H) (h : Fin H) (x : Fin S) (a : Fin A)
    (f : Fin S → ℝ) (B : ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ B) :
    0 ≤ expectation M h x a f ∧ expectation M h x a f ≤ B := by
  refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg (transition_nonneg M h x a y) (hf y).1, ?_⟩
  calc
    _ ≤ ∑ y, transition M h x a y * B := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hf y).2 (transition_nonneg M h x a y)
    _ = B := by rw [← Finset.sum_mul, transition_sum, one_mul]

private theorem moment_comparison {ι : Type} (s : Finset ι) (u z : ι → ℝ) (B mu nu R : ℝ)
    (ht : 0 < s.card) (hu : ∀ j ∈ s, 0 ≤ u j) (huz : ∀ j ∈ s, u j ≤ z j)
    (hz : ∀ j ∈ s, z j ≤ B) (hmu : mu ∈ Set.Icc 0 B)
    (h₁ : |(∑ j ∈ s, (u j - mu))| ≤ 3 * B * R)
    (h₂ : |(∑ j ∈ s, (u j ^ 2 - nu))| ≤ 3 * B^2 * R) :
    |(nu - mu^2) - ((∑ j ∈ s, z j ^ 2) / s.card - ((∑ j ∈ s, z j) / s.card)^2)| ≤
      (4 * B * (∑ j ∈ s, (z j - u j)) + 9 * B^2 * R) / s.card := by
  let t : ℝ := s.card
  let E := ∑ j ∈ s, (z j - u j)
  have ht₀ : 0 < t := by dsimp [t]; exact_mod_cast ht
  let m := (∑ j ∈ s, z j) / t
  have hm₀ : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun j hj => (hu j hj).trans (huz j hj)) ht₀.le
  have hm₁ : m ≤ B := by
    apply (div_le_iff₀ ht₀).2
    calc
      _ ≤ ∑ _ ∈ s, B := Finset.sum_le_sum hz
      _ = B * t := by simp [t, mul_comm, nsmul_eq_mul]
  have he₁ : |(∑ j ∈ s, z j) - t * mu| ≤ E + 3 * B * R := by
    have heq : (∑ j ∈ s, z j) - t * mu = E + ∑ j ∈ s, (u j - mu) := by
      simp [E, Finset.sum_sub_distrib, t, nsmul_eq_mul]
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add
      (le_of_eq (abs_of_nonneg (Finset.sum_nonneg fun j hj => sub_nonneg.mpr (huz j hj)))) h₁)
  have he₂ : |(∑ j ∈ s, z j^2) - t * nu| ≤ 2 * B * E + 3 * B^2 * R := by
    let E₂ := ∑ j ∈ s, (z j^2 - u j^2)
    have heq : (∑ j ∈ s, z j^2) - t * nu = E₂ + ∑ j ∈ s, (u j^2 - nu) := by
      simp [E₂, Finset.sum_sub_distrib, t, nsmul_eq_mul]
    rw [heq]
    refine (abs_add_le _ _).trans (add_le_add ?_ h₂)
    rw [abs_of_nonneg (Finset.sum_nonneg fun j hj =>
      sub_nonneg.mpr (pow_le_pow_left₀ (hu j hj) (huz j hj) 2)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [sq_sub_sq]
    have hle : z j + u j ≤ 2 * B := by linarith [huz j hj, hz j hj]
    nlinarith only [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (huz j hj))]
  have hd₁ : |m - mu| ≤ (E + 3 * B * R) / t := by
    have he : m - mu = ((∑ j ∈ s, z j) - t * mu) / t := by
      dsimp [m]
      field_simp
    rw [he, abs_div, abs_of_pos ht₀]
    exact div_le_div_of_nonneg_right he₁ ht₀.le
  have hd₂ : |(∑ j ∈ s, z j^2) / t - nu| ≤ (2 * B * E + 3 * B^2 * R) / t := by
    have he : (∑ j ∈ s, z j^2) / t - nu = ((∑ j ∈ s, z j^2) - t * nu) / t := by field_simp
    rw [he, abs_div, abs_of_pos ht₀]
    exact div_le_div_of_nonneg_right he₂ ht₀.le
  have hb : 0 ≤ B := hmu.1.trans hmu.2
  have hmSq : |m^2 - mu^2| ≤ 2 * B * ((E + 3 * B * R) / t) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hm₀ hmu.1)]
    have hh : m + mu ≤ 2 * B := by linarith [hmu.2]
    exact mul_le_mul hh hd₁ (abs_nonneg _) (by positivity)
  change |(nu - mu^2) - ((∑ j ∈ s, z j^2) / t - m^2)| ≤ _
  rw [show (nu - mu^2) - ((∑ j ∈ s, z j^2) / t - m^2) =
    (m^2 - mu^2) - ((∑ j ∈ s, z j^2) / t - nu) by ring]
  refine (abs_sub _ _).trans ((add_le_add hmSq hd₂).trans_eq ?_)
  change 2 * B * ((E + 3 * B * R) / t) + (2 * B * E + 3 * B^2 * R) / t = _
  ring


private theorem radius_arithmetic (S A H t : ℕ) (ℓ c₂ : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A)
    (hH : 1 ≤ H) (ht : 0 < t) (hl : 1/4 ≤ ℓ) (hc₂ : 0 ≤ c₂) :
    (4 * (H : ℝ) * (3 * S * A * (H : ℝ)^2 + 48 * c₂ * H *
        Real.sqrt ((H : ℝ)^3 * ℓ) * Real.sqrt ((S : ℝ) * A * t)) +
      9 * (H : ℝ)^2 * Real.sqrt (t * ℓ)) / t ≤ (40 + 192 * c₂) * varianceRadius S A H ℓ t := by
  have hs : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have ha : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hh : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hl' : 0 ≤ ℓ := by linarith
  let L := (S : ℝ) * A * Real.sqrt ((H : ℝ)^7 * ℓ)
  let R := Real.sqrt ((H : ℝ)^7 * S * A * ℓ / t)
  have hL : 0 ≤ L := by positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have h₁ : (H : ℝ)^3 ≤ 2 * Real.sqrt ((H : ℝ)^7 * ℓ) := by
    have hsqrt := Real.sq_sqrt (show 0 ≤ (H : ℝ)^7 * ℓ by positivity)
    have hprod : 1 ≤ 4 * (H : ℝ) * ℓ := by
      have hp := mul_le_mul (show (1 : ℝ) ≤ H from hh) (show (1 : ℝ) ≤ 4 * ℓ by linarith)
        (by norm_num) (by positivity)
      nlinarith only [hp]
    have hm := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (H : ℝ)^6 by positivity)
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    nlinarith only [hm, hsqrt]
  have hmain : (H : ℝ)^2 * Real.sqrt ((H : ℝ)^3 * ℓ) *
      Real.sqrt ((S : ℝ) * A * t) = (t : ℝ) * R := by
    calc
      _ = Real.sqrt (((H : ℝ)^2)^2 * ((H : ℝ)^3 * ℓ) * ((S : ℝ) * A * t)) := by
        symm
        rw [Real.sqrt_mul (show 0 ≤ ((H : ℝ)^2)^2 * ((H : ℝ)^3 * ℓ) by positivity),
          Real.sqrt_mul (sq_nonneg ((H : ℝ)^2)), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt ((t : ℝ)^2 * ((H : ℝ)^7 * S * A * ℓ / t)) := by
        congr 1
        field_simp
      _ = _ := by
        rw [Real.sqrt_mul (sq_nonneg (t : ℝ)), Real.sqrt_sq ht'.le]
  have hnoise : (H : ℝ)^2 * Real.sqrt (t * ℓ) ≤ (t : ℝ) * R := by
    calc
      _ = Real.sqrt (((H : ℝ)^2)^2 * (t * ℓ)) := by
        symm
        rw [Real.sqrt_mul (sq_nonneg ((H : ℝ)^2)), Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt ((t : ℝ)^2 * ((H : ℝ)^7 * S * A * ℓ / t)) := by
        apply Real.sqrt_le_sqrt
        have he : (↑t : ℝ)^2 * ((H : ℝ)^7 * S * A * ℓ / t) =
            (((H : ℝ)^2)^2 * (t * ℓ)) * ((H : ℝ)^3 * S * A) := by field_simp <;> ring
        rw [he]
        exact le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hh) hs) ha)
      _ = _ := by
        rw [Real.sqrt_mul (sq_nonneg (t : ℝ)), Real.sqrt_sq ht'.le]
  change _ ≤ (40 + 192 * c₂) * (L / t + R)
  apply (div_le_iff₀ ht').2
  have he : (40 + 192 * c₂) * (L / t + R) * t = (40 + 192 * c₂) * (L + t * R) := by
    field_simp <;> ring
  rw [he]
  have ha₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 12 * (S : ℝ) * A by positivity)
  have ha₂ := mul_le_mul_of_nonneg_left hnoise (show (0 : ℝ) ≤ 9 by norm_num)
  have ha₃ := congrArg (fun z : ℝ => 192 * c₂ * z) hmain
  dsimp [L] at *
  nlinarith only [ha₁, ha₂, ha₃, hL, mul_nonneg hc₂ hL, mul_nonneg ht'.le hR]

private theorem variance_on_good_path (M : Model S A H) (c₁ c₂ ℓ : ℝ) (v : Path S A H K)
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H) (hl : 1/4 ≤ ℓ) (hc₂ : 0 ≤ c₂) (k : Fin K)
    (hg : ∀ (h : Fin H) (x : Fin S) (a : Fin A) (d : Fin 2),
      let f := fun y => optimalValue M (h.val + 1) y ^ (d.val + 1)
      let n := (previous (visits v h x a) k.val).card
      |centeredTotal M h x a f k.val v| ≤ 3 * (H : ℝ)^(d.val + 1) * Real.sqrt (n * ℓ))
    (hc : CoarseBound M c₁ c₂ ℓ v)
    (ho : ∀ (j : Fin K), j.val < k.val → ∀ (h : Fin H) (x : Fin S) (a : Fin A),
      0 ≤ (snapshot M c₁ c₂ ℓ v j.val).Q h x a - optimalQ M h x a)
    (h : Fin H) (x : Fin S) (a : Fin A) :
    let ys := (snapshot M c₁ c₂ ℓ v k.val).observations h x a
    0 < ys.length →
    |variance M h x a (optimalValue M (h.val+1)) - empiricalVariance ys| ≤
      (40 + 192 * c₂) * varianceRadius S A H ℓ ys.length := by
  let u := fun j : Fin K => optimalValue M (h.val + 1) ((v j).2 h.succ)
  let z := fun j : Fin K => tableValue (snapshot M c₁ c₂ ℓ v j.val) (h.val + 1) ((v j).2 h.succ)
  let s := previous (visits v h x a) k.val
  let ys := (snapshot M c₁ c₂ ℓ v k.val).observations h x a
  change 0 < ys.length → _
  intro ht
  have hlen : ys.length = s.card := (obs_count_sum M c₁ c₂ ℓ v h x a id k.val k.isLt.le).1
  have hne : ys ≠ [] := by intro he; simp [he] at ht
  have hs₁ : ys.sum = ∑ j ∈ s, z j := by
    simpa only [List.map_id_fun, id_eq] using (obs_count_sum M c₁ c₂ ℓ v h x a id k.val k.isLt.le).2
  have hs₂ : (ys.map (fun y => y ^ 2)).sum = ∑ j ∈ s, z j ^ 2 :=
    (obs_count_sum M c₁ c₂ ℓ v h x a (· ^ 2) k.val k.isLt.le).2
  change |variance M h x a (optimalValue M (h.val+1)) - empiricalVariance ys| ≤ _
  rw [empiricalVariance, if_neg hne, hs₁, hs₂, hlen, variance]
  have huu (j : Fin K) (_ : j ∈ s) : 0 ≤ u j := (optimalValue_bounds M _ _).1
  have huz (j : Fin K) (hj : j ∈ s) : u j ≤ z j :=
    optimalValue_le_tableValue M _ (fun i x' a' => sub_nonneg.mp (ho j (mem_previous.mp hj).1 i x' a')) _ _
  have hzz (j : Fin K) (_ : j ∈ s) : z j ≤ H := tableValue_le ..
  have hmu := expectation_bounds M h x a (optimalValue M (h.val+1)) H (optimalValue_bounds M _)
  have h₁ := hg h x a 0
  have h₂ := hg h x a 1
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, pow_one, centeredTotal] at h₁ h₂
  refine (moment_comparison s u z H _ _ _ (hlen ▸ ht) huu huz hzz hmu h₁ h₂).trans ?_
  have herr := error_visits M c₁ c₂ ℓ v hc hH hc₂ (by linarith) h x a k
  change (∑ j ∈ s, (z j - u j)) ≤ _ at herr
  refine (div_le_div_of_nonneg_right (add_le_add_left ?_ _ ) (by positivity)).trans
    (radius_arithmetic S A H s.card ℓ c₂ hS hA hH (hlen ▸ ht) hl hc₂)
  exact mul_le_mul_of_nonneg_left herr (by positivity)


private theorem log_confidence (S A H K : ℕ) (p : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 1 ≤ H)
    (hK : 2 ≤ K) (hp : 0 < p) (hp₁ : p < 1) :
    let ℓ := iota S A H K p
    1/4 ≤ ℓ ∧ (4 * (H : ℝ) * S * A * K) * Real.exp (-4 * ℓ) ≤ p / K := by
  dsimp only
  let N := (S : ℝ) * A * (K * H)
  have hs : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have ha : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hh : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hk : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hnK : (K : ℝ) ≤ N := by
    change (K : ℝ) ≤ (S : ℝ) * A * (K * H)
    calc
      (K : ℝ) = 1 * 1 * (K * 1) := by ring
      _ ≤ _ := by gcongr
  have hn : 2 ≤ N := hk.trans hnK
  have hn₀ : 0 < N := by linarith
  have hr : N ≤ N / p := (le_div_iff₀ hp).2 (mul_le_of_le_one_right hn₀.le hp₁.le)
  change 1 / 4 ≤ Real.log (N / p) ∧ (4 * (H : ℝ) * S * A * K) *
    Real.exp (-4 * Real.log (N / p)) ≤ p / K
  constructor
  · exact (by linarith [Real.log_two_gt_d9] : 1 / 4 ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) (hn.trans hr))
  · rw [show -4 * Real.log (N / p) = -(4 * Real.log (N / p)) by ring, Real.exp_neg,
      show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hKr : (0 : ℝ) < K := by linarith
    have hpow : 4 * (K : ℝ) * p^3 ≤ N^3 := by
      have h₁ : 4 * (K : ℝ) ≤ N^3 := by
        have hn2 : (4 : ℝ) ≤ N^2 := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_left hn2 hn₀.le, hnK]
      have h₂ : p^3 ≤ 1 := by simpa using pow_le_pow_left₀ hp.le hp₁.le 3
      exact (mul_le_of_le_one_right (by positivity) h₂).trans h₁
    have he : 4 * (H : ℝ) * S * A * K = 4 * N := by dsimp [N]; ring
    push_cast
    rw [he, div_pow, inv_div]
    apply (le_div_iff₀ hKr).2
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < N ^ 4)).2
    nlinarith only [mul_le_mul_of_nonneg_right hpow (show 0 ≤ p * N by positivity)]

end JinQLearning.Bernstein

theorem solution :
    ∀ c₂ : ℝ, 0 < c₂ → ∃ c : ℝ, 0 < c ∧ ∀ c₁ : ℝ, 0 < c₁ →
    ∀ (S A H K : ℕ) [NeZero S] [NeZero A] [NeZero H] [NeZero K],
    ∀ (M : Model S A H) (p : ℝ), 0 < p → p < 1 →
    ∀ (start : StartRule S A H) (tie : TieRule S A H),
    ∀ k : Fin K,
    let ℓ := iota S A H K p
    1 - p / K ≤ probability (K := K) M c₁ c₂ ℓ start tie (fun ω =>
      (CoarseBound M c₁ c₂ ℓ ω ∧
        ∀ (j : Fin K), j.val < k.val → ∀ (h : Fin H) (x : Fin S) (a : Fin A),
          0 ≤ (snapshot M c₁ c₂ ℓ ω j.val).Q h x a - optimalQ M h x a) →
      ∀ (h : Fin H) (x : Fin S) (a : Fin A),
        let ys := (snapshot M c₁ c₂ ℓ ω k.val).observations h x a
        0 < ys.length →
        |variance M h x a (optimalValue M (h.val + 1)) - empiricalVariance ys| ≤
          c * varianceRadius S A H ℓ ys.length) := by
  intro c₂ hc₂
  refine ⟨40 + 192 * c₂, by positivity, ?_⟩
  intro c₁ hc₁ S A H K _ _ _ _ M p hp hp₁ start tie k
  dsimp only
  let ℓ := iota S A H K p
  have hS : 1 ≤ S := Nat.pos_of_ne_zero (NeZero.ne S)
  have hA : 1 ≤ A := Nat.pos_of_ne_zero (NeZero.ne A)
  have hH : 1 ≤ H := Nat.pos_of_ne_zero (NeZero.ne H)
  by_cases hK : 2 ≤ K
  · obtain ⟨hℓ, hp'⟩ := log_confidence S A H K p hS hA hH hK hp hp₁
    have hprob := optimalSample_good M c₁ c₂ ℓ start tie hH (by linarith) k
    refine (sub_le_sub_left hp' 1).trans (hprob.trans ?_)
    apply probability_mono M c₁ c₂ ℓ start tie
    intro v hv hcoarse h x a
    exact variance_on_good_path M c₁ c₂ ℓ v hS hA hH hℓ hc₂.le k hv hcoarse.1 hcoarse.2 h x a
  · have hk : k.val = 0 := by have := k.isLt; omega
    have ha : ∀ ω : Path S A H K, ∀ h x a,
        ((snapshot M c₁ c₂ ℓ ω k.val).observations h x a).length = 0 := by
      intro ω h x a
      simp [hk, snapshot, pastEpisodes, replay, initialTables]
    have hle : 1 - p / (K : ℝ) ≤ 1 := sub_le_self _ (by positivity)
    refine hle.trans ?_
    rw [← pathMass_sum M c₁ c₂ ℓ start tie K] 
    apply le_of_eq
    unfold probability
    apply Finset.sum_congr rfl
    intro ω _
    symm
    apply if_pos
    intro _ h x a
    change 0 < ((snapshot M c₁ c₂ ℓ ω k.val).observations h x a).length → _
    rw [ha ω h x a]
    exact fun h => (Nat.lt_irrefl _ h).elim
