-- Prove2me | solution 1 for BlockchainTFM.lemma_EC_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:10.572968+00:00
-- url     : https://prove2.me/submissions/cde851c6-dd98-46d4-b022-80b2dbba7321

import Mathlib
import Definitions.hex_a0.hex_25.Def_BlockchainTFM_Sampling

open BlockchainTFM

-- After drawing j, number the remaining items in order, skipping j.
private def prependDraw {n t : ℕ} (j : Fin (n + 1)) (s : Fin t ↪ Fin n) :
    Fin (t + 1) ↪ Fin (n + 1) :=
  Fin.Embedding.cons (s.trans j.succAboveEmb) (a := j)
    (by rintro ⟨u, hu⟩; exact j.succAbove_ne (s u) hu)

private lemma prependDraw_zero {n t : ℕ} (j : Fin (n + 1)) (s : Fin t ↪ Fin n) :
    prependDraw j s 0 = j := rfl

private lemma prependDraw_succ {n t : ℕ} (j : Fin (n + 1)) (s : Fin t ↪ Fin n) (u : Fin t) :
    prependDraw j s u.succ = j.succAbove (s u) := rfl

private noncomputable def drawEquiv (n t : ℕ) :
    (Fin (n + 1) × (Fin t ↪ Fin n)) ≃ (Fin (t + 1) ↪ Fin (n + 1)) :=
  Equiv.ofBijective (fun p => prependDraw p.1 p.2) (by
    constructor
    · rintro ⟨j, s⟩ ⟨l, q⟩ h
      have h0 : j = l := congrArg (fun r : Fin (t + 1) ↪ Fin (n + 1) => r 0) h
      subst l
      have hs : s = q := by
        apply Function.Embedding.ext
        intro u
        apply Fin.succAbove_right_injective (p := j)
        exact congrArg (fun r : Fin (t + 1) ↪ Fin (n + 1) => r u.succ) h
      rw [hs]
    · intro r
      have hex : ∀ u : Fin t, ∃ v, (r 0).succAbove v = r u.succ :=
        fun u => Fin.exists_succAbove_eq (r.injective.ne u.succ_ne_zero)
      choose g hg using hex
      have hinj : Function.Injective g := by
        intro u v huv
        apply Fin.succ_injective t
        apply r.injective
        rw [← hg, ← hg, huv]
      refine ⟨(r 0, ⟨g, hinj⟩), Function.Embedding.ext ?_⟩
      intro u
      cases u using Fin.cases with
      | zero => rfl
      | succ v => exact hg v)

private lemma sum_draws {n t : ℕ} (F : (Fin (t + 1) ↪ Fin (n + 1)) → ℝ) :
    ∑ r, F r = ∑ j : Fin (n + 1), ∑ s : Fin t ↪ Fin n, F (prependDraw j s) := by
  rw [← (drawEquiv n t).sum_comp F, Fintype.sum_prod_type]
  rfl

private lemma seqProb_prepend {n t : ℕ} (w : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (s : Fin t ↪ Fin n) :
    seqProb w (prependDraw j s) = w j / (∑ i, w i) * seqProb (w ∘ j.succAbove) s := by
  unfold seqProb
  rw [Fin.prod_univ_succ]
  simp only [prependDraw_zero, prependDraw_succ, Fin.not_lt_zero, Finset.filter_false,
    Finset.sum_empty, sub_zero, Function.comp_apply]
  congr 1
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Finset.sum_filter,
    Fin.sum_univ_succ (fun v => if v < u.succ then w (prependDraw j s v) else 0),
    Finset.sum_filter]
  simp only [Fin.succ_pos, if_true, prependDraw_zero, prependDraw_succ,
    Fin.succ_lt_succ_iff]
  rw [Fin.sum_univ_succAbove w j, add_sub_add_left_eq_sub]

-- An item earns reward f when it appears; the indicator of a single item
-- recovers its inclusion probability since sequences are injective.
private noncomputable def roundReward {n : ℕ} (t : ℕ) (w f : Fin n → ℝ) : ℝ :=
  ∑ s : Fin (t + 1) ↪ Fin n, seqProb w s * f (s (Fin.last t))

private noncomputable def reward {n : ℕ} (k : ℕ) (w f : Fin n → ℝ) : ℝ :=
  ∑ t ∈ Finset.range k, roundReward t w f

private lemma roundReward_zero {n : ℕ} (w f : Fin (n + 1) → ℝ) :
    roundReward 0 w f = ∑ j, w j / (∑ i, w i) * f j := by
  unfold roundReward
  rw [sum_draws]
  simp only [seqProb_prepend, Fin.last_zero, prependDraw_zero]
  simp [seqProb]

private lemma roundReward_succ {n : ℕ} (t : ℕ) (w f : Fin (n + 1) → ℝ) :
    roundReward (t + 1) w f =
      ∑ j, w j / (∑ i, w i) * roundReward t (w ∘ j.succAbove) (f ∘ j.succAbove) := by
  unfold roundReward
  rw [sum_draws]
  simp only [seqProb_prepend, ← Fin.succ_last, prependDraw_succ, Function.comp_apply,
    Finset.mul_sum, mul_assoc]

private lemma reward_step {n : ℕ} (k : ℕ) (w f : Fin (n + 1) → ℝ)
    (hw : ∀ j, 0 < w j) :
    (∑ i, w i) * reward (k + 1) w f =
      ∑ j, w j * (reward k (w ∘ j.succAbove) (f ∘ j.succAbove) + f j) := by
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
  unfold reward
  rw [Finset.sum_range_succ', roundReward_zero]
  simp_rw [roundReward_succ]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← mul_add, ← mul_assoc, mul_div_cancel₀ _ hW.ne']

private lemma reward_le_succ {n : ℕ} (k : ℕ) (w f : Fin n → ℝ)
    (hw : ∀ j, 0 < w j) (hf : ∀ j, 0 ≤ f j) :
    reward k w f ≤ reward (k + 1) w f := by
  unfold reward
  rw [Finset.sum_range_succ]
  apply le_add_of_nonneg_right
  unfold roundReward
  refine Finset.sum_nonneg fun s _ => mul_nonneg ?_ (hf _)
  unfold seqProb
  refine Finset.prod_nonneg fun u _ => div_nonneg (hw _).le (sub_nonneg.mpr ?_)
  rw [← Finset.sum_map _ s w]
  exact Finset.sum_le_univ_sum_of_nonneg (fun j => (hw j).le)

private lemma reward_insert {n : ℕ} (k : ℕ) (w f : Fin (n + 1) → ℝ)
    (hw : ∀ j, 0 < w j) (hf : ∀ j, 0 ≤ f j) (hlast : f (Fin.last n) = 0) :
    reward k w f ≤ reward k (w ∘ Fin.castSucc) (f ∘ Fin.castSucc) := by
  induction k generalizing n with
  | zero => simp [reward]
  | succ k ih =>
    cases n with
    | zero =>
      have hz : ∀ j, f j = 0 :=
        fun j => (congrArg f (show j = Fin.last 0 by omega)).trans hlast
      simp [reward, roundReward, Function.comp_def, hz]
    | succ n =>
      have hW : 0 < ∑ i, w i := Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
      apply le_of_mul_le_mul_left _ hW
      rw [reward_step k w f hw, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc w, add_mul]
      erw [reward_step k (w ∘ Fin.castSucc) (f ∘ Fin.castSucc) (fun j => hw j.castSucc)]
      apply add_le_add
      · refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j.castSucc).le
        have h := ih (w ∘ j.castSucc.succAbove) (f ∘ j.castSucc.succAbove)
          (fun _ => hw _) (fun _ => hf _) (by
            rw [Function.comp_apply, Fin.succAbove_ne_last_last j.castSucc_ne_last, hlast])
        refine add_le_add ?_ le_rfl
        simpa only [Function.comp_def, Fin.castSucc_succAbove_castSucc] using h
      · rw [hlast, add_zero, Fin.succAbove_last]
        exact mul_le_mul_of_nonneg_left
          (reward_le_succ k _ _ (fun j => hw j.castSucc) (fun j => hf j.castSucc))
          (hw _).le

private lemma reward_indicator {n : ℕ} (k : ℕ) (w : Fin n → ℝ) (i : Fin n) :
    reward k w (fun j => if j = i then 1 else 0) = inclProb k w i := by
  simp [reward, roundReward, inclProb, Finset.sum_filter, mul_ite]

theorem solution {n : ℕ} (k : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ j, 0 < w j) (i : Fin n) :
    inclProb k w (Fin.castSucc i) ≤ inclProb k (fun j : Fin n => w (Fin.castSucc j)) i := by
  have h := reward_insert k w (fun j => if j = i.castSucc then 1 else 0) hw
    (by intro j; split <;> simp) (by simp [i.castSucc_ne_last.symm])
  simpa only [Function.comp_def, Fin.castSucc_inj, reward_indicator] using h
