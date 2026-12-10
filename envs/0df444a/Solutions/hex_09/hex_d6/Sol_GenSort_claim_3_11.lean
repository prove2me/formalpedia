-- Prove2me | solution 1 for GenSort.claim_3_11
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:25:09.104836+00:00
-- url     : https://prove2.me/submissions/fa4315c1-a900-4c9c-a209-3a6e7e573b1c

import Mathlib
import Definitions.hex_1d.hex_6f.Def_GenSort_phasePMF
import Definitions.hex_6d.hex_7c.Def_GenSort_TieRules_Valid
import Definitions.hex_9d.hex_f2.Def_GenSort_AgreesOn
import Definitions.hex_b4.hex_ad.Def_GenSort_tPar

/- Khanna, Putterman and Song, §3.5, Claim 3.11.
   Count queries on every supported path, including the early returns. -/

open GenSort Finset

private lemma queried {L R : Type*} {s d : ℕ} (E : Finset (L × R))
    [DecidableEq R] (deg : ∀ v, (E.filter fun e => e.2 = v).card ≤ d)
    (S : Fin s → R) :
    (E.filter fun e => ∃ i, e.2 = S i).card ≤ s*d := by
  classical
  have sub : (E.filter fun e => ∃ i, e.2 = S i) ⊆
      univ.biUnion (fun i => E.filter fun e => e.2 = S i) := by
    intro e he
    obtain ⟨h,i,eq⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨h,eq⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s := univ) (fun i _ => deg (S i))

private noncomputable def budget (n d : ℕ) := passSamples n d + sPar n d * d

private lemma one_pass {n d : ℕ} {L R : Type*} [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (ℓ : L → Fin n) (r : R → Fin n) (π : Equiv.Perm (Fin n))
    (ρ : TieRules L R (sPar n d))
    (deg : ∀ v, (E.filter fun e => e.2 = v).card ≤ d)
    (o : Finset (L × R) × ℕ) (h : o ∈ (passPMF E ℓ r π d ρ).support) :
    o.1 ⊆ E ∧ o.2 ≤ budget n d := by
  unfold passPMF at h
  split at h
  · rw [PMF.support_map] at h
    obtain ⟨y,_,rfl⟩ := h
    unfold passOutcome budget
    dsimp only
    split
    · refine ⟨sdiff_subset, Nat.add_le_add_left ?_ _⟩
      exact queried E deg _
    · exact ⟨Subset.refl _, Nat.le_add_right _ _⟩
  · rw [PMF.support_pure] at h
    obtain rfl : o = (E,0) := h
    exact ⟨Subset.refl _, Nat.zero_le _⟩

private lemma rounds {n d : ℕ} {L R : Type*} [DecidableEq L] [DecidableEq R]
    (ℓ : L → Fin n) (r : R → Fin n) (π : Equiv.Perm (Fin n))
    (ρ : TieRules L R (sPar n d)) (k : ℕ) (E : Finset (L × R))
    (deg : ∀ v, (E.filter fun e => e.2 = v).card ≤ d)
    (o : Finset (L × R) × ℕ) (h : o ∈ (passesPMF ℓ r π d ρ k E).support) :
    o.2 ≤ k * budget n d := by
  induction k generalizing o E with
  | zero =>
    rw [passesPMF,PMF.support_pure] at h
    obtain rfl : o = (E,0) := h
    simp
  | succ k ih =>
    rw [passesPMF,PMF.mem_support_bind_iff] at h
    obtain ⟨p,hp,ho⟩ := h
    rw [PMF.support_map] at ho
    obtain ⟨q,hq,rfl⟩ := ho
    obtain ⟨inc,cost⟩ := one_pass E ℓ r π ρ deg p hp
    have deg' : ∀ v, (p.1.filter fun e => e.2 = v).card ≤ d :=
      fun v => (card_le_card (filter_subset_filter _ inc)).trans (deg v)
    rw [Nat.succ_mul,add_comm]
    exact Nat.add_le_add cost (ih p.1 deg' q hq)

private lemma total_budget {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n) :
    ((2 * k0 n + ⌈Real.logb 2 n⌉₊ * budget n d : ℕ) : ℝ) ≤
      2^37 * (n:ℝ) * Real.logb 2 n ^ 3 := by
  let l := Real.logb 2 n
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hd0 : (0:ℝ) < d := by positivity
  have hd' : (d:ℝ) ≤ n := by exact_mod_cast hdn
  have hl : 1 ≤ l := by
    unfold l Real.logb
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
      (by simpa using Real.log_le_log (by norm_num) hn2)
  have hl0 : 0 < l := by linarith
  have nl : (n:ℝ) ≤ n * l := le_mul_of_one_le_right hn0.le hl
  have nl2 : (n:ℝ) * l ≤ n * l ^2 := by
    rw [sq,← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hl
  have nl3 : 1 ≤ (n:ℝ) * l ^3 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hl)
  have s : (sPar n d:ℝ) * d ≤ 2^19 * n * l := by
    have h : (sPar n d:ℝ) < 2^18 * n * l / d + 1 := Nat.ceil_lt_add_one (by positivity)
    have h' := mul_lt_mul_of_pos_right h hd0
    rw [add_mul,div_mul_cancel₀ _ hd0.ne'] at h'
    linarith
  have m : (mPar n d:ℝ) * d ≤ 2^30 * n * l^2 := by
    have h : (mPar n d:ℝ) < 2^10 * sPar n d * l + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [mul_lt_mul_of_pos_right h hd0, mul_le_mul_of_nonneg_right s hl0.le,
      hd',nl,nl2,hn0]
  have b : (budget n d : ℝ) ≤ 2^35 * n * l^2 := by
    unfold budget passSamples
    push_cast
    nlinarith only [s,m,nl2,nl,hn0]
  have c : (k0 n : ℝ) < 2^32 * n * l^3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have r : (⌈l⌉₊ : ℝ) ≤ 2*l := by linarith [Nat.ceil_lt_add_one hl0.le]
  push_cast
  change 2 * (k0 n : ℝ) + ↑⌈l⌉₊ * ↑(budget n d) ≤ 2^37 * n * l^3
  nlinarith only [c,nl3,mul_le_mul r b (Nat.cast_nonneg _) (by positivity)]
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n)))
    (hFG : (↑F : Set (Sym2 (Fin n))) ⊆ G.edgeSet)
    (hf : (2 : ℝ) ^ 24 * n * Real.logb 2 n ^ 2 < F.card) (π : Equiv.Perm (Fin n)) (σr : (Fin (k0 n) → F) → Equiv.Perm (Fin n))
    (hσr : ∀ x i, AgreesOn π (σr x) (x i : Sym2 (Fin n)))
    (spr : (σ : Equiv.Perm (Fin n)) → Split F σ (dPar n F.card))
    (ρ : TieRules (Fin n × Fin n) (Fin n × Fin n) (sPar n (dPar n F.card)))
    (hρ : ρ.Valid Prod.fst Prod.fst π (tPar n (dPar n F.card))),
    ∀ o ∈ (phasePMF F π σr spr ρ).support, (o.queries : ℝ) ≤ C * n * Real.logb 2 n ^ 3 := by
  refine ⟨2^37, by positivity, ?_⟩
  intro n G F hFG hf π σr _ spr ρ _ o ho
  classical
  have edges : F.card ≤ n.choose 2 := by
    have sub : F ⊆ G.edgeFinset := fun _ he => SimpleGraph.mem_edgeFinset.mpr (hFG he)
    simpa using (card_le_card sub).trans (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))
  have pos : 0 < (F.card : ℝ) := lt_of_le_of_lt (by positivity) hf
  have hn : 2 ≤ n := by
    by_contra! h
    rw [Nat.choose_eq_zero_of_lt h] at edges
    exact (Nat.ne_of_gt (show 0 < F.card by exact_mod_cast pos)) (by omega)
  have hn0 : 0 < (n:ℝ) := by positivity
  let d := dPar n F.card
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have hdn : d ≤ n := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hn0).mpr
    have h := edges.trans (Nat.choose_le_pow n 2)
    rw [sq] at h
    exact_mod_cast h
  refine le_trans (Nat.cast_le.mpr ?_) (total_budget hn hd hdn)
  unfold phasePMF at ho
  split at ho
  · rw [PMF.mem_support_bind_iff] at ho
    obtain ⟨x,_,hx⟩ := ho
    split at hx
    · rw [PMF.mem_support_bind_iff] at hx
      obtain ⟨z,_,hz⟩ := hx
      rw [PMF.support_map] at hz
      obtain ⟨w,hw,rfl⟩ := hz
      apply Nat.add_le_add_left
      refine rounds Prod.fst Prod.fst π ρ _ _ ?_ w hw
      rintro ⟨u,j⟩
      refine (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ?_
      unfold Hedges
      rw [filter_image]
      refine card_image_le.trans ?_
      simpa only [Prod.mk.injEq] using (spr (σr x)).rc_card u j
    · rw [PMF.support_pure] at hx
      simp only [Set.mem_singleton_iff] at hx
      subst o
      dsimp
      omega
  · rw [PMF.support_pure] at ho
    simp only [Set.mem_singleton_iff] at ho
    subst o
    exact Nat.zero_le _
