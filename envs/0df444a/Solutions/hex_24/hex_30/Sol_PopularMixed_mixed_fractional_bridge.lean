-- Prove2me | solution 1 for PopularMixed.mixed_fractional_bridge
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T06:02:29.144423+00:00
-- url     : https://prove2.me/submissions/80f2b0f4-4c07-451b-8003-3e73e6339e82

import Mathlib
import Definitions.hex_27.hex_b5.Def_PopularMixed_Model
import Definitions.hex_d4.hex_09.Def_PopularMixed_Fractional

open PopularMixed

private theorem oneRow {I : Type*} [Fintype I] (q : I → Prop) [DecidablePred q] (f : I → ℝ) (c : ℝ)
    (unique : ∀ i j, q i → q j → i=j) :
    (∑ i, if q i then f i else 0) + (if ∀ i, ¬ q i then c else 0) = c - ∑ i, if q i then c-f i else 0 := by
  classical
  by_cases h : ∃ i, q i
  · obtain ⟨i,hi⟩ := h; have eq j : q j ↔ j=i := ⟨fun hj => unique j i hj hi,fun e => e ▸ hi⟩
    simp_rw [eq]; simp
  · push Not at h; simp [h]

private def baseline {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) := (∑ a, G.voteA x a none) + ∑ b, G.voteB x b none
private def costE {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (a : A) (b : B) := G.voteA x a none + G.voteB x b none + G.wt x a b

private theorem account {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (M : Finset (A × B)) (hm : G.IsMatching M) :
    G.deltaFrac x M = baseline G x - ∑ a, ∑ b, if (a,b) ∈ M then costE G x a b else 0 := by
  classical
  have ra a := oneRow (fun b : B => (a,b) ∈ M) (fun b => G.voteA x a (some b)) (G.voteA x a none)
    (fun i j hi hj => congrArg Prod.snd (hm.2.1 _ hi _ hj rfl))
  have rb b := oneRow (fun a : A => (a,b) ∈ M) (fun a => G.voteB x b (some a)) (G.voteB x b none)
    (fun i j hi hj => congrArg Prod.fst (hm.2.2 _ hi _ hj rfl))
  unfold Instance.deltaFrac Instance.voteAM Instance.voteBM
  simp_rw [Finset.sum_filter,ra,rb,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun b a => if (a,b) ∈ M then G.voteB x b none - G.voteB x b (some a) else 0)]
  unfold baseline; rw [sub_add_sub_comm]; congr 1
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _; by_cases h : (a,b) ∈ M <;> simp [costE,Instance.wt,h] <;> ring

private theorem spent {I : Type*} [Fintype I] (q : I → Prop) [DecidablePred q] (c : ℝ) (nn : 0 ≤ c)
    (unique : ∀ i j, q i → q j → i=j) : (∑ i, if q i then c else 0) ≤ c := by
  classical
  by_cases h : ∃ i, q i
  · obtain ⟨i,hi⟩ := h; have eq j : q j ↔ j=i := ⟨fun hj => unique j i hj hi,fun e => e ▸ hi⟩
    simp_rw [eq]; simp
  · push Not at h; simp [h,nn]

private theorem matchBudget {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (h : G.InP'G x α) : G.InPG x := by
  classical
  refine ⟨h.1,?_⟩; intro M hm
  let u a := α (.inl a) + G.voteA x a none
  let v b := α (.inr b) + G.voteB x b none
  have E a b (hab : (a,b) ∈ M) : costE G x a b ≤ u a + v b := by
    dsimp [costE,u,v]; linarith only [h.2.2.1 a b (hm.1 hab)]
  have ur a := spent (fun b : B => (a,b) ∈ M) (u a) (by dsimp [u]; linarith [h.2.2.2.1 a])
    (fun i j hi hj => congrArg Prod.snd (hm.2.1 _ hi _ hj rfl))
  have vr b := spent (fun a : A => (a,b) ∈ M) (v b) (by dsimp [v]; linarith [h.2.2.2.2 b])
    (fun i j hi hj => congrArg Prod.fst (hm.2.2 _ hi _ hj rfl))
  have bound : (∑ a, ∑ b, if (a,b) ∈ M then costE G x a b else 0) ≤
      (∑ a, ∑ b, if (a,b) ∈ M then u a else 0) + ∑ a, ∑ b, if (a,b) ∈ M then v b else 0 := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro a _; rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro b _; by_cases e : (a,b) ∈ M <;> simp [e,E]
  rw [Finset.sum_comm (f := fun a b => if (a,b) ∈ M then v b else 0)] at bound
  have H := bound.trans (add_le_add (Finset.sum_le_sum (fun a _ => ur a)) (Finset.sum_le_sum (fun b _ => vr b)))
  simp only [u,v,Finset.sum_add_distrib] at H
  have hz := h.2.1; rw [Fintype.sum_sum_type] at hz
  rw [account G x M hm,baseline]; linarith

private theorem classifyRow {I : Type*} (q : I → Prop) (uq : ∀ i j, q i → q j → i=j) :
    (∀ i, ¬q i) ∨ ∃ i, ∀ j, q j ↔ j=i := by
  classical
  by_cases h : ∃ i, q i
  · obtain ⟨i,hi⟩ := h; exact Or.inr ⟨i,fun j => ⟨fun hj => uq j i hj hi,fun he => he ▸ hi⟩⟩
  · exact Or.inl (not_exists.mp h)

private theorem ballot01 {I : Type*} [Fintype I] (q n ok : I → Prop) [DecidablePred q] [DecidablePred n] [DecidablePred ok]
    (r : I → ℕ) (uq : ∀ i j, q i → q j → i=j) (un : ∀ i j, n i → n j → i=j) (hq : ∀ i, q i → ok i) :
    let x := fun i => if q i then (1:ℝ) else 0
    (∑ j ∈ Finset.univ.filter n, ((∑ i ∈ Finset.univ.filter (fun i => ok i ∧ r i < r j), x i) -
      (∑ i ∈ Finset.univ.filter (fun i => ok i ∧ r j < r i), x i) - (1 - ∑ i, x i))) +
      (if ∀ j, ¬n j then ∑ i ∈ Finset.univ.filter ok, x i else 0) =
    (if ∃ i, q i ∧ ∀ j, n j → r i < r j then 1 else 0) - (if ∃ j, n j ∧ ∀ i, q i → r j < r i then 1 else 0) := by
  classical
  dsimp only
  have one (j : I) : (Finset.univ.filter (fun k => k=j)) = {j} := by ext; simp
  rcases classifyRow q uq with q0|⟨i,qi⟩ <;> rcases classifyRow n un with n0|⟨j,nj⟩
  · simp [q0,n0]
  · simp [q0,nj,one]
  · have hi := hq i ((qi i).mpr rfl); simp [qi,n0,hi]
  · have hi := hq i ((qi i).mpr rfl)
    simp_rw [qi,nj]; simp [hi,one,Finset.filter_singleton]; split_ifs <;> simp

private theorem pureVotes {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (M N : Finset (A × B)) (hm : G.IsMatching M) (hn : G.IsMatching N) :
    G.deltaFrac (incid M) N = (G.delta M N : ℝ) := by
  classical
  have ra a : G.voteAM (incid M) a N = (if G.PrefersA a M N then (1:ℝ) else 0) - (if G.PrefersA a N M then 1 else 0) :=
    ballot01 (fun b : B => (a,b) ∈ M) (fun b : B => (a,b) ∈ N) (fun b : B => (a,b) ∈ G.E) (G.rankA a)
      (fun i j hi hj => congrArg Prod.snd (hm.2.1 _ hi _ hj rfl)) (fun i j hi hj => congrArg Prod.snd (hn.2.1 _ hi _ hj rfl)) (fun _ he => hm.1 he)
  have rb b : G.voteBM (incid M) b N = (if G.PrefersB b M N then (1:ℝ) else 0) - (if G.PrefersB b N M then 1 else 0) :=
    ballot01 (fun a : A => (a,b) ∈ M) (fun a : A => (a,b) ∈ N) (fun a : A => (a,b) ∈ G.E) (G.rankB b)
      (fun i j hi hj => congrArg Prod.fst (hm.2.2 _ hi _ hj rfl)) (fun i j hi hj => congrArg Prod.fst (hn.2.2 _ hi _ hj rfl)) (fun _ he => hm.1 he)
  unfold Instance.deltaFrac Instance.delta Instance.phi
  simp only [ra,rb,Finset.sum_sub_distrib, ← Finset.sum_filter,Finset.sum_const,nsmul_one]; push_cast; ring

private theorem incidMG {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (M : Finset (A × B)) (hm : G.IsMatching M) : G.InMG (incid M) := by
  refine ⟨fun a b => by simp [incid]; positivity,fun a b off => if_neg (fun h => off (hm.1 h)),?_,?_⟩
  · intro a; exact spent (fun b : B => (a,b) ∈ M) 1 zero_le_one (fun i j hi hj => congrArg Prod.snd (hm.2.1 _ hi _ hj rfl))
  · intro b; exact spent (fun a : A => (a,b) ∈ M) 1 zero_le_one (fun i j hi hj => congrArg Prod.fst (hm.2.2 _ hi _ hj rfl))

private theorem incidPopular {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (M : Finset (A × B)) (hm : G.IsMatching M) : G.InPG (incid M) ↔ G.IsPopular M := by
  constructor
  · intro h; refine ⟨hm,fun N hn => ?_⟩; exact_mod_cast (pureVotes G M N hm hn ▸ h.2 N hn : (0:ℝ) ≤ G.delta M N)
  · intro h; refine ⟨incidMG G M hm,fun N hn => ?_⟩; rw [pureVotes G M N hm hn]; exact_mod_cast h.2 N hn

section
variable {T : Type*} [Fintype T] (wt : T → ℝ) (unit : ∑ i, wt i = 1) {V : Type*} (X : T → V) (z : V)
private def Respects (f : V → ℝ) := f z = ∑ i, wt i * f (X i)
include unit in
private theorem constR (c : ℝ) : Respects wt X z (fun _ => c) := by simp [Respects,← Finset.sum_mul,unit]
private theorem addR {f g : V → ℝ} (hf : Respects wt X z f) (hg : Respects wt X z g) : Respects wt X z (fun x => f x + g x) := by unfold Respects; simp only [mul_add,Finset.sum_add_distrib]; rw [hf,hg]
private theorem subR {f g : V → ℝ} (hf : Respects wt X z f) (hg : Respects wt X z g) : Respects wt X z (fun x => f x - g x) := by unfold Respects; simp only [mul_sub,Finset.sum_sub_distrib]; rw [hf,hg]
private theorem sumR {I : Type*} (s : Finset I) (f : I → V → ℝ) (h : ∀ i, Respects wt X z (f i)) : Respects wt X z (fun x => ∑ i ∈ s, f i x) := by unfold Respects; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm (s := Finset.univ) (t := s)]; exact Finset.sum_congr rfl fun i _ => h i
private theorem ifR (p : Prop) [Decidable p] {f g : V → ℝ} (hf : Respects wt X z f) (hg : Respects wt X z g) : Respects wt X z (fun x => if p then f x else g x) := by by_cases h:p <;> simp [h, hf, hg]
end

section
variable {A B T : Type*} [Fintype A] [Fintype B] [Fintype T] [DecidableEq A] [DecidableEq B]
variable (G : Instance A B) (w : T → ℝ) (unit : ∑ i, w i = 1) (X : T → A → B → ℝ)
private def bary := fun a b => ∑ i, w i * X i a b
private theorem evalR (a : A) (b : B) : Respects w X (bary w X) (fun x => x a b) := rfl
include unit
private theorem voteLinear (N : Finset (A × B)) : G.deltaFrac (bary w X) N = ∑ i, w i * G.deltaFrac (X i) N := by
  change Respects w X (bary w X) (fun z => G.deltaFrac z N)
  unfold Instance.deltaFrac Instance.voteAM Instance.voteBM Instance.voteA Instance.voteB lrA lrB
  repeat' first | exact evalR .. | exact constR w unit X _ _ | (apply sumR; intro k) | apply ifR | apply subR | apply addR
private theorem mgBary (pos : ∀ i, 0 ≤ w i) (hm : ∀ i, w i ≠ 0 → G.InMG (X i)) : G.InMG (bary w X) := by
  have weighted (i) (p : ℝ → Prop) (zero : p 0) (h : G.InMG (X i) → p (w i)) : p (w i) := by by_cases e : w i = 0; simpa [e] using zero; exact h (hm i e)
  refine ⟨fun a b => Finset.sum_nonneg fun i _ => weighted i (fun v => 0 ≤ v * X i a b) (by simp) (fun H => mul_nonneg (pos i) (H.1 a b)),?_,?_,?_⟩
  · intro a b he; exact Finset.sum_eq_zero fun i _ => weighted i (fun v => v * X i a b = 0) (by simp) (fun H => by simp [H.2.1 _ _ he])
  · intro a; unfold bary; rw [Finset.sum_comm,← unit]; apply Finset.sum_le_sum; intro i _; rw [← Finset.mul_sum]; exact weighted i (fun v => v * (∑ b, X i a b) ≤ v) (by simp) (fun H => by simpa using mul_le_mul_of_nonneg_left (H.2.2.1 a) (pos i))
  · intro b; unfold bary; rw [Finset.sum_comm,← unit]; apply Finset.sum_le_sum; intro i _; rw [← Finset.mul_sum]; exact weighted i (fun v => v * (∑ a, X i a b) ≤ v) (by simp) (fun H => by simpa using mul_le_mul_of_nonneg_left (H.2.2.2 b) (pos i))
end

section
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
private def completeX (x : A → B → ℝ) : Matrix (A ⊕ B) (A ⊕ B) ℝ
  | .inl a, .inr b => x a b
  | .inr b, .inl a => x a b
  | .inl a, .inl j => if a=j then lrA x a else 0
  | .inr b, .inr j => if b=j then lrB x b else 0
private theorem completed (G : Instance A B) (x) (h : G.InMG x) : completeX x ∈ doublyStochastic ℝ (A ⊕ B) := by
  rw [mem_doublyStochastic_iff_sum]; refine ⟨?_,?_,?_⟩
  · intro i j; cases i <;> cases j <;> simp [completeX,lrA,lrB,h.1,sub_nonneg.mpr (h.2.2.1 _),sub_nonneg.mpr (h.2.2.2 _),ite_nonneg]
  · intro i; cases i <;> simp [Fintype.sum_sum_type,completeX,lrA,lrB]
  · intro j; cases j <;> simp [Fintype.sum_sum_type,completeX,lrA,lrB]
private def shadow (G : Instance A B) (σ : Equiv.Perm (A ⊕ B)) := G.E.filter (fun p => σ (.inl p.1) = .inr p.2)
private theorem shadowMatching (G : Instance A B) (σ : Equiv.Perm (A ⊕ B)) : G.IsMatching (shadow G σ) := by
  classical
  refine ⟨Finset.filter_subset ..,?_,?_⟩
  · rintro ⟨a,b⟩ h ⟨_,d⟩ hd rfl; exact Prod.ext rfl (Sum.inr.inj ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp hd).2))
  · rintro ⟨a,b⟩ h ⟨c,_⟩ hc rfl; exact Prod.ext (Sum.inl.inj (σ.injective ((Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp hc).2.symm))) rfl
private theorem permEntries {I : Type*} [Fintype I] [DecidableEq I] (D : Matrix I I ℝ) (hD : D ∈ doublyStochastic ℝ I) :
    ∃ w : Equiv.Perm I → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧ ∀ i j, D i j = ∑ σ, if σ i=j then w σ else 0 := by
  obtain ⟨w,hw,one,repr⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  refine ⟨w,hw,one,fun i j => ?_⟩; rw [← repr]; simp [Matrix.sum_apply,Matrix.smul_apply,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,Option.mem_def,mul_ite]
private theorem fractionalMix (G : Instance A B) (x) (h : G.InMG x) : ∃ L, G.IsMixed L ∧ mixedToFrac L = x := by
  classical
  obtain ⟨w,hw,one,repr⟩ := permEntries _ (completed G x h)
  let L M := ∑ σ, if shadow G σ = M then w σ else 0
  refine ⟨L,⟨fun M => Finset.sum_nonneg (fun σ _ => by split <;> simp [hw]),?_,?_⟩,?_⟩
  · dsimp [L]; rw [Finset.sum_comm]; simpa using one
  · intro M hn; by_contra hh; apply hn; apply Finset.sum_eq_zero; intro σ _; have ne : shadow G σ ≠ M := fun e => hh (e ▸ shadowMatching G σ); simp [ne]
  · funext a b; unfold mixedToFrac; dsimp [L]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have term σ : (∑ M : Finset (A × B), (if shadow G σ = M then w σ else 0) * incid M a b) = if (a,b) ∈ G.E ∧ σ (.inl a) = .inr b then w σ else 0 := by
      rw [Finset.sum_eq_single (shadow G σ) (fun M _ ne => by simp [Ne.symm ne]) (by simp)]; simp [incid,shadow,mul_ite]
    simp_rw [term]; by_cases e : (a,b) ∈ G.E
    · simpa [e,completeX] using (repr (.inl a) (.inr b)).symm
    · simp [e,h.2.1 _ _ e]
end

private theorem gridSlack {I : Type*} [Fintype I] (x : I → ℝ) (g : ∀ i, x i = 0 ∨ x i = 1/2 ∨ x i = 1) (cap : ∑ i, x i ≤ 1) :
    1 - ∑ i, x i = 0 ∨ 1 - ∑ i, x i = 1/2 ∨ 1 - ∑ i, x i = 1 := by
  classical
  let n i : ℕ := if x i=0 then 0 else if x i=1 then 2 else 1
  have eq i : (n i : ℝ) = 2 * x i := by rcases g i with h|h|h <;> norm_num [n,h]
  have eqs : ((∑ i, n i : ℕ) : ℝ) = 2 * ∑ i, x i := by simp [eq,Finset.mul_sum]
  have small : ∑ i, n i ≤ 2 := by exact_mod_cast (show ((∑ i, n i : ℕ) : ℝ) ≤ 2 by linarith)
  have casesN : ∑ i,n i = 0 ∨ ∑ i,n i = 1 ∨ ∑ i,n i = 2 := by omega
  rcases casesN with h|h|h <;> rw [h] at eqs <;> norm_num at eqs <;> first | left; linarith | right;left;linarith | right;right;linarith
private theorem supportPerm {I : Type*} [Fintype I] [DecidableEq I] (D : Matrix I I ℝ) (hD : D ∈ doublyStochastic ℝ I) : ∃ σ : Equiv.Perm I, ∀ i, 0 < D i (σ i) := by
  classical
  obtain ⟨w,hw,one,repr⟩ := permEntries D hD
  obtain ⟨σ,hσ⟩ : ∃ σ, 0 < w σ := by by_contra! hh; have z : ∀ σ, w σ = 0 := fun σ => le_antisymm (hh σ) (hw σ); simp [z] at one
  refine ⟨σ,fun i => ?_⟩; rw [repr]; apply lt_of_lt_of_le hσ; calc
    w σ = (if σ i = σ i then w σ else 0) := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun τ : Equiv.Perm I => if τ i=σ i then w τ else 0) (fun τ _ => by split <;> simp [hw]) (Finset.mem_univ σ)
private theorem twoPerm {I : Type*} [Fintype I] [DecidableEq I] (D : Matrix I I ℝ) (hD : D ∈ doublyStochastic ℝ I)
    (g : ∀ i j, D i j=0 ∨ D i j=1/2 ∨ D i j=1) : ∃ σ τ : Equiv.Perm I, ∀ i j, D i j = ((if σ i=j then 1 else 0) + (if τ i=j then 1 else 0))/2 := by
  classical
  obtain ⟨σ,hs⟩ := supportPerm D hD
  let R : Matrix I I ℝ := fun i j => 2*D i j - (if σ i=j then 1 else 0)
  have hR : R ∈ doublyStochastic ℝ I := by
    rw [mem_doublyStochastic_iff_sum]; refine ⟨?_,?_,?_⟩
    · intro i j; by_cases he : σ i=j
      · subst j; specialize hs i; rcases g i (σ i) with h|h|h <;> dsimp [R] <;> simp only [if_true] <;> linarith
      · simp [R,he,nonneg_of_mem_doublyStochastic hD]
    · intro i; norm_num [R,Finset.sum_sub_distrib,← Finset.mul_sum,sum_row_of_mem_doublyStochastic hD]
    · intro j; norm_num [R,Finset.sum_sub_distrib,← Finset.mul_sum,sum_col_of_mem_doublyStochastic hD,← σ.eq_symm_apply]
  have bit i j : R i j = 0 ∨ R i j=1 := by
    have lo := nonneg_of_mem_doublyStochastic hR (i:=i) (j:=j); have hi := le_one_of_mem_doublyStochastic hR (i:=i) (j:=j)
    dsimp [R] at *; rcases g i j with h|h|h <;> split_ifs at * <;> first | left; linarith | right;linarith
  obtain ⟨τ,ht⟩ := supportPerm R hR
  have isOne i : R i (τ i) = 1 := (bit i _).resolve_left (ne_of_gt (ht i))
  have rb i j : R i j = if τ i=j then 1 else 0 := by
    by_cases e : τ i=j
    · subst j; simp [isOne]
    · rw [if_neg e]; by_contra ne; have hpair := Finset.sum_le_sum_of_subset_of_nonneg (s := {τ i,j}) (t := Finset.univ) (f := R i) (Finset.subset_univ _) (fun k _ _ => nonneg_of_mem_doublyStochastic hR)
      rw [Finset.sum_pair e,isOne,(bit i j).resolve_left ne,sum_row_of_mem_doublyStochastic hR] at hpair; norm_num at hpair
  exact ⟨σ,τ, fun i j => by have h := rb i j; dsimp [R] at h; linarith only [h]⟩

private theorem twoShadows {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (q) (hm : G.InMG q) (hq : IsHalfIntegral q) : ∃ M N, G.IsMatching M ∧ G.IsMatching N ∧ q = mixedToFrac (half M N) := by
  classical
  have g i j : completeX q i j = 0 ∨ completeX q i j = 1/2 ∨ completeX q i j=1 := by
    cases i with
    | inl a => cases j with
               | inr b => exact hq a b
               | inl c => by_cases h : a=c <;> simp [completeX,h]; simpa [lrA] using gridSlack _ (hq c) (hm.2.2.1 c)
    | inr b => cases j with
               | inl a => exact hq a b
               | inr c => by_cases h : b=c <;> simp [completeX,h]; simpa [lrB] using gridSlack _ (fun a => hq a c) (hm.2.2.2 c)
  obtain ⟨σ,τ,he⟩ := twoPerm _ (completed G q hm) g
  refine ⟨_,_,shadowMatching G σ,shadowMatching G τ,?_⟩
  funext a b; simp only [mixedToFrac,half,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have h := he (.inl a) (.inr b); change q a b = _ at h
  by_cases e : (a,b) ∈ G.E
  · by_cases hs : σ (.inl a) = .inr b <;> by_cases ht : τ (.inl a) = .inr b <;> norm_num [incid,shadow,e,hs,ht] at h ⊢ <;> linarith
  · simp [incid,shadow,e,hm.2.1 _ _ e]

theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B) :
    (∀ Λ : Finset (A × B) → ℝ, G.IsMixed Λ →
      (∀ M', G.IsMatching M' → G.deltaMixed Λ M' = G.deltaFrac (mixedToFrac Λ) M') ∧
      (G.IsPopularMixed Λ ↔ G.InPG (mixedToFrac Λ)) ∧
      ∀ w : A → B → ℝ, utility w Λ = ∑ a, ∑ b, w a b * mixedToFrac Λ a b) ∧
    (∀ x : A → B → ℝ, G.InMG x → ∃ Λ, G.IsMixed Λ ∧ mixedToFrac Λ = x) ∧
    ∀ q : A → B → ℝ, G.InMG q → IsHalfIntegral q →
      ∃ M₀ M₁, G.IsMatching M₀ ∧ G.IsMatching M₁ ∧ q = mixedToFrac (half M₀ M₁) := by
  classical
  refine ⟨?_,fractionalMix G,twoShadows G⟩; intro L hl
  have mg : G.InMG (mixedToFrac L) := mgBary G L hl.2.1 incid hl.1 (fun i hi => incidMG G i (hl.2.2 i hi))
  have votes N (hn : G.IsMatching N) : G.deltaMixed L N = G.deltaFrac (mixedToFrac L) N := by
    rw [show mixedToFrac L = bary L incid from rfl,voteLinear _ _ hl.2.1]
    unfold Instance.deltaMixed Instance.phiMixedLeft Instance.phiMixedRight; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro M _
    by_cases h : L M=0
    · simp [h]
    · rw [pureVotes G M N (hl.2.2 M h) hn,Instance.delta]; push_cast; ring
  refine ⟨votes,⟨fun h => ⟨mg,fun N hn => votes N hn ▸ h.2 N hn⟩,fun h => ⟨hl,fun N hn => (votes N hn).symm ▸ h.2 N hn⟩⟩,?_⟩
  intro w
  have single M : matchingUtility w M = ∑ a, ∑ b, w a b * incid M a b := by
    unfold matchingUtility; rw [← Finset.sum_product']; change _ = ∑ e ∈ Finset.univ ×ˢ Finset.univ, w e.1 e.2 * incid M e.1 e.2
    simp only [Finset.univ_product_univ,incid,Prod.mk.eta,mul_ite,mul_one,mul_zero,← Finset.sum_filter]; simp
  unfold utility mixedToFrac; simp_rw [single,Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro M _; ring

