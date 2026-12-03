-- Prove2me | solution 1 for PopularMixed.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T06:08:16.841629+00:00
-- url     : https://prove2.me/submissions/ef591552-eed5-48b1-8de2-927fcc14f55b

import Mathlib
import Definitions.hex_21.hex_0a.Def_PopularMixed_Arrays
import Definitions.hex_d4.hex_09.Def_PopularMixed_Fractional
import Definitions.hex_27.hex_b5.Def_PopularMixed_Model

open PopularMixed

namespace Cert

open PopularMixed

private def valF {I : Type*} [Fintype I] (d F : I → I → ℝ) := ∑ i, ∑ j, F i j * d i j

private theorem closedGain {I : Type*} [Fintype I] [DecidableEq I] (d : I → I → ℝ)
    (diag : ∀ i, d i i = 0) (opt : ∀ σ : Equiv.Perm I, ∑ i, d i (σ i) ≤ 0)
    (F : I → I → ℝ) (nn : ∀ i j, 0 ≤ F i j) (bal : ∀ i, ∑ j, F i j = ∑ j, F j i) : valF d F ≤ 0 := by
  classical
  let C := ∑ i, ∑ j, F i j
  have nc : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j
  have cap i : ∑ j, F i j ≤ C := Finset.single_le_sum (s := Finset.univ) (f := fun i => ∑ j, F i j)
    (fun k _ => Finset.sum_nonneg (fun j _ => nn k j)) (Finset.mem_univ i)
  let N : Matrix I I ℝ := fun i j => F i j + if j = i then C - ∑ k, F j k else 0
  have hN : ∃ M ∈ doublyStochastic ℝ I, N = C • M := by
    rw [exists_mem_doublyStochastic_eq_smul_iff nc]
    refine ⟨fun i j => add_nonneg (nn i j) (by split <;> first | exact sub_nonneg.mpr (cap _) | exact le_rfl),?_,?_⟩
    · intro i; simp [N,Finset.sum_add_distrib]
    · intro j; simp [N,Finset.sum_add_distrib,← bal j]
  obtain ⟨M,hM,he⟩ := hN
  obtain ⟨w,hw,_,repr⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hm i j : M i j = ∑ σ : Equiv.Perm I, w σ * (if σ i = j then 1 else 0) := by
    rw [← repr]; simp [Matrix.sum_apply,Matrix.smul_apply,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,Option.mem_def]
  have hv : valF d M ≤ 0 := by
    unfold valF
    simp_rw [hm,Finset.sum_mul]
    calc
      _ = ∑ σ : Equiv.Perm I, ∑ i, ∑ j, w σ * (if σ i = j then 1 else 0) * d i j := by
        rw [Finset.sum_comm (f := fun (σ : Equiv.Perm I) i => ∑ j, w σ * (if σ i = j then 1 else 0) * d i j)]
        apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ ≤ 0 := by
        apply Finset.sum_nonpos; intro σ _
        simpa [mul_ite,ite_mul,← Finset.mul_sum] using mul_nonpos_of_nonneg_of_nonpos (hw σ) (opt σ)
  have hf : valF d F = valF d N := by
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    by_cases h : j = i <;> simp [N,h,diag]
  rw [hf,he]; change (∑ i, ∑ j, (C * M i j) * d i j) ≤ 0
  simp only [mul_assoc,← Finset.mul_sum]; exact mul_nonpos_of_nonneg_of_nonpos nc hv

private def deltaF {I : Type*} [DecidableEq I] (a b i j : I) : ℝ := if a=i ∧ b=j then 1 else 0
private theorem addArc {I : Type*} [Fintype I] [DecidableEq I] (d F : I → I → ℝ) (a b : I) :
    valF d (fun i j => F i j + deltaF a b i j) = valF d F + d a b := by
  simp [valF,deltaF,add_mul,Finset.sum_add_distrib,ite_mul,and_comm,ite_and]

private theorem potentials {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (d : I → I → ℝ)
    (diag : ∀ i, d i i = 0) (opt : ∀ σ : Equiv.Perm I, ∑ i, d i (σ i) ≤ 0) :
    ∃ p : I → ℝ, ∀ i j, p i + d i j ≤ p j := by
  classical
  let root : I := Classical.choice ‹Nonempty I›
  let flows (b : I) (F : I → I → ℝ) := (∀ i j, 0 ≤ F i j) ∧ ∀ i,
    (∑ j, F i j) - ∑ j, F j i = (if root = i then (1:ℝ) else 0) - (if b=i then 1 else 0)
  let S (b : I) := {t : ℝ | ∃ F, flows b F ∧ valF d F = t}
  have step {a} {F} (h : flows a F) (b : I) : flows b (fun i j => F i j + deltaF a b i j) := by
    refine ⟨fun i j => add_nonneg (h.1 i j) (by simp [deltaF]; positivity),fun i => ?_⟩
    simp only [Finset.sum_add_distrib]
    have hout : (∑ j, deltaF a b i j) = if a=i then (1:ℝ) else 0 := by by_cases h : a=i <;> simp [deltaF,h]
    have hin : (∑ j, deltaF a b j i) = if b=i then (1:ℝ) else 0 := by by_cases h : b=i <;> simp [deltaF,h]
    rw [hout,hin]; linarith only [h.2 i]
  have initial : flows root (fun _ _ => 0) := by simp [flows]
  have ne b : (S b).Nonempty := ⟨_,_,step initial b,rfl⟩
  have bounded b : BddAbove (S b) := by
    refine ⟨-d b root,?_⟩; rintro t ⟨F,h,rfl⟩
    have endF := step h root
    have hc := closedGain d diag opt _ endF.1 (fun i => sub_eq_zero.mp (by simpa using endF.2 i))
    rw [addArc] at hc; linarith
  refine ⟨fun b => sSup (S b),fun i j => ?_⟩
  apply (le_sub_iff_add_le).mp
  apply csSup_le (ne i); rintro t ⟨F,h,rfl⟩
  apply (le_sub_iff_add_le).mpr
  exact le_csSup (bounded j) ⟨_,step h j,addArc ..⟩

private theorem assignDual {I : Type*} [Fintype I] [DecidableEq I] (W : I → I → ℝ) (hn : ∀ i j, 0 ≤ W i j) :
    ∃ (π : Equiv.Perm I) (u v : I → ℝ), (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧
      (∀ i j, W i j ≤ u i + v j) ∧ (∑ i, u i) + ∑ j, v j = ∑ i, W i (π i) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨1,0,0,fun i => isEmptyElim i,fun i => isEmptyElim i,fun i => isEmptyElim i,by simp⟩
  | inr h =>
    obtain ⟨π,_,hπ⟩ := Finset.univ.exists_max_image (fun π : Equiv.Perm I => ∑ i, W i (π i)) Finset.univ_nonempty
    let d i j := W i (π j) - W i (π i)
    obtain ⟨p,hp⟩ := potentials d (fun i => by simp [d]) (fun σ => by
      simpa [d,Finset.sum_sub_distrib] using sub_nonpos.mpr (hπ (σ.trans π) (Finset.mem_univ _)))
    let U i := W i (π i) - p i
    obtain ⟨b,_,hmin⟩ := Finset.univ.exists_min_image U Finset.univ_nonempty
    have cover i j : W i j ≤ U i + p (π.symm j) := by
      have hh := hp i (π.symm j); simp [d] at hh; dsimp [U]; linarith
    refine ⟨π,fun i => U i - U b,fun j => p (π.symm j) + U b,fun i => sub_nonneg.mpr (hmin i (Finset.mem_univ _)),
      fun j => by linarith [cover b j,hn b j],fun i j => by linarith [cover i j],?_⟩
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,π.symm.sum_comp]; unfold U; rw [Finset.sum_sub_distrib]; ring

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

private theorem certificate {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (x : A → B → ℝ) :
    G.InPG x ↔ ∃ α : A ⊕ B → ℝ, G.InP'G x α := by
  classical
  refine ⟨?_,fun ⟨α,h⟩ => matchBudget G x α h⟩; intro hx
  let score (a : A) (y : A ⊕ B) : ℝ := match y with
    | .inl _ => 0 | .inr b => if (a,b) ∈ G.E then max 0 (costE G x a b) else 0
  let W (u v : A ⊕ B) : ℝ := u.elim (fun a => score a v) (fun _ => 0)
  obtain ⟨π,u,v,hu,hv,cover,value⟩ := assignDual W (fun i j => by cases i <;> cases j <;> simp [W,score]; split <;> positivity)
  let take (a : A) (b : B) := π (.inl a) = .inr b ∧ (a,b) ∈ G.E ∧ 0 < costE G x a b
  let M := Finset.univ.filter (fun p : A × B => take p.1 p.2)
  have mem a b : (a,b) ∈ M ↔ take a b := by simp [M]
  have hm : G.IsMatching M := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨a,b⟩ h; exact ((mem _ _).mp h).2.1
    · rintro ⟨a,b⟩ h ⟨_,d⟩ hd rfl; exact Prod.ext rfl (Sum.inr.inj (((mem _ _).mp h).1.symm.trans ((mem _ _).mp hd).1))
    · rintro ⟨a,b⟩ h ⟨c,_⟩ hc rfl; exact Prod.ext (Sum.inl.inj (π.injective (((mem _ _).mp h).1.trans ((mem _ _).mp hc).1.symm))) rfl
  have row a : W (.inl a) (π (.inl a)) = ∑ b, if (a,b) ∈ M then costE G x a b else 0 := by
    cases he : π (.inl a) with
    | inl i => simp [W,score,mem,take,he]
    | inr j =>
      rw [Finset.sum_eq_single j (fun b _ hj => by simp [mem,take,he,Ne.symm hj]) (by simp)]
      simp only [W,Sum.elim_inl,score,mem,take,he,true_and]
      by_cases h : (a,j) ∈ G.E
      · by_cases hp : 0 < costE G x a j
        · simp [h,hp,max_eq_right hp.le]
        · simp [h,hp,max_eq_left (le_of_not_gt hp)]
      · simp [h]
  have total : ∑ i, W i (π i) = ∑ a, ∑ b, if (a,b) ∈ M then costE G x a b else 0 := by
    rw [Fintype.sum_sum_type]; simp only [row,W,Sum.elim_inr,Finset.sum_const_zero,add_zero]
  have hb := hx.2 M hm; rw [account _ _ _ hm, ← total] at hb
  rw [Fintype.sum_sum_type (f := u),Fintype.sum_sum_type (f := v)] at value
  have hdu := Finset.sum_nonneg (s := Finset.univ) (fun (b : B) _ => hu (.inr b))
  have hdv := Finset.sum_nonneg (s := Finset.univ) (fun (a : A) _ => hv (.inl a))
  let α : A ⊕ B → ℝ := Sum.elim (fun a => u (.inl a) - G.voteA x a none) (fun b => v (.inr b) - G.voteB x b none)
  have slack : ∑ i, α i ≤ 0 := by
    rw [Fintype.sum_sum_type]; simp only [α,Sum.elim_inl,Sum.elim_inr,Finset.sum_sub_distrib]
    unfold baseline at hb; linarith only [hb,value,hdu,hdv]
  have raise : ∃ β : A ⊕ B → ℝ, (∀ i, α i ≤ β i) ∧ ∑ i, β i = 0 := by
    cases isEmpty_or_nonempty (A ⊕ B) with
    | inl h => exact ⟨α,fun _ => le_rfl,by simp⟩
    | inr h =>
      let i := Classical.choice h
      refine ⟨fun j => α j - (if j=i then ∑ k, α k else 0),fun j => ?_,?_⟩
      · by_cases hj : j=i <;> simp only [hj, if_true, if_false, sub_zero] <;> linarith only [slack]
      · simp [Finset.sum_sub_distrib]
  obtain ⟨β,hβ,hz⟩ := raise
  refine ⟨β,hx.1,hz,?_,?_,?_⟩
  · intro a b he
    have H := cover (.inl a) (.inr b); simp [W,score,he] at H
    have H' := add_le_add (hβ (.inl a)) (hβ (.inr b)); simp only [α,Sum.elim_inl,Sum.elim_inr] at H'
    unfold costE at H; linarith
  · intro a; have H := hβ (.inl a); dsimp [α] at H; linarith [hu (.inl a)]
  · intro b; have H := hβ (.inr b); dsimp [α] at H; linarith [hv (.inr b)]

end Cert


open PopularMixed

private theorem eraseGuard {I : Type*} [Fintype I] (x : I → ℝ) (ok cmp : I → Prop)
    [DecidablePred ok] [DecidablePred cmp] (off : ∀ j, ¬ok j → x j = 0) :
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ cmp j), x j) =
      ∑ j, if cmp j then x j else 0 := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ho : ok j <;> simp [ho, off]

private theorem onlyOk {I : Type*} [Fintype I] (x : I → ℝ) (ok : I → Prop)
    [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0) :
    (∑ j ∈ Finset.univ.filter ok, x j) = ∑ j, x j := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by by_cases h : ok j <;> simp [h, off])

private theorem rowBalance {I : Type*} [Fintype I] (x : I → ℝ) (rank : I → ℕ)
    (ok : I → Prop) [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0) :
    (∑ i, x i * ((∑ j ∈ Finset.univ.filter (fun j => ok j ∧ rank j < rank i), x j) -
      (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ rank i < rank j), x j) - (1 - ∑ j, x j))) +
      (1 - ∑ j, x j) * (∑ j ∈ Finset.univ.filter ok, x j) = 0 := by
  simp_rw [eraseGuard x ok _ off, onlyOk x ok off, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]
  have h : (∑ i, x i * ∑ j, if rank j < rank i then x j else 0) =
      ∑ i, x i * ∑ j, if rank i < rank j then x j else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : rank j < rank i <;> simp [h, mul_comm]
  rw [h, sub_self, zero_sub]
  rw [← Finset.sum_mul]; ring

private theorem allTight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α)
    : (∀ a b, 0 < x a b → α (.inl a) + α (.inr b) = G.wt x a b) ∧
      (∀ i, lrA x i * (α (.inl i) + G.voteA x i none) = 0) ∧
      (∀ j, lrB x j * (α (.inr j) + G.voteB x j none) = 0) := by
  classical
  obtain ⟨⟨hx,off,hA,hB⟩,hz,he,ha,hb⟩ := hxα
  let slack := fun i j => x i j * (α (.inl i) + α (.inr j) - G.wt x i j)
  have hs i j : 0 ≤ slack i j := by
    by_cases h : (i,j) ∈ G.E
    · exact mul_nonneg (hx ..) (sub_nonneg.mpr (he _ _ h))
    · simp [slack, off i j h]
  have ra i : (∑ j, x i j * (α (.inl i) + G.voteA x i (some j))) =
      α (.inl i) - lrA x i * (α (.inl i) + G.voteA x i none) := by
    have h := rowBalance (x i) (G.rankA i) (fun j => (i,j) ∈ G.E) (off i)
    change (∑ j, x i j * G.voteA x i (some j)) + lrA x i * G.voteA x i none = 0 at h
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold lrA at *; linarith only [h]
  have rb j : (∑ i, x i j * (α (.inr j) + G.voteB x j (some i))) =
      α (.inr j) - lrB x j * (α (.inr j) + G.voteB x j none) := by
    have h := rowBalance (fun i => x i j) (G.rankB j) (fun i => (i,j) ∈ G.E) (fun i => off i j)
    change (∑ i, x i j * G.voteB x j (some i)) + lrB x j * G.voteB x j none = 0 at h
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold lrB at *; linarith only [h]
  let la i := lrA x i * (α (.inl i) + G.voteA x i none)
  let lb j := lrB x j * (α (.inr j) + G.voteB x j none)
  have nla i : 0 ≤ la i := mul_nonneg (sub_nonneg.mpr (hA i)) (by linarith [ha i])
  have nlb j : 0 ≤ lb j := mul_nonneg (sub_nonneg.mpr (hB j)) (by linarith [hb j])
  have total : (∑ i, ∑ j, slack i j) + (∑ i, la i) + (∑ j, lb j) = 0 := by
    have splitS i j : slack i j = x i j * (α (.inl i) + G.voteA x i (some j)) +
        x i j * (α (.inr j) + G.voteB x j (some i)) := by simp [slack, Instance.wt]; ring
    simp_rw [splitS, Finset.sum_add_distrib, ra]
    rw [Finset.sum_comm (f := fun i j => x i j * (α (.inr j) + G.voteB x j (some i)))]
    simp_rw [rb, Finset.sum_sub_distrib]
    rw [Fintype.sum_sum_type] at hz
    dsimp only [la,lb]
    linarith only [hz]
  have zs : ∑ i, ∑ j, slack i j = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nla i)
    have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => nlb j)
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => Finset.sum_nonneg (s := Finset.univ) (fun j _ => hs i j))
    linarith
  have za : ∑ i, la i = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nla i)
    have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => nlb j)
    linarith
  have zb : ∑ j, lb j = 0 := by linarith
  refine ⟨?_,fun i => ?_, fun j => ?_⟩
  · intro a b hp
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (s := Finset.univ) (fun j _ => hs i j))).mp zs a (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hs a j)).mp hi b (Finset.mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left hp.ne')
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nla i)).mp za i (Finset.mem_univ _)
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nlb j)).mp zb j (Finset.mem_univ _)

private theorem rowParts {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) (r : I → ℕ)
    (ok : I → Prop) [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0)
    (i : I) (uniq : ∀ j, ok j → r j = r i → j = i) :
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j) +
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r i < r j), x j) + x i = ∑ j, x j := by
  simp_rw [eraseGuard x ok _ off]
  have hx : x i = ∑ j, if i = j then x j else 0 := by simp
  rw [hx, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i = j
  · simp [he]
  · rcases lt_trichotomy (r i) (r j) with h | h | h
    · simp [he,h,h.not_gt]
    · have ho : ¬ok j := fun hj => he (uniq j hj h.symm).symm
      simp [he,off j ho]
    · simp [he,h,h.not_gt]

private theorem voteFacts {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) (r : I → ℕ)
    (ok : I → Prop) [DecidablePred ok] (off : ∀ j, ¬ok j → x j = 0) (hn : ∀ j, 0 ≤ x j)
    (strict : ∀ j i, ok j → ok i → r j = r i → j = i) (vote : I → ℝ)
    (hv : ∀ i, vote i = (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j) -
      (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r i < r j), x j) - (1 - ∑ j, x j)) :
    (∀ i, 0 < x i → x i - 1 ≤ vote i) ∧
    ((∑ j, x j) = 1 → ∃ i, 0 < x i ∧ vote i = 1 - x i) := by
  classical
  have ho i (hi : 0 < x i) : ok i := by by_contra h; exact hi.ne' (off i h)
  constructor
  · intro i hi
    have parts := rowParts x r ok off i (fun j hj => strict j i hj (ho i hi))
    have nb := Finset.sum_nonneg (s := Finset.univ.filter (fun j => ok j ∧ r j < r i)) (fun j _ => hn j)
    rw [hv]; linarith only [parts,nb]
  · intro full
    let s := Finset.univ.filter (fun j => 0 < x j)
    have hs : s.Nonempty := by
      by_contra empty
      have hz (j : I) : x j = 0 := le_antisymm (le_of_not_gt (fun hj => empty ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩)) (hn j)
      simp [hz] at full
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image r hs
    have pos := (Finset.mem_filter.mp hi).2
    refine ⟨i,pos,?_⟩
    have parts := rowParts x r ok off i (fun j hj => strict j i hj (ho i pos))
    have worst : (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r i < r j), x j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact le_antisymm (le_of_not_gt (fun h => ((Finset.mem_filter.mp hj).2.2).not_ge
        (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))) (hn j)
    rw [hv]; linarith only [parts,worst,full]

private theorem boundVertex {I : Type*} [Fintype I] (x v w γ : I → ℝ) (z : ℝ)
    (nm : 0 ≤ ∑ j, x j)
    (last : (1 - ∑ j, x j) * (z + ∑ j, x j) = 0)
    (worst : (∑ j, x j) = 1 → ∃ i, 0 < x i ∧ v i = 1 - x i)
    (lo : ∀ i, 0 < x i → x i - 1 ≤ w i) (partner : ∀ i, -1 ≤ γ i)
    (tight : ∀ i, 0 < x i → z + γ i = -v i - w i) : z ≤ 1 := by
  by_cases full : (∑ j, x j) = 1
  · obtain ⟨i,hi,hv⟩ := worst full
    linarith only [tight i hi, hv, lo i hi, partner i]
  · have := (mul_eq_zero.mp last).resolve_left (sub_ne_zero.mpr (Ne.symm full))
    linarith

private theorem upperWitness {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α) :
    ∀ u, α u ≤ 1 := by
  classical
  obtain ⟨tight,lastA,lastB⟩ := allTight G x α hxα
  obtain ⟨⟨hn,off,hA,hB⟩,_,_,ca,cb⟩ := hxα
  have factsA a := voteFacts (x a) (G.rankA a) (fun b => (a,b) ∈ G.E) (off a) (hn a)
    (G.rankA_inj a) (fun b => G.voteA x a (some b)) (fun _ => rfl)
  have factsB b := voteFacts (fun a => x a b) (G.rankB b) (fun a => (a,b) ∈ G.E)
    (fun a => off a b) (fun a => hn a b) (G.rankB_inj b) (fun a => G.voteB x b (some a)) (fun _ => rfl)
  have na a : G.voteA x a none = ∑ j, x a j := onlyOk _ _ (off a)
  have nb b : G.voteB x b none = ∑ i, x i b := onlyOk _ _ (fun i => off i b)
  rintro (a|b)
  · apply boundVertex (x a) (fun b => G.voteA x a (some b)) (fun b => G.voteB x b (some a))
      (fun b => α (.inr b)) _ (Finset.sum_nonneg (fun j _ => hn a j))
      (by simpa only [lrA,na] using lastA a) (factsA a).2 (fun b => (factsB b).1 a)
    · intro b; have := cb b; rw [nb] at this; linarith [hB b]
    · intro b hp; exact tight a b hp
  · apply boundVertex (fun a => x a b) (fun a => G.voteB x b (some a)) (fun a => G.voteA x a (some b))
      (fun a => α (.inl a)) _ (Finset.sum_nonneg (fun i _ => hn i b))
      (by simpa only [lrB,nb] using lastB b) (factsB b).2 (fun a => (factsA a).1 b)
    · intro a; have := ca a; rw [na] at this; linarith [hA a]
    · intro a hp; have ht := tight a b hp; unfold Instance.wt at ht; linarith

private theorem edgeTight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hx : G.InP'G x α) (a : A) (b : B) (_hab : (a,b) ∈ G.E) (hp : 0 < x a b) : α (.inl a) + α (.inr b) = G.wt x a b := (allTight G x α hx).1 a b hp

private theorem stableEquiv {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (S : Finset (A × B)) (hm : G.IsMatching S) (hf : IsPerfect S) :
    ∃ e : A ≃ B, ∀ a b, (a,b) ∈ S ↔ e a = b := by
  classical
  choose f hf' using hf.1
  choose g hg' using hf.2
  let e : A ≃ B := ⟨f,g, fun a => congrArg Prod.fst (hm.2.2 _ (hg' _) _ (hf' a) rfl),
    fun b => congrArg Prod.snd (hm.2.1 _ (hf' _) _ (hg' b) rfl)⟩
  exact ⟨e,fun a b => ⟨fun h => congrArg Prod.snd (hm.2.1 _ (hf' a) _ h rfl), fun h => h ▸ hf' a⟩⟩

private def sg (i j : ℕ) : ℝ := if i < j then 1 else if j < i then -1 else 0

private theorem signed {I : Type*} [Fintype I] (z : I → ℝ) (r : I → ℕ) (k : ℕ) (ok : I → Prop)
    [DecidablePred ok] (off : ∀ j, ¬ok j → z j = 0) :
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < k), z j) -
    (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ k < r j), z j) = ∑ j, z j * sg (r j) k := by
  simp_rw [Finset.sum_filter]; rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases hj : ok j
  · rcases lt_trichotomy (r j) k with h|h|h
    · simp [sg,hj,h,h.not_gt]
    · simp [sg,hj,h]
    · simp [sg,hj,h,h.not_gt]
  · simp [hj,off j hj]

private theorem fullCore {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (hG : G.HasPerfectStableMatching) (x : A → B → ℝ) (hx : G.InMG x)
    (votes : ∀ (S : Finset (A × B)) (e : A ≃ B), G.IsStable S → (∀ a b, (a,b) ∈ S ↔ e a = b) →
      0 ≤ (∑ a, G.voteA x a (some (e a))) + ∑ b, G.voteB x b (some (e.symm b))) :
    (∀ a, ∑ b, x a b = 1) ∧ ∀ b, ∑ a, x a b = 1 := by
  classical
  obtain ⟨S,hs,hf⟩ := hG
  obtain ⟨e,hem⟩ := stableEquiv G S hs.1 hf
  let ra a b := sg (G.rankA a b) (G.rankA a (e a))
  let rb a b := sg (G.rankB b a) (G.rankB b (e.symm b))
  have row a : G.voteA x a (some (e a)) = (∑ b, x a b * ra a b) - lrA x a := by
    exact congrArg (· - lrA x a) (signed (x a) (G.rankA a) (G.rankA a (e a)) (fun b : B => (a,b) ∈ G.E) (hx.2.1 a))
  have col b : G.voteB x b (some (e.symm b)) = (∑ a, x a b * rb a b) - lrB x b := by
    exact congrArg (· - lrB x b) (signed (fun i => x i b) (G.rankB b) (G.rankB b (e.symm b)) (fun i : A => (i,b) ∈ G.E) (fun i => hx.2.1 i b))
  have noPair (a : A) (b : B) : x a b * ra a b + x a b * rb a b ≤ 0 := by
    by_cases hab : (a,b) ∈ G.E
    · have ha := hs.1.1 ((hem a (e a)).mpr rfl)
      have hb := hs.1.1 ((hem (e.symm b) b).mpr (e.apply_symm_apply b))
      by_cases he : e a = b
      · have hi : e.symm b = a := by simp [← he]
        simp [ra,rb,sg,he,hi]
      have hneA : G.rankA a b ≠ G.rankA a (e a) := fun h => he (G.rankA_inj a _ _ hab ha h).symm
      have hneB : G.rankB b a ≠ G.rankB b (e.symm b) := by
        intro h; have eq := G.rankB_inj b _ _ hab hb h
        exact he (by simp [eq])
      have noBoth : ¬ (G.rankA a b < G.rankA a (e a) ∧ G.rankB b a < G.rankB b (e.symm b)) := by
        rintro ⟨h1,h2⟩; apply hs.2 a b
        refine ⟨hab, fun j hj => ?_, fun i hi => ?_⟩
        · simpa [← (hem _ _).mp hj] using h1
        · have h := e.symm_apply_eq.mpr ((hem _ _).mp hi).symm
          simpa only [← h] using h2
      dsimp [ra,rb,sg]; split_ifs <;> first | omega | linarith [hx.1 a b]
    · simp [hx.2.1 a b hab]
  have hv := votes S e hs hem
  simp_rw [row,col,Finset.sum_sub_distrib] at hv
  rw [Finset.sum_comm (f := fun b a => x a b * rb a b)] at hv
  have hneg : (∑ a, ∑ b, x a b * ra a b) + (∑ a, ∑ b, x a b * rb a b) ≤ 0 := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_nonpos; intro a _
    rw [← Finset.sum_add_distrib]; exact Finset.sum_nonpos (fun b _ => noPair a b)
  have hla (a : A) : 0 ≤ lrA x a := sub_nonneg.mpr (hx.2.2.1 a)
  have hlb (b : B) : 0 ≤ lrB x b := sub_nonneg.mpr (hx.2.2.2 b)
  have za := Finset.sum_nonneg (s := Finset.univ) (fun a _ => hla a)
  have zb := Finset.sum_nonneg (s := Finset.univ) (fun b _ => hlb b)
  constructor
  · intro a
    have h := Finset.single_le_sum (s := Finset.univ) (f := lrA x) (fun i _ => hla i) (Finset.mem_univ a)
    have : lrA x a = 0 := by linarith only [h,hla a,zb,hneg,hv]
    exact (sub_eq_zero.mp this).symm
  · intro b
    have h := Finset.single_le_sum (s := Finset.univ) (f := lrB x) (fun j _ => hlb j) (Finset.mem_univ b)
    have : lrB x b = 0 := by linarith only [h,hlb b,za,hneg,hv]
    exact (sub_eq_zero.mp this).symm

private theorem fullWitness {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (hG : G.HasPerfectStableMatching) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α) :
    (∀ a, ∑ b, x a b = 1) ∧ ∀ b, ∑ a, x a b = 1 := by
  apply fullCore G hG x hxα.1
  intro S e hs hem
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hxα.2.2.1 a (e a) (hs.1.1 ((hem _ _).mpr rfl)))
  simp only [Instance.wt,sub_eq_add_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib] at h
  have hβ : (∑ a, α (.inr (e a))) = ∑ b, α (.inr b) := e.sum_comp (fun b => α (.inr b))
  have hv : (∑ a, G.voteB x (e a) (some a)) = ∑ b, G.voteB x b (some (e.symm b)) := by
    simpa using e.sum_comp (fun b => G.voteB x b (some (e.symm b)))
  have hz := hxα.2.1
  rw [Fintype.sum_sum_type] at hz
  rw [hβ,hv] at h; linarith

private theorem rotateInside (t ra rb A B w : ℝ) (align : A - B = ra - rb)
    (hb : 0 ≤ B) (hend : B + w ≤ 1)
    (lo : A ≤ Int.fract (t + ra)) (up : Int.fract (t + ra) < A + w) :
    B ≤ Int.fract (t + rb) ∧ Int.fract (t + rb) < B + w := by
  let k := ⌊t+ra⌋
  have idA : Int.fract (t+ra) = t+ra-(k:ℝ) := rfl
  rw [idA] at lo up
  have range : 0 ≤ t+rb-(k:ℝ) ∧ t+rb-(k:ℝ) < 1 := by constructor <;> linarith
  have idB := Int.fract_eq_self.mpr range
  rw [Int.fract_sub_intCast] at idB
  rw [idB]; constructor <;> linarith

private theorem cellChoice {I K : Type*} [Fintype I] [LinearOrder K]
    (x : I → ℝ) (r : I → K) (s : Finset I) (pos : ∀ i ∈ s, 0 < x i)
    (inj : ∀ i ∈ s, ∀ j ∈ s, r i = r j → i = j) (t : ℝ) (ht : 0 ≤ t)
    (top : t < ∑ i ∈ s, x i) : ∃! i, i ∈ s ∧
      (∑ j ∈ s.filter (fun j => r j < r i), x j) ≤ t ∧
      t < (∑ j ∈ s.filter (fun j => r j < r i), x j) + x i := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  ·
    have hs : s.Nonempty := by by_contra! h; simp [h] at top; linarith
    obtain ⟨i,hi,hm⟩ := s.exists_max_image r hs
    have startI : s.filter (fun j => r j < r i) = s.erase i := by
      ext j; simp only [Finset.mem_filter,Finset.mem_erase]
      constructor
      · rintro ⟨hj,hlt⟩; exact ⟨fun he => hlt.ne (congrArg r he),hj⟩
      · rintro ⟨hne,hj⟩; exact ⟨hj,lt_of_le_of_ne (hm j hj) (fun eq => hne (inj j hj i hi eq))⟩
    have unchanged (j) (hj : j ∈ s.erase i) :
        (s.erase i).filter (fun k => r k < r j) = s.filter (fun k => r k < r j) := by
      ext k; simp only [Finset.mem_filter,Finset.mem_erase]; constructor
      · exact fun ⟨⟨_,h⟩,h'⟩ => ⟨h,h'⟩
      · rintro ⟨hk,hlt⟩; exact ⟨⟨fun e => (not_lt_of_ge (hm j (Finset.mem_of_mem_erase hj))) (e ▸ hlt),hk⟩,hlt⟩
    have endLe (j) (hj : j ∈ s.erase i) :
        (∑ k ∈ s.filter (fun k => r k < r j), x k) + x j ≤ ∑ k ∈ s.erase i, x k := by
      rw [← unchanged j hj, add_comm _ (x j), ← Finset.sum_insert (s := (s.erase i).filter (fun k => r k < r j)) (a := j) (by simp)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.insert_subset hj (Finset.filter_subset ..)
      · exact fun k hk _ => (pos k (Finset.mem_of_mem_erase hk)).le
    by_cases h : t < ∑ j ∈ s.erase i, x j
    · obtain ⟨j,⟨hj,h1,h2⟩,hu⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
        (fun k hk => pos k (Finset.mem_of_mem_erase hk))
        (fun k hk l hl => inj k (Finset.mem_of_mem_erase hk) l (Finset.mem_of_mem_erase hl)) h
      refine ⟨j,⟨Finset.mem_of_mem_erase hj,?_,?_⟩,?_⟩
      · rwa [← unchanged j hj]
      · rwa [← unchanged j hj]
      · rintro k ⟨hk,hk1,hk2⟩
        by_cases he : k = i
        · subst k; rw [startI] at hk1; exact (h.not_ge hk1).elim
        · have hki := Finset.mem_erase.mpr ⟨he,hk⟩
          exact hu k ⟨hki,by rwa [unchanged k hki],by rwa [unchanged k hki]⟩
    · refine ⟨i, ⟨hi,by rw [startI]; exact le_of_not_gt h,?_⟩,?_⟩
      · rwa [startI,Finset.sum_erase_add _ _ hi]
      · rintro j ⟨hj,_,hj2⟩
        by_contra hn
        exact h (hj2.trans_le (endLe j (Finset.mem_erase.mpr ⟨hn,hj⟩)))

private theorem rankedChoice {I K : Type*} [Fintype I] [LinearOrder K] (x : I → ℝ) (r : I → K)
    (ok : I → Prop) [DecidablePred ok] (hn : ∀ j, 0 ≤ x j) (off : ∀ j, ¬ok j → x j = 0)
    (inj : ∀ i j, ok i → ok j → r i = r j → i = j) (full : ∑ j, x j = 1)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) : ∃! i, ok i ∧
      (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j) ≤ t ∧
      t < (∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j) + x i := by
  classical
  let s := Finset.univ.filter (fun j => 0 < x j)
  have good j (h : j ∈ s) : ok j := by by_contra hh; exact (Finset.mem_filter.mp h).2.ne' (off j hh)
  have tr : ∑ j ∈ s, x j = 1 := by
    rw [← full]; exact Finset.sum_subset (Finset.filter_subset ..) (fun j _ hj => by
      exact le_antisymm (le_of_not_gt (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (hn j))
  have same i : (∑ j ∈ s.filter (fun j => r j < r i), x j) =
      ∑ j ∈ Finset.univ.filter (fun j => ok j ∧ r j < r i), x j := by
    apply Finset.sum_subset
    · intro j hj; obtain ⟨hs,hlt⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,good j hs,hlt⟩
    · intro j hj hh; have hlt := (Finset.mem_filter.mp hj).2.2
      exact le_antisymm (le_of_not_gt (fun hp => hh (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,hlt⟩))) (hn j)
  obtain ⟨i,⟨hi,lo,up⟩,hu⟩ := cellChoice x r s (fun _ h => (Finset.mem_filter.mp h).2)
    (fun i hi j hj => inj i j (good i hi) (good j hj)) t h0 (tr.symm ▸ h1)
  refine ⟨i,⟨good i hi,by rwa [← same], by rwa [← same]⟩,?_⟩
  rintro j ⟨_,lo,up⟩; apply hu; refine ⟨?_,by rwa [same],by rwa [same]⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith only [lo,up]⟩

private theorem cellsAgree {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α) (t : ℝ)
    (a : A) (b : B) (hab : (a,b) ∈ G.E) :
    G.InCellA x a (Int.fract (t + rA α a)) b ↔ G.InCellB x b (Int.fract (t + rB α b)) a := by
  by_cases hp : 0 < x a b
  · have ht := edgeTight G x α hxα a b hab hp
    have ha := rowParts (x a) (G.rankA a) (fun j => (a,j) ∈ G.E) (hxα.1.2.1 a) b
      (fun j hj he => G.rankA_inj a j b hj hab he)
    have hb := rowParts (fun i => x i b) (G.rankB b) (fun i => (i,b) ∈ G.E)
      (fun i => hxα.1.2.1 i b) a (fun i hi he => G.rankB_inj b i a hi hab he)
    have align : G.belowA x a b - G.aboveB x b a = rA α a - rB α b := by
      unfold Instance.wt Instance.voteA Instance.voteB lrA lrB at ht
      unfold Instance.belowA Instance.aboveB lrA rA rB; linarith only [ht,ha,hb]
    have nnA : 0 ≤ G.belowA x a b := add_nonneg (sub_nonneg.mpr (hxα.1.2.2.1 a))
      (Finset.sum_nonneg (fun j _ => hxα.1.1 a j))
    have nnB : 0 ≤ G.aboveB x b a := Finset.sum_nonneg (fun i _ => hxα.1.1 i b)
    have endA : G.belowA x a b + x a b ≤ 1 := by
      unfold Instance.belowA lrA
      have hn := Finset.sum_nonneg (s := Finset.univ.filter (fun j => (a,j) ∈ G.E ∧ G.rankA a j < G.rankA a b)) (fun j _ => hxα.1.1 a j)
      linarith only [ha,hn]
    have endB : G.aboveB x b a + x a b ≤ 1 := by
      unfold Instance.aboveB
      have hn := Finset.sum_nonneg (s := Finset.univ.filter (fun i => (i,b) ∈ G.E ∧ G.rankB b a < G.rankB b i)) (fun i _ => hxα.1.1 i b)
      linarith only [hb,hn,hxα.1.2.2.2 b]
    exact ⟨fun ⟨_,lo,hi⟩ => ⟨hab,rotateInside _ _ _ _ _ _ align nnB endB lo hi⟩,
      fun ⟨_,lo,hi⟩ => ⟨hab,rotateInside _ _ _ _ _ _ (by linarith only [align]) nnA endA lo hi⟩⟩
  · constructor <;> rintro ⟨_,h1,h2⟩ <;> exfalso <;> linarith

private theorem sweep {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (hG : G.HasPerfectStableMatching) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    G.IsMatching (G.Mt x α t) ∧ IsPerfect (G.Mt x α t) ∧
      ∀ a b, (a, b) ∈ G.E →
        (G.InCellA x a (Int.fract (t + rA α a)) b ↔ G.InCellB x b (Int.fract (t + rB α b)) a) := by
  classical
  obtain ⟨fa,fb⟩ := fullWitness G hG x α hxα
  have left (a : A) : ∃! b, G.InCellA x a (Int.fract (t + rA α a)) b := by
    have h := rankedChoice (x a) (fun b => -(G.rankA a b : ℤ)) (fun b : B => (a,b) ∈ G.E)
      (hxα.1.1 a) (hxα.1.2.1 a) (fun i j hi hj eq => G.rankA_inj a i j hi hj (by exact_mod_cast neg_inj.mp eq)) (fa a) (Int.fract (t+rA α a)) (Int.fract_nonneg _) (Int.fract_lt_one _)
    simpa only [Instance.InCellA, Instance.belowA,lrA,fa,sub_self,zero_add,neg_lt_neg_iff, Int.ofNat_lt] using h
  have right (b : B) : ∃! a, G.InCellB x b (Int.fract (t + rB α b)) a :=
    rankedChoice (fun a => x a b) (G.rankB b) (fun a : A => (a,b) ∈ G.E) (fun a => hxα.1.1 a b)
      (fun a => hxα.1.2.1 a b) (G.rankB_inj b) (fb b) _ (Int.fract_nonneg _) (Int.fract_lt_one _)
  have agree := cellsAgree G x α hxα t
  have l a b : (a,b) ∈ G.Mt x α t ↔ G.InCellA x a (Int.fract (t+rA α a)) b := by
    simp only [Instance.Mt,Finset.mem_filter]; exact ⟨fun ⟨he,hor⟩ => hor.elim id (agree _ _ he).mpr,fun h => ⟨h.1,Or.inl h⟩⟩
  have r a b : (a,b) ∈ G.Mt x α t ↔ G.InCellB x b (Int.fract (t+rB α b)) a := by
    simp only [Instance.Mt,Finset.mem_filter]; exact ⟨fun ⟨he,hor⟩ => hor.elim (agree _ _ he).mp id,fun h => ⟨h.1,Or.inr h⟩⟩
  refine ⟨⟨Finset.filter_subset ..,?_,?_⟩,⟨?_,?_⟩,agree⟩
  · rintro ⟨a,b⟩ h ⟨_,c⟩ h' rfl
    exact Prod.ext rfl ((left _).unique ((l _ _).mp h) ((l _ _).mp h'))
  · rintro ⟨a,b⟩ h ⟨c,_⟩ h' rfl
    exact Prod.ext ((right _).unique ((r _ _).mp h) ((r _ _).mp h')) rfl
  · intro a; obtain ⟨b,hb⟩ := (left a).exists; exact ⟨b,(l _ _).mpr hb⟩
  · intro b; obtain ⟨a,ha⟩ := (right b).exists; exact ⟨a,(r _ _).mpr ha⟩

private theorem chargeRow {I : Type*} [Fintype I] (q : I → Prop) [DecidablePred q]
    (pick : ∀ i j, q i → q j → i = j) (r : I → ℕ) (k : ℕ) (α : ℝ) (ha : -1 ≤ α) :
    (if ∃ j, q j ∧ r j < k then (1:ℝ) else 0) - (if ∀ j, q j → k < r j then 1 else 0) - α ≤
      ∑ j, if q j then sg (r j) k - α else 0 := by
  classical
  by_cases h : ∃ j, q j
  · obtain ⟨j,hj⟩ := h
    have eq (i) : q i ↔ i = j := ⟨fun hi => pick i j hi hj,fun hh => hh ▸ hj⟩
    simp_rw [eq]; simp only [exists_eq_left,forall_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rcases lt_trichotomy (r j) k with ht|ht|ht
    · simp [sg,ht,ht.not_gt]
    · simp [sg,ht]
    · simp [sg,ht,ht.not_gt]
  · push_neg at h; simp [h]; linarith

private theorem signAnti (a b : ℕ) : sg a b = - sg b a := by
  rcases lt_trichotomy a b with h|h|h
  · simp [sg,h,h.not_gt]
  · simp [sg,h]
  · simp [sg,h,h.not_gt]

private theorem popularCert {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (M : Finset (A × B)) (hm : G.IsMatching M) (e : A ≃ B)
    (hem : ∀ a b, (a,b) ∈ M ↔ e a = b) (α : A ⊕ B → ℝ) (hz : ∑ u, α u = 0)
    (lo : ∀ u, -1 ≤ α u)
    (cover : ∀ a b, (a,b) ∈ G.E → sg (G.rankA a b) (G.rankA a (e a)) +
      sg (G.rankB b a) (G.rankB b (e.symm b)) ≤ α (.inl a) + α (.inr b)) : G.IsPopular M := by
  classical
  refine ⟨hm,?_⟩; intro N hN
  let u (a : A) (b : B) := sg (G.rankA a b) (G.rankA a (e a)) - α (.inl a)
  let v (a : A) (b : B) := sg (G.rankB b a) (G.rankB b (e.symm b)) - α (.inr b)
  have eqb a b : (a,b) ∈ M ↔ e.symm b = a := (hem _ _).trans (by rw [e.symm_apply_eq]; exact eq_comm)
  have qa a : (if G.PrefersA a N M then (1:ℝ) else 0) - (if G.PrefersA a M N then 1 else 0) - α (.inl a) ≤
      ∑ b, if (a,b) ∈ N then u a b else 0 := by
    simpa only [Instance.PrefersA,hem,forall_eq',exists_eq_left'] using
      chargeRow (fun b : B => (a,b) ∈ N) (fun i j hi hj => congrArg Prod.snd (hN.2.1 _ hi _ hj rfl))
        (G.rankA a) (G.rankA a (e a)) (α (.inl a)) (lo _)
  have qb b : (if G.PrefersB b N M then (1:ℝ) else 0) - (if G.PrefersB b M N then 1 else 0) - α (.inr b) ≤
      ∑ a, if (a,b) ∈ N then v a b else 0 := by
    simpa only [Instance.PrefersB,eqb,forall_eq',exists_eq_left'] using
      chargeRow (fun a : A => (a,b) ∈ N) (fun i j hi hj => congrArg Prod.fst (hN.2.2 _ hi _ hj rfl))
        (G.rankB b) (G.rankB b (e.symm b)) (α (.inr b)) (lo _)
  have sums := add_le_add (Finset.sum_le_sum (s := Finset.univ) (fun a _ => qa a))
    (Finset.sum_le_sum (s := Finset.univ) (fun b _ => qb b))
  rw [Finset.sum_comm (f := fun b a => if (a,b) ∈ N then v a b else 0)] at sums
  have negs : (∑ a, ∑ b, if (a,b) ∈ N then u a b else 0) + (∑ a, ∑ b, if (a,b) ∈ N then v a b else 0) ≤ 0 := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_nonpos; intro a _; rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonpos; intro b _; by_cases hab : (a,b) ∈ N
    · simp only [if_pos hab,u,v]; linarith only [cover a b (hN.1 hab)]
    · simp [hab]
  have hc := sums.trans negs
  simp only [Finset.sum_sub_distrib, ← Finset.sum_filter,Finset.sum_const,nsmul_one] at hc
  rw [Fintype.sum_sum_type] at hz
  change (0:ℤ) ≤ (G.phi M N : ℤ) - G.phi N M
  apply sub_nonneg.mpr
  apply Int.ofNat_le.mpr
  unfold Instance.phi
  exact_mod_cast (show ((Finset.univ.filter (fun a => G.PrefersA a N M)).card:ℝ) +
    (Finset.univ.filter (fun b => G.PrefersB b N M)).card ≤
    ((Finset.univ.filter (fun a => G.PrefersA a M N)).card:ℝ) +
    (Finset.univ.filter (fun b => G.PrefersB b M N)).card by linarith only [hc,hz])

private theorem indicators {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (M : Finset (A × B)) (hm : G.IsMatching M) (e : A ≃ B)
    (he : ∀ a b, (a,b) ∈ M ↔ e a = b) : G.InMG (incid M) ∧
    (∀ a, G.voteA (incid M) a none = 1) ∧ (∀ b, G.voteB (incid M) b none = 1) ∧
    (∀ a b, G.wt (incid M) a b = sg (G.rankA a b) (G.rankA a (e a)) +
        sg (G.rankB b a) (G.rankB b (e.symm b))) := by
  classical
  have he' a b : (a,b) ∈ M ↔ e.symm b = a := (he _ _).trans (by rw [e.symm_apply_eq]; exact eq_comm)
  have sA (a : A) (p : B → Prop) [DecidablePred p] :
      (∑ b ∈ Finset.univ.filter p, incid M a b) = if p (e a) then 1 else 0 := by simp [incid,he]
  have sB (b : B) (p : A → Prop) [DecidablePred p] :
      (∑ a ∈ Finset.univ.filter p, incid M a b) = if p (e.symm b) then 1 else 0 := by simp [incid,he']
  have fullA a : ∑ b, incid M a b = 1 := by simp [incid,he]
  have fullB b : ∑ a, incid M a b = 1 := by simp [incid,he']
  have ea a := hm.1 ((he a (e a)).mpr rfl)
  have eb b := hm.1 ((he' (e.symm b) b).mpr rfl)
  refine ⟨⟨fun a b => by simp [incid]; positivity, fun a b hn => if_neg (fun h => hn (hm.1 h)),
    fun a => (fullA a).le, fun b => (fullB b).le⟩,?_,?_,?_⟩
  · intro a; simp [Instance.voteA,sA,ea]
  · intro b; simp [Instance.voteB,sB,eb]
  · intro a b
    simp only [Instance.wt,Instance.voteA,Instance.voteB,sA,sB,ea,eb,true_and,lrA,lrB,fullA,fullB,sub_self,sub_zero,sg]
    split_ifs <;> first | omega | norm_num

private theorem floorBit (t r : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Int.fract (t+r) = t+r - (if t < 1-r then (0:ℝ) else 1) := by
  split_ifs with h
  · simpa using Int.fract_eq_self.mpr (show 0 ≤ t+r ∧ t+r < 1 by constructor <;> linarith)
  · have hh := Int.fract_eq_self.mpr (show 0 ≤ t+r-1 ∧ t+r-1 < 1 by constructor <;> linarith)
    rwa [Int.fract_sub_one] at hh

private theorem prefPos {I : Type*} [Fintype I] (x : I → ℝ) (r : I → ℕ) (ok : I → Prop)
    [DecidablePred ok] (hn : ∀ i, 0 ≤ x i) (i j : I) (hi : ok i) (hij : r i < r j) :
    (∑ k ∈ Finset.univ.filter (fun k => ok k ∧ r k < r i), x k) + x i ≤
        ∑ k ∈ Finset.univ.filter (fun k => ok k ∧ r k < r j), x k := by
  classical
  rw [add_comm, ← Finset.sum_insert (a := i) (s := Finset.univ.filter (fun k => ok k ∧ r k < r i)) (by simp)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hij⟩)
    intro k hk; obtain ⟨_,ho,hlt⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,hlt.trans hij⟩
  · exact fun k _ _ => hn k

private theorem prefRev {I : Type*} [Fintype I] (x : I → ℝ) (r : I → ℕ) (ok : I → Prop)
    [DecidablePred ok] (hn : ∀ i, 0 ≤ x i) (i j : I) (hi : ok i) (hij : r j < r i) :
    (∑ k ∈ Finset.univ.filter (fun k => ok k ∧ r i < r k), x k) + x i ≤
        ∑ k ∈ Finset.univ.filter (fun k => ok k ∧ r j < r k), x k := by
  classical
  rw [add_comm, ← Finset.sum_insert (a := i) (s := Finset.univ.filter (fun k => ok k ∧ r i < r k)) (by simp)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hij⟩)
    intro k hk; obtain ⟨_,ho,hlt⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho,hij.trans hlt⟩
  · exact fun k _ _ => hn k

private theorem startBound {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (G : Instance A B) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hx : G.InP'G x α)
    (a : A) (b : B) (hab : (a,b) ∈ G.E) :
    G.belowA x a b - G.aboveB x b a ≤ rA α a - rB α b ∧
      (0 < x a b → G.belowA x a b - G.aboveB x b a = rA α a - rB α b) := by
  have ha := rowParts (x a) (G.rankA a) (fun j => (a,j) ∈ G.E) (hx.1.2.1 a) b
    (fun j hj he => G.rankA_inj a j b hj hab he)
  have hb := rowParts (fun i => x i b) (G.rankB b) (fun i => (i,b) ∈ G.E)
    (fun i => hx.1.2.1 i b) a (fun i hi he => G.rankB_inj b i a hi hab he)
  have form : G.wt x a b = 2*(G.belowA x a b - G.aboveB x b a) := by
    unfold Instance.wt Instance.voteA Instance.voteB Instance.belowA Instance.aboveB lrA lrB
    linarith only [ha,hb]
  unfold rA rB
  constructor
  · linarith only [form,hx.2.2.1 a b hab]
  · intro hp; linarith only [form,edgeTight G x α hx a b hab hp]

private theorem voteCover (A B ra rb t fa fb : ℝ) (hA : 0 ≤ A) (hB : B ≤ 1)
    (hfa : fa < 1) (hfb : 0 ≤ fb) (hab : A - B ≤ ra - rb)
    (ef : fa = t + ra - (if t < 1-ra then 0 else 1))
    (eg : fb = t + rb - (if t < 1-rb then 0 else 1))
    (wantsA wantsB : Prop) [Decidable wantsA] [Decidable wantsB]
    (wa : wantsA → fa < A) (wb : wantsB → B ≤ fb) :
    (if wantsA then (1:ℝ) else -1) + (if wantsB then 1 else -1) ≤
      (if t < 1-ra then -1 else 1) + (if t < 1-rb then 1 else -1) := by
  split_ifs at * <;> norm_num <;> try have := wa (by assumption)
  all_goals try have := wb (by assumption)
  all_goals linarith

private theorem popularSweep {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (hG : G.HasPerfectStableMatching) (x : A → B → ℝ) (α : A ⊕ B → ℝ) (hxα : G.InP'G x α)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑ u, alphaT α t u = 0 ∧
      (∀ a b, (a, b) ∈ G.E →
        G.wt (incid (G.Mt x α t)) a b ≤ alphaT α t (Sum.inl a) + alphaT α t (Sum.inr b)) ∧
      G.InP'G (incid (G.Mt x α t)) (alphaT α t) ∧ G.IsPopular (G.Mt x α t) := by
  classical
  let M := G.Mt x α t
  have sw := sweep G hG x α hxα t ht0 ht1
  have hm : G.IsMatching M := sw.1
  obtain ⟨e,he⟩ := stableEquiv G M hm sw.2.1
  have ma a : (a,e a) ∈ M := (he _ _).mpr rfl
  have mb b : (e.symm b,b) ∈ M := (he _ _).mpr (e.apply_symm_apply b)
  have selected a b (h : (a,b) ∈ M) : G.InCellA x a (Int.fract (t+rA α a)) b ∧ G.InCellB x b (Int.fract (t+rB α b)) a := by
    obtain ⟨hab,hor⟩ := Finset.mem_filter.mp h
    exact ⟨hor.elim id (sw.2.2 a b hab).mpr, hor.elim (sw.2.2 a b hab).mp id⟩
  obtain ⟨fa,fb⟩ := fullWitness G hG x α hxα
  have lowerA a : -1 ≤ α (.inl a) := by
    have h := hxα.2.2.2.1 a
    have eq : G.voteA x a none = ∑ b, x a b := onlyOk _ _ (hxα.1.2.1 a)
    rwa [eq,fa] at h
  have lowerB b : -1 ≤ α (.inr b) := by
    have h := hxα.2.2.2.2 b
    have eq : G.voteB x b none = ∑ a, x a b := onlyOk _ _ (fun a => hxα.1.2.1 a b)
    rwa [eq,fb] at h
  have af a := floorBit t (rA α a) ht0 ht1 (by unfold rA; linarith [lowerA a])
    (by unfold rA; linarith [upperWitness G x α hxα (.inl a)])
  have bf b := floorBit t (rB α b) ht0 ht1 (by unfold rB; linarith [upperWitness G x α hxα (.inr b)])
    (by unfold rB; linarith [lowerB b])
  have cancel a : alphaT α t (.inl a) + alphaT α t (.inr (e a)) = 0 := by
    obtain ⟨ca,cb⟩ := selected a _ (ma a)
    have pos : 0 < x a (e a) := by linarith only [ca.2.1,ca.2.2]
    have align := (startBound G x α hxα a _ ca.1).2 pos
    have unit : x a (e a) ≤ 1 := (Finset.single_le_sum (s := Finset.univ) (f := x a)
      (fun j _ => hxα.1.1 a j) (Finset.mem_univ _)).trans_eq (fa a)
    have A := af a; have B := bf (e a)
    simp only [alphaT]; split_ifs at * <;> norm_num <;> linarith only [A,B,align,ca.2.1,ca.2.2,cb.2.1,cb.2.2,unit]
  have hz : ∑ u, alphaT α t u = 0 := by
    rw [Fintype.sum_sum_type, ← e.sum_comp (fun b => alphaT α t (.inr b)), ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun a _ => cancel a)
  obtain ⟨mg,na,nb,wt⟩ := indicators G M hm e he
  have lo (u : A ⊕ B) : -1 ≤ alphaT α t u := by cases u <;> simp only [alphaT] <;> split <;> norm_num
  have raw a b (hab : (a,b) ∈ G.E) : sg (G.rankA a b) (G.rankA a (e a)) +
      sg (G.rankB b a) (G.rankB b (e.symm b)) ≤ alphaT α t (.inl a) + alphaT α t (.inr b) := by
    by_cases h : e a = b
    · subst b; simp [sg,cancel]
    have nea : G.rankA a b ≠ G.rankA a (e a) := fun eq => h (G.rankA_inj _ _ _ hab (hm.1 (ma a)) eq).symm
    have neb : G.rankB b a ≠ G.rankB b (e.symm b) := by
      intro eq; have hh := G.rankB_inj _ _ _ hab (hm.1 (mb b)) eq; exact h (by simp [hh])
    have data := voteCover (G.belowA x a b) (G.aboveB x b a) (rA α a) (rB α b) t
      (Int.fract (t+rA α a)) (Int.fract (t+rB α b))
      (add_nonneg (sub_nonneg.mpr (hxα.1.2.2.1 a)) (Finset.sum_nonneg (fun j _ => hxα.1.1 a j)))
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun i _ _ => hxα.1.1 i b)).trans_eq (fb b))
      (Int.fract_lt_one _) (Int.fract_nonneg _) (startBound G x α hxα a b hab).1 (af a) (bf b)
      (G.rankA a b < G.rankA a (e a)) (G.rankB b a < G.rankB b (e.symm b))
      (by intro hh; have hh' := prefRev (x a) (G.rankA a) (fun j : B => (a,j) ∈ G.E) (hxα.1.1 a) (e a) b (hm.1 (ma a)) hh
          have hi := (selected _ _ (ma a)).1.2.2; unfold Instance.belowA at *; linarith)
      (by intro hh; have hh' := prefPos (fun i => x i b) (G.rankB b) (fun i : A => (i,b) ∈ G.E) (fun i => hxα.1.1 i b) a (e.symm b) hab hh
          have hi := (selected _ _ (mb b)).2.2.1; unfold Instance.aboveB at *; linarith [hxα.1.1 a b])
    rcases lt_or_gt_of_ne nea with h1|h1 <;> rcases lt_or_gt_of_ne neb with h2|h2 <;>
      simpa only [sg,alphaT,h1,h2,h1.not_gt,h2.not_gt,if_true,if_false] using data
  have covers a b (h : (a,b) ∈ G.E) : G.wt (incid M) a b ≤ alphaT α t (.inl a) + alphaT α t (.inr b) := by rw [wt]; exact raw a b h
  exact ⟨hz,covers,⟨mg,hz,covers,fun a => by rw [na]; exact lo _, fun b => by rw [nb]; exact lo _⟩,popularCert G M hm e he _ hz lo raw⟩

open Cert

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


private theorem convexPG {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B) : Convex ℝ G.PG := by
  intro x hx y hy u v hu hv uv
  let w : Bool → ℝ := fun i => if i then u else v
  let X : Bool → A → B → ℝ := fun i => if i then x else y
  have one : ∑ i,w i = 1 := by simpa [w,add_comm] using uv
  have pos i : 0 ≤ w i := by cases i <;> simp [w,hu,hv]
  have pg i : G.InPG (X i) := by cases i <;> first | exact hx | exact hy
  have eq : u • x + v • y = bary w X := by funext a b; simp [bary,w,X,smul_eq_mul,add_comm]
  rw [eq]; refine ⟨mgBary G w one X pos (fun i _ => (pg i).1),?_⟩
  intro M hm; rw [voteLinear _ _ one]; exact Finset.sum_nonneg (fun i _ => mul_nonneg (pos i) ((pg i).2 M hm))


open MeasureTheory Set
private noncomputable def pointer : Measure ℝ := volume.restrict (Ico 0 1)
private instance : IsFiniteMeasure pointer := ⟨by simp [pointer,Real.volume_Ico]⟩
private theorem ptrOne : pointer.real univ = 1 := by simp [pointer,measureReal_def,Real.volume_Ico]
private theorem cellLength (s e r : ℝ) (hs : 0 ≤ s) (he : e ≤ 1) (hse : s ≤ e) :
    pointer.real {t | Int.fract (t+r) ∈ Ico s e} = e-s := by
  classical
  let C := Ico s e
  let f : ℝ → ℝ := fun t => C.indicator (fun _ => 1) (Int.fract t)
  have per : Function.Periodic f 1 := fun t => by simp [f,Int.fract_add_one]
  have measurableC : MeasurableSet {t : ℝ | Int.fract (t+r) ∈ Ico s e} := measurableSet_Ico.preimage ((measurable_id.add_const r).fract)
  rw [← integral_indicator_one (μ := pointer) measurableC]
  change (∫ t in Ico (0:ℝ) 1, f (t+r)) = _
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),intervalIntegral.integral_comp_add_right]; rw [zero_add,add_comm 1 r,per.intervalIntegral_add_eq r 0,zero_add,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),← integral_Ico_eq_integral_Ioc]
  calc
    _ = ∫ t in Ico (0:ℝ) 1, C.indicator (fun _ => (1:ℝ)) t := by apply setIntegral_congr_fun measurableSet_Ico; intro t ht; simp [f,Int.fract_eq_self.mpr ht]
    _ = e-s := by rw [integral_indicator measurableSet_Ico]; simp [C,inter_eq_left.mpr (Ico_subset_Ico hs he),Real.volume_real_Ico_of_le hse]

private theorem measurableFiber {I : Type*} [Fintype I] (F : ℝ → Finset I) (h : ∀ i, MeasurableSet {t | i ∈ F t}) (M : Finset I) : MeasurableSet (F ⁻¹' {M}) := by
  classical
  have eq : F ⁻¹' {M} = ⋂ i, (if i ∈ M then {t | i ∈ F t} else {t | i ∈ F t}ᶜ) := by
    ext t; simp only [mem_preimage,mem_singleton_iff,Finset.ext_iff,mem_iInter]; apply forall_congr'; intro i; by_cases hi : i ∈ M <;> simp [hi]
  rw [eq]; apply MeasurableSet.iInter; intro i; split <;> first | exact h i | exact (h i).compl


theorem solution {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (G : Instance A B)
    (hG : G.HasPerfectStableMatching) :
    G.PG = convexHull ℝ {y | ∃ M, G.IsPopular M ∧ y = incid M} := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convexPG G))
  · intro x hx
    obtain ⟨α,hα⟩ := (certificate G x).mp hx
    let F := G.Mt x α
    have cell a b t : (a,b) ∈ F t ↔ (a,b) ∈ G.E ∧ Int.fract (t + rA α a) ∈ Set.Ico (G.belowA x a b) (G.belowA x a b + x a b) := by
      by_cases e : (a,b) ∈ G.E
      · simp [F,Instance.Mt,e,← cellsAgree G x α hα t a b e,Instance.InCellA]
      · simp [F,Instance.Mt,e]
    have measurableE (p : A × B) : MeasurableSet {t | p ∈ F t} := by
      obtain ⟨a,b⟩ := p; simp_rw [cell]; by_cases e : (a,b) ∈ G.E
      · simp only [e,true_and]; exact measurableSet_Ico.preimage ((measurable_id.add_const _).fract)
      · simp [e]
    let W M := pointer.real (F ⁻¹' {M})
    have mass (s : Finset (Finset (A × B))) : ∑ M ∈ s, W M = pointer.real (F ⁻¹' (s : Set _)) := sum_measureReal_preimage_singleton s (fun M _ => measurableFiber F measurableE M)
    have one : ∑ M,W M = 1 := by rw [mass]; simpa using ptrOne
    have nz M (h : W M ≠ 0) : G.IsPopular M := by
      have ex : ∃ t ∈ Set.Ico (0:ℝ) 1, F t = M := by
        by_contra! hh; apply h
        have empty : (F ⁻¹' {M}) ∩ Set.Ico (0:ℝ) 1 = ∅ := by ext t; simp; exact fun he h0 => le_of_not_gt (fun h1 => hh t ⟨h0,h1⟩ he)
        simp [W,pointer,measureReal_def,Measure.restrict_apply (measurableFiber F measurableE M),empty]
      obtain ⟨t,ht,rfl⟩ := ex; exact (popularSweep G hG x α hα t ht.1 ht.2).2.2.2
    let S := Finset.univ.filter (fun M => W M ≠ 0)
    have hsum : ∑ M ∈ S, W M = 1 := by rw [← one]; exact Finset.sum_subset (Finset.filter_subset ..) (fun M _ h => by simpa [S] using h)
    have eq : ∑ M ∈ S, W M • incid M = x := by
      funext a b; simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,incid,mul_ite,mul_one,mul_zero]
      rw [show (∑ M ∈ S, if (a,b) ∈ M then W M else 0) = ∑ M ∈ Finset.univ.filter (fun M : Finset (A × B) => (a,b) ∈ M), W M by
        simp only [S,Finset.sum_filter]; apply Finset.sum_congr rfl; intro M _; by_cases h : W M = 0 <;> simp [h],mass]
      have pre : F ⁻¹' (↑(Finset.univ.filter (fun M : Finset (A × B) => (a,b) ∈ M)) : Set _) = {t | (a,b) ∈ G.E ∧ Int.fract (t + rA α a) ∈ Set.Ico (G.belowA x a b) (G.belowA x a b + x a b)} := by ext t; simpa using cell a b t
      rw [pre]; by_cases e : (a,b) ∈ G.E
      · simp only [e,true_and]; have ha := rowParts (x a) (G.rankA a) (fun j => (a,j) ∈ G.E) (hα.1.2.1 a) b (fun j hj he => G.rankA_inj a j b hj e he)
        have nonneg : 0 ≤ G.belowA x a b := add_nonneg (sub_nonneg.mpr (hα.1.2.2.1 a)) (Finset.sum_nonneg (fun j _ => hα.1.1 a j))
        have top : G.belowA x a b + x a b ≤ 1 := by unfold Instance.belowA lrA; linarith only [ha, Finset.sum_nonneg (s := Finset.univ.filter (fun j => (a,j) ∈ G.E ∧ G.rankA a j < G.rankA a b)) (fun j _ => hα.1.1 a j)]
        rw [cellLength _ _ _ nonneg top (by linarith [hα.1.1 a b])]; ring
      · simp [e,hα.1.2.1 a b e]
    rw [← eq]; exact (convex_convexHull ..).sum_mem (fun M _ => measureReal_nonneg) hsum (fun M h => subset_convexHull _ _ ⟨M,nz M (Finset.mem_filter.mp h).2,rfl⟩)
  · rintro y ⟨M,hm,rfl⟩; exact (incidPopular G M hm.1).mpr hm
