-- Prove2me | solution 1 for KeychainProblem.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:19:26.303231+00:00
-- url     : https://prove2.me/submissions/04ee60f6-e8c8-4f38-92f0-125f1ee511df

import Definitions.hex_26.hex_3e.Def_KeychainProblem_OrderSelection

open KeychainProblem

private theorem avg_le {α : Type} [Fintype α] (p : PMF α) (f : α → ℝ) (b : ℝ)
    (hf : ∀ a, f a ≤ b) : ∑ a, (p a).toReal * f a ≤ b := by
  have hp : ∑ a, (p a).toReal = 1 := by
    have ht := p.tsum_coe
    rw [tsum_fintype] at ht
    rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), ht, ENNReal.toReal_one]
  calc
    _ ≤ ∑ a, (p a).toReal * b := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
    _ = b := by rw [← Finset.sum_mul, hp, one_mul]

private theorem run_bounds {n m : ℕ} (π : OPolicy n m) (k : Fin n) (r : ℕ) (h : OHist n m) :
    0 ≤ kosRun π k r h ∧ kosRun π k r h ≤ r := by
  induction r generalizing h with
  | zero => simp [kosRun]
  | succ r ih =>
    rw [kosRun]
    constructor
    · apply Finset.sum_nonneg
      intro a _
      apply mul_nonneg ENNReal.toReal_nonneg
      cases a with
      | none => rfl
      | some p => exact add_nonneg (by split <;> norm_num) (ih _).1
    · apply avg_le
      intro a
      cases a with
      | none => positivity
      | some p =>
        have hb := (ih (h ++ [(p.1,p.2,decide (p.2 = k))])).2
        have hi : (if p.2 = k then (1 : ℝ) else 0) ≤ 1 := by split <;> norm_num
        change (if p.2 = k then 1 else 0) + _ ≤ (r.succ : ℝ)
        push_cast
        linarith


private def unused {n m : ℕ} (h : OHist n m) : Finset (Fin m) :=
  Finset.univ.filter fun j => j ∉ h.map Prod.fst

private lemma unused_step {n m : ℕ} (h : OHist n m) (j : Fin m) (k : Fin n) (b : Bool) :
    unused (h ++ [(j,k,b)]) = (unused h).erase j := by ext; simp [unused]; tauto

private theorem appearance_bound {n m : ℕ} {C : Fin m → Finset (Fin n)}
    {π : OPolicy n m} (hp : π.Valid C) (k : Fin n) (r : ℕ) (h : OHist n m) (ht : h.length+r ≤ m) :
    kosRun π k r h ≤ ((unused h).filter (fun j => k ∈ C j)).card := by
  induction r generalizing h with
  | zero => simp [kosRun]
  | succ r ih =>
    rw [kosRun]
    let f := fun (a : Option (Fin m × Fin n)) => match a with
      | some p => (if p.2=k then (1:ℝ) else 0) + kosRun π k r (h ++ [(p.1,p.2,decide (p.2=k))])
      | none => 0
    change ∑ a, (π h a).toReal * f a ≤ _
    calc
      _ = ∑ a, (π h a).toReal * (if π h a = 0 then 0 else f a) := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases hz : π h a = 0 <;> simp [hz]
      _ ≤ _ := by
        apply avg_le
        intro a
        split
        · positivity
        · rename_i hz
          obtain ⟨j,t,rfl,hj,hjt⟩ := hp h (by omega) a hz
          have hu : j ∈ unused h := by simpa [unused] using hj
          have hi := ih (h ++ [(j,t,decide (t=k))]) (by simp; omega)
          rw [unused_step, Finset.filter_erase] at hi
          dsimp only [f]
          by_cases he : t=k
          · subst t
            simp only [if_true]
            have hj' : j ∈ (unused h).filter (fun j => k ∈ C j) := Finset.mem_filter.mpr ⟨hu,hjt⟩
            have := Finset.card_erase_add_one hj'
            have hc : (((((unused h).filter fun j => k ∈ C j).erase j).card : ℝ) + 1) =
                ((unused h).filter fun j => k ∈ C j).card := by exact_mod_cast this
            simp only [decide_true] at hi ⊢
            linarith
          · simp only [he, if_false, zero_add] at *
            exact hi.trans (by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _))

private theorem mass_one {α : Type} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have ht := p.tsum_coe
  rw [tsum_fintype] at ht
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), ht, ENNReal.toReal_one]

private theorem avg_attains {α : Type} [Fintype α] (p : PMF α) (f : α → ℝ) (b : ℝ)
    (hf : ∀ a, f a ≤ b) (he : b ≤ ∑ a, (p a).toReal * f a) :
    ∃ a, p a ≠ 0 ∧ f a = b := by
  classical
  obtain ⟨a,ha⟩ := p.support_nonempty
  have hpos : 0 < (p a).toReal := ENNReal.toReal_pos ((p.mem_support_iff a).mp ha) (p.apply_ne_top _)
  refine ⟨a,(p.mem_support_iff a).mp ha, ?_⟩
  apply le_antisymm (hf _) 
  by_contra! hlt
  have := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hf i) ENNReal.toReal_nonneg)
    (Exists.intro a ⟨Finset.mem_univ _,mul_lt_mul_of_pos_left hlt hpos⟩)
  rw [← Finset.sum_mul,mass_one,one_mul] at this
  linarith

private noncomputable def tr (r : ℕ) : ℝ := (r : ℝ) * (r+1) / 2

private theorem tr_succ (r : ℕ) : tr (r+1) = tr r + (r+1) := by
  simp [tr]; ring

private noncomputable def branch {n m : ℕ} (π : OPolicy n m) (r : ℕ) (h : OHist n m)
    (S : Finset (Fin n)) (a : Option (Fin m × Fin n)) : ℝ :=
  match a with
  | none => 0
  | some (j,k) =>
    (if k ∈ S then 1 + kosRun π k r (h ++ [(j,k,true)]) else 0) +
      ∑ q ∈ S.erase k, kosRun π q r (h ++ [(j,k,false)])

private theorem branch_sum {n m : ℕ} (π : OPolicy n m) (r : ℕ) (h : OHist n m)
    (S : Finset (Fin n)) :
    ∑ k ∈ S, kosRun π k (r+1) h = ∑ a, (π h a).toReal * branch π r h S a := by
  simp only [kosRun]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  cases a with
  | none => simp [branch]
  | some jk =>
    rcases jk with ⟨j,k⟩
    simp only [branch]
    by_cases hk : k ∈ S
    · rw [← Finset.add_sum_erase S _ hk, if_pos hk]
      simp only [if_true, decide_true]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      simp [(Finset.ne_of_mem_erase hq).symm]
    · rw [if_neg hk, Finset.erase_eq_of_notMem hk,zero_add]
      apply Finset.sum_congr rfl
      intro q hq
      simp [show k ≠ q from fun e => hk (e ▸ hq)]

private theorem tri_bound {n m : ℕ} (π : OPolicy n m) (r : ℕ) (h : OHist n m) (S : Finset (Fin n)) :
    ∑ k ∈ S, kosRun π k r h ≤ tr r := by
  induction r generalizing h S with
  | zero => simp [kosRun,tr]
  | succ r ih =>
    rw [branch_sum]
    apply avg_le
    intro a
    cases a with
    | none => simp [branch,tr]; positivity
    | some jk =>
      rcases jk with ⟨j,k⟩
      dsimp only [branch]
      have hb := ih (h ++ [(j,k,false)]) (S.erase k)
      have hu := (run_bounds π k r (h ++ [(j,k,true)])).2
      rw [tr_succ]
      split <;> linarith

private theorem optimal_path {n : ℕ} (C : Fin n → Finset (Fin n))
    (π : OPolicy n n) (hp : π.Valid C) (r : ℕ) (h : OHist n n)
    (S : Finset (Fin n)) (ht : h.length+r = n) (hjlen : (unused h).card = r)
    (he : tr r ≤ ∑ k ∈ S, kosRun π k r h) :
    ∃ K J : Fin r → Fin n, Function.Injective K ∧ Function.Injective J ∧
      (∀ i, K i ∈ S) ∧ (∀ i, J i ∈ unused h) ∧ (∀ i j, i ≤ j → K i ∈ C (J j)) := by
  induction r generalizing h S with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,?_,?_,?_,?_,?_⟩ <;> intro i <;> exact i.elim0
  | succ r ih =>
    rw [branch_sum] at he
    have hbr (a) : branch π r h S a ≤ tr (r+1) := by
      cases a with
      | none => simp [branch,tr]; positivity
      | some jk =>
        rcases jk with ⟨j,k⟩
        have hb := tri_bound π r (h ++ [(j,k,false)]) (S.erase k)
        have hu := (run_bounds π k r (h ++ [(j,k,true)])).2
        dsimp only [branch]
        rw [tr_succ]
        split <;> linarith
    obtain ⟨a,ha,hea⟩ := avg_attains _ _ _ hbr he
    obtain ⟨j,k,rfl,hj,hkC⟩ := hp h (by omega) a ha
    have hju : j ∈ unused h := by simpa [unused] using hj
    have hb := tri_bound π r (h ++ [(j,k,false)]) (S.erase k)
    have hu := (run_bounds π k r (h ++ [(j,k,true)])).2
    simp only [branch,tr_succ] at hea
    have hk : k ∈ S := by by_contra hnot; simp [hnot] at hea hb; linarith
    rw [if_pos hk] at hea
    have hcnt : ((unused h).erase j).card = r := by
      have := Finset.card_erase_add_one hju
      omega
    obtain ⟨K,J,hKi,hJi,hKS,hJU,htri⟩ := ih (h ++ [(j,k,false)]) (S.erase k)
      (by simp; omega) (by rw [unused_step,hcnt]) (by linarith)
    simp only [unused_step, Finset.mem_erase] at hJU
    simp only [Finset.mem_erase] at hKS
    have allk : ∀ c ∈ (unused h).erase j, k ∈ C c := by
      have happ := appearance_bound hp k r (h ++ [(j,k,true)]) (by simp; omega)
      rw [unused_step] at happ
      have heq : ((unused h).erase j).filter (fun c => k ∈ C c) = (unused h).erase j := by
        apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        rw [hcnt]
        exact_mod_cast (by linarith : (r:ℝ) ≤ (((unused h).erase j).filter (fun c => k ∈ C c)).card)
      exact Finset.filter_eq_self.mp heq
    refine ⟨Fin.cons k K, Fin.cons j J, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun t => ?_) t <;>
        simp [hKi.eq_iff, fun i => (hKS i).1, fun i => (hKS i).1.symm]
    · intro i t
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun t => ?_) t <;>
        simp [hJi.eq_iff, fun i => (hJU i).1, fun i => (hJU i).1.symm]
    · exact Fin.forall_fin_succ.mpr ⟨hk,fun i => (hKS i).2⟩
    · exact Fin.forall_fin_succ.mpr ⟨hju,fun i => (hJU i).2⟩
    · intro i t
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun t => ?_) t
      · simp [hkC]
      · simp [allk _ (Finset.mem_erase.mpr (hJU _))]
      · simp
      · simpa using htri i t

private theorem equality_implies_triangle (n : ℕ) (hn : 0 < n) (C : Fin n → Finset (Fin n))
    (π : OPolicy n n) (hp : π.Valid C)
    (he : kosReward (uniformPrior n) π = ((n : ℝ)+1)/2) : PermEquivFullUpper (adjMatrix C) := by
  unfold kosReward uniformPrior at he
  rw [← Finset.mul_sum, one_div, ← div_eq_inv_mul, div_eq_iff (by exact_mod_cast hn.ne')] at he
  obtain ⟨K,J,hK,hJ,_,_,hf⟩ := optimal_path C π hp n [] Finset.univ (by simp)
    (by simp [unused]) (by unfold tr; linarith)
  exact ⟨Equiv.ofBijective K ((Finite.injective_iff_bijective).mp hK),
    Equiv.ofBijective J ((Finite.injective_iff_bijective).mp hJ),
    fun i j hij => decide_eq_true (hf i j hij)⟩

private def lastHit {n : ℕ} (h : OHist n n) : Option (Fin n) :=
  h.getLast?.bind fun e => if e.2.2 then some e.2.1 else none

private theorem policy_from_orders {n : ℕ} (C : Fin n → Finset (Fin n))
    (hC : ∀ j, (C j).Nonempty) (ρ γ : Equiv.Perm (Fin n)) :
    ∃ π : OPolicy n n, π.Valid C ∧ ∀ h (t : Fin n), h.length = t.val →
      ∀ k, (lastHit h).getD (ρ t) = k → γ t ∉ h.map Prod.fst → k ∈ C (γ t) →
        π h = PMF.pure (some (γ t,k)) := by
  classical
  have available (h : OHist n n) (ht : h.length < n) :
      ∃ a : Fin n × Fin n, a.1 ∉ h.map Prod.fst ∧ a.2 ∈ C a.1 := by
    have hx : ∃ j : Fin n, j ∉ h.map Prod.fst := by
      by_contra! hno
      have eh : (h.map Prod.fst).toFinset = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr (by simpa using hno)
      have hc := (h.map Prod.fst).toFinset_card_le
      rw [eh] at hc
      simp at hc
      omega
    obtain ⟨j,hj⟩ := hx
    obtain ⟨k,hk⟩ := hC j
    exact ⟨(j,k),hj,hk⟩
  let play (h : OHist n n) : Option (Fin n × Fin n) :=
    if ht : h.length < n then
      let t : Fin n := ⟨h.length,ht⟩
      let k := (lastHit h).getD (ρ t)
      if γ t ∉ h.map Prod.fst ∧ k ∈ C (γ t) then some (γ t,k)
      else some (available h ht).choose
    else none
  refine ⟨fun h => PMF.pure (play h), ?_, ?_⟩
  · intro h ht a ha
    have he : a = play h := by simpa [PMF.pure_apply] using ha
    subst a
    simp only [play,dif_pos ht]
    split
    · rename_i hleg
      exact ⟨_,_,rfl,hleg⟩
    · exact ⟨_,_,rfl,(available h ht).choose_spec⟩
  · rintro h ⟨t,ht⟩ hh k rfl hj hk
    change h.length = t at hh
    subst t
    simp only [play, dif_pos ht, if_pos (And.intro hj hk)]

private theorem triangle_implies_equality (n : ℕ) (hn : 0 < n) (C : Fin n → Finset (Fin n))
    (hC : ∀ j, (C j).Nonempty) (hu : PermEquivFullUpper (adjMatrix C)) :
    ∃ π : OPolicy n n, π.Valid C ∧ kosReward (uniformPrior n) π = ((n : ℝ)+1)/2 := by
  classical
  obtain ⟨ρ,γ,htri⟩ := hu
  have cover (i j : Fin n) (hij : i ≤ j) : ρ i ∈ C (γ j) := of_decide_eq_true (htri _ _ hij)
  obtain ⟨π,hπ,hplay⟩ := policy_from_orders C hC ρ γ
  have run (i : Fin n) (r : ℕ) (h : OHist n n) (ht : h.length + r = n)
      (hj : ∀ j : Fin n, h.length ≤ j.val → γ j ∉ h.map Prod.fst)
      (hhit : lastHit h = if i.val < h.length then some (ρ i) else none) :
      kosRun π (ρ i) r h = ((r - (i.val - h.length) : ℕ) : ℝ) := by
    induction r generalizing h with
    | zero => simp [kosRun]
    | succ r ih =>
      let t : Fin n := ⟨h.length,by omega⟩
      let k := if i ≤ t then ρ i else ρ t
      have hchoice : (lastHit h).getD (ρ t) = k := by
        rw [hhit]
        by_cases hlt : i.val < h.length
        · simp [k,hlt,show i ≤ t from Nat.le_of_lt hlt]
        · simp [hlt,k]
          intro he
          apply Fin.ext
          change i.val ≤ h.length at he
          change h.length = i.val
          omega
      have hk : k ∈ C (γ t) := by
        change (if i ≤ t then ρ i else ρ t) ∈ C (γ t)
        split
        · exact cover _ _ ‹_›
        · exact cover _ _ le_rfl
      have hit : k = ρ i ↔ i.val ≤ h.length := by
        by_cases he : i ≤ t
        · simp [k,he,show i.val ≤ h.length from he]
        · have hne : t ≠ i := fun h => he (le_of_eq h.symm)
          simp [k,he,hne, show ¬i.val ≤ h.length from he]
      have hp := hplay h t rfl k hchoice (hj t le_rfl) hk
      rw [kosRun,hp]
      simp only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero,
        ite_mul,one_mul,zero_mul, Finset.sum_ite_eq',Finset.mem_univ,if_true]
      let h' := h ++ [(γ t,k,decide (k = ρ i))]
      have hlen : h'.length = h.length+1 := by simp [h']
      have hs := ih h' (by omega) (by
        intro j hle
        have hjt : γ j ≠ γ t := fun e => by
          have := congrArg Fin.val (γ.injective e)
          change j.val = h.length at this
          omega
        simp [h',hjt,hj j (by omega)]) (by
        rw [hlen]
        by_cases he : k = ρ i
        · simp [lastHit,h',he,show i.val < h.length+1 by have := hit.mp he; omega]
        · simp [lastHit,h',he,show ¬i.val < h.length+1 by have := mt hit.mpr he; omega])
      change (if k = ρ i then 1 else 0) + kosRun π (ρ i) r h' = _
      rw [hs,hlen]
      by_cases he : k = ρ i
      · rw [if_pos he]
        have := hit.mp he
        norm_cast
        omega
      · rw [if_neg he,zero_add]
        congr 1
        have := mt hit.mpr he
        omega
  refine ⟨π,hπ,?_⟩
  unfold kosReward uniformPrior
  rw [← Finset.mul_sum, ← Equiv.sum_comp ρ]
  have hv (i : Fin n) : kosRun π (ρ i) n [] = ((n-i.val : ℕ) : ℝ) := by
    simpa using run i n [] (by simp) (by simp) (by simp [lastHit])
  simp_rw [hv]
  have hsum : (∑ i : Fin n, ((n-i.val : ℕ) : ℝ)) = n*(n+1)/2 := by
    have vals (i : Fin n) : ((n-i.val : ℕ) : ℝ) = n - (i.val : ℝ) :=
      Nat.cast_sub i.isLt.le
    simp_rw [vals]
    rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ))]
    have hg := congrArg (fun z : ℕ => (z : ℝ)) (Finset.sum_range_id_mul_two n)
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hg
    simp
    linarith
  rw [hsum]
  field_simp

theorem solution (n : ℕ) (hn : 0 < n) (C : Fin n → Finset (Fin n))
    (hC : ∀ j, (C j).Nonempty) :
    (∃ π : OPolicy n n, π.Valid C ∧ kosReward (uniformPrior n) π = ((n : ℝ) + 1) / 2) ↔
      PermEquivFullUpper (adjMatrix C) := by
  exact ⟨fun ⟨π,hp,he⟩ => equality_implies_triangle n hn C π hp he,
    triangle_implies_equality n hn C hC⟩
