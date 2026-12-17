-- Prove2me | solution 1 for MultidimBFM.theorem_4_7
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:27:08.386399+00:00
-- url     : https://prove2.me/submissions/7c90306a-48d8-43a2-9647-40ec45174a09

import Definitions.hex_8b.hex_5f.Def_SantaClausNSW_MaxMin_Machine
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs
import Mathlib
import Theorems.hex_0f.hex_df.Thm_MechanismDesign_IncentiveCompat_revenue_equivalence

section
open SantaClausNSW.MaxMin
namespace MultidimBFMTrace

private def asked (P : Program) (s : State) : Option (List ℚ) :=
  if s.halted then none else
    match P.getD s.pc Instr.halt with
    | .query _ j l => some (readList s.mem (⌊s.mem j⌋) (⌊s.mem l⌋).toNat)
    | _ => none

private theorem step_agree (P : Program) (s : State) (O O' : Oracle)
    (h : ∀ q ∈ asked P s, O q = O' q) : step P O s = step P O' s := by
  unfold step stepWith
  split
  · rfl
  · rename_i hrun
    simp only [asked,hrun] at h
    cases he : P.getD s.pc Instr.halt <;> simp_all

/-- Every reachable state has a witness execution with at most one oracle question per step.
Any oracle agreeing on those questions can reach the same state. -/
theorem trace {P : Program} {O : Oracle} (t : ℕ) (s z : State)
    (hz : z ∈ (run P O t s).support) :
    ∃ qs : List (List ℚ), qs.length ≤ t ∧ ∀ O' : Oracle,
      (∀ q ∈ qs, O q = O' q) → z ∈ (run P O' t s).support := by
  induction t generalizing s with
  | zero =>
    have H : z = s := by simpa [run,runWith] using hz
    exact ⟨[],by simp,by intros; simpa [run,runWith] using H⟩
  | succ t ih =>
    change z ∈ ((step P O s).bind (runWith (step P O) t)).support at hz
    obtain ⟨s',hs',hnext⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨qs,hlen,hqs⟩ := ih s' hnext
    refine ⟨(asked P s).toList ++ qs, ?_, ?_⟩
    · cases asked P s <;> simp <;> omega
    · intro O' agree
      have hs := step_agree P s O O' (fun q h => agree q (by simp only [List.mem_append,Option.mem_toList]; exact Or.inl h))
      apply (PMF.mem_support_bind_iff _ _ _).mpr
      exact ⟨s',hs ▸ hs',hqs O' (fun q h => agree q (by simp [h]))⟩
end MultidimBFMTrace
end

section
open MultidimBFM Finset
namespace MultidimBFMLP

variable {n : ℕ}
private def eligible (e : Fin n) (d : ℕ) (H : Option (Finset (Fin n))) (T : Finset (Fin n)) : Prop :=
  e ∉ T ∧ T.card ≤ d ∧ some T ≠ H

def rank (d : ℕ) (H : Option (Finset (Fin n))) (A : Finset (Fin n)) : ℕ :=
  if some A = H then A.card-1 else min d A.card

private theorem rank_witness (e : Fin n) (d : ℕ) (H : Option (Finset (Fin n)))
    (hd : 0 < d) (hH : ∀ K ∈ H, K.card = d) (A : Finset (Fin n)) (he : e ∉ A) :
    ∃ T ⊆ A, eligible e d H T ∧ T.card = rank d H A := by
  classical
  have chooseT (B : Finset (Fin n)) (k : ℕ) (h : k ≤ B.card) :=
    Finset.exists_subset_card_eq h
  by_cases ha : some A = H
  · have cardA : A.card = d := hH A ha.symm
    obtain ⟨z,hz⟩ := card_pos.mp (cardA ▸ hd)
    refine ⟨A.erase z,erase_subset _ _,⟨fun hh => he (mem_of_mem_erase hh),?_,?_⟩,?_⟩
    · rw [card_erase_of_mem hz,cardA]; omega
    · intro hh
      have g := hH _ hh.symm
      rw [card_erase_of_mem hz,cardA] at g
      omega
    · simp [rank,ha,card_erase_of_mem hz]
  · obtain ⟨T,hT,ht⟩ := chooseT A (min d A.card) (min_le_right _ _)
    by_cases hh : some T = H
    · have td := hH T hh.symm
      have neq : T ≠ A := by rintro rfl; exact ha hh
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT,neq⟩)
      obtain ⟨z,hz⟩ := card_pos.mp (td ▸ hd)
      obtain ⟨U,hU,hu⟩ := chooseT (A.erase z) d (by rw [card_erase_of_mem (hT hz)]; omega)
      have sub := hU.trans (erase_subset z A)
      refine ⟨U,sub,⟨fun h => he (sub h),hu.le,?_⟩,by simp [rank,ha,hu,td ▸ lt.le]⟩
      rintro eq
      have et : U = T := Option.some.inj (eq.trans hh.symm)
      exact (notMem_erase _ _) (hU (et ▸ hz))
    · exact ⟨T,hT,⟨fun h => he (hT h),ht.trans_le (min_le_left _ _),hh⟩,by simp [rank,ha,ht]⟩

private theorem rank_bound (e : Fin n) (d : ℕ) (H : Option (Finset (Fin n)))
    (hH : ∀ K ∈ H, K.card = d) (A T : Finset (Fin n)) (h : eligible e d H T) :
    (A ∩ T).card ≤ rank d H A := by
  have ht := card_le_card (inter_subset_right : A ∩ T ⊆ T)
  have ha := card_le_card (inter_subset_left : A ∩ T ⊆ A)
  unfold rank
  split_ifs with eq
  · have hne : A ∩ T ≠ A := by
      intro he
      have sub : A ⊆ T := he ▸ inter_subset_right
      have same := eq_of_subset_of_card_le sub (by simpa [hH _ eq.symm] using h.2.1)
      exact h.2.2 (same ▸ eq)
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,hne⟩)
    omega
  · exact le_min (ht.trans h.2.1) ha

noncomputable def rankVal (e : Fin n) (d : ℕ) (W : ℝ) (H : Option (Finset (Fin n)))
    (A : Finset (Fin n)) : ℝ :=
  max (rank d H (A.erase e) : ℝ) ((if e ∈ A then W else 0) - (A.erase e).card)

private noncomputable def indic (T : Finset (Fin n)) (j : Fin n) : ℝ := if j ∈ T then 1 else 0
private noncomputable def starClause (e : Fin n) (W : ℝ) (j : Fin n) : ℝ := if j=e then W else -1

private theorem sumInd (S T : Finset (Fin n)) : ∑ j ∈ S, indic T j = ((S ∩ T).card : ℝ) := by
  simp [indic,←Finset.sum_filter,filter_mem_eq_inter]
private theorem sumStar (S : Finset (Fin n)) (e : Fin n) (W : ℝ) :
    ∑ j ∈ S, starClause e W j = (if e ∈ S then W else 0) - (S.erase e).card := by
  have f (j : Fin n) : starClause e W j = (if j = e then W else 0) - (if j ≠ e then 1 else 0) := by
    unfold starClause; split_ifs <;> simp_all
  simp only [f,sum_sub_distrib,← Finset.sum_filter,Finset.filter_ne',sum_const,nsmul_eq_mul,mul_one]
  by_cases h : e ∈ S <;> simp [Finset.filter_eq',h]

theorem rank_xos (e : Fin n) (d : ℕ) (W : ℝ) (H : Option (Finset (Fin n)))
    (hd : 0 < d) (hH : ∀ K ∈ H, K.card = d) : CompDesignBFM.IsXOS (rankVal e d W H) := by
  classical
  let fam := univ.filter (eligible e d H)
  refine ⟨insert (starClause e W) (fam.image indic),fun S => ?_⟩
  let A := S.erase e
  obtain ⟨T,hs,hT,hcard⟩ := rank_witness e d H hd hH A (notMem_erase _ _)
  have ordinary : ∀ U, eligible e d H U → ∑ j ∈ S, indic U j ≤ (rank d H A : ℝ) := by
    intro U hu
    have eq : S ∩ U = A ∩ U := by ext j; simp [A]; grind [hu.1]
    rw [sumInd,eq]
    exact_mod_cast rank_bound e d H hH A U hu
  have hval : ∑ j ∈ S, indic T j = (rank d H A : ℝ) := by
    rw [sumInd,inter_eq_right.mpr (hs.trans (erase_subset _ _)),hcard]
  constructor
  · unfold rankVal
    rcases le_total ((if e ∈ S then W else 0) - (S.erase e).card) (rank d H A : ℝ) with h|h
    · rw [max_eq_left h]
      exact ⟨indic T,by simp [fam]; exact Or.inr ⟨T,hT,rfl⟩,hval⟩
    · rw [max_eq_right h]
      exact ⟨starClause e W,by simp,sumStar _ _ _⟩
  · rintro _ ⟨a,ha,rfl⟩
    change a ∈ insert (starClause e W) (fam.image indic) at ha
    rcases mem_insert.mp ha with rfl|ha
    · exact (sumStar _ _ _).trans_le (le_max_right _ _)
    · obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
      exact (ordinary U (mem_filter.mp hu).2).trans (le_max_left _ _)
end MultidimBFMLP
end

section
open MultidimBFM Finset
namespace MultidimBFMLP
variable {n : ℕ}

theorem rank_le_card (d : ℕ) (H : Option (Finset (Fin n))) (A : Finset (Fin n)) :
    rank d H A ≤ A.card := by unfold rank; split_ifs <;> omega

theorem rank_mono (d : ℕ) (H : Option (Finset (Fin n))) (hc : ∀ K ∈ H, K.card = d)
    {A B : Finset (Fin n)} (h : A ⊆ B) : rank d H A ≤ rank d H B := by
  by_cases eq : A = B
  · subst B; rfl
  have ht := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,eq⟩)
  unfold rank
  split_ifs with ha hb hb
  · exact False.elim (eq (Option.some.inj (ha.trans hb.symm)))
  · have := hc A ha.symm; omega
  · have := hc B hb.symm; omega
  · omega

theorem rank_val_ordinary (e : Fin n) (d : ℕ) (W : ℝ) (H) (A : Finset (Fin n)) (h : e ∉ A) :
    rankVal e d W H A = rank d H A := by
  simp only [rankVal,if_neg h,erase_eq_of_notMem h,zero_sub,max_eq_left_iff]
  exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)


theorem rank_val_star (e : Fin n) (d : ℕ) (W : ℝ) (H) (hw : 0 < W) :
    rankVal e d W H {e} = W := by
  have z : rank d H (∅ : Finset (Fin n)) = 0 := Nat.eq_zero_of_le_zero (by simpa using rank_le_card d H (∅ : Finset (Fin n)))
  simp [rankVal,z,hw.le]

theorem rank_val_lt (e : Fin n) (d : ℕ) (W : ℝ) (H) (hw : (n:ℝ) < W)
    (A : Finset (Fin n)) (hne : A ≠ {e}) : rankVal e d W H A < W := by
  have upper : rank d H (A.erase e) ≤ n := (rank_le_card ..).trans (by simpa using (A.erase e).card_le_univ)
  unfold rankVal
  apply max_lt_iff.mpr
  refine ⟨(Nat.cast_le.mpr upper).trans_lt hw,?_⟩
  split_ifs with h
  · have ne : (A.erase e).Nonempty := by
      by_contra! hem
      exact hne (by simpa [hem] using (insert_erase h).symm)
    have hp : 0 < ((A.erase e).card : ℝ) := by exact_mod_cast ne.card_pos
    linarith
  · have h0 : 0 ≤ (n:ℝ) := by positivity
    have h1 : 0 ≤ ((A.erase e).card : ℝ) := by positivity
    linarith

noncomputable def atomCost (e : Fin n) (t : ℝ) (S : Finset (Fin n)) := if e ∈ S then t else 0
noncomputable def market (e : Fin n) (t : ℝ) : Profile n n :=
  fun i S => if i=e then atomCost e t S else 0
def marketClass (e : Fin n) (i : Fin n) : Set (CostFn n) :=
  if i=e then {c | ∃ t : ℝ, 1 ≤ t ∧ c = atomCost e t} else {fun _ => 0}

theorem market_mem (e : Fin n) (t : ℝ) (ht : 1 ≤ t) : InClass (marketClass e) (market e t) := by
  intro i
  by_cases hi : i=e
  · subst i
    simp only [marketClass,ite_true,Set.mem_setOf_eq]
    exact ⟨t,ht,by funext S; simp [market]⟩
  · simp only [marketClass,if_neg hi,Set.mem_singleton_iff]; funext S; simp [market,hi]

theorem market_valid (e : Fin n) : IsCostClass id (marketClass e) := by
  intro i c h
  by_cases hi : i=e
  · subst i
    obtain ⟨t,ht,rfl⟩ : ∃ t, 1 ≤ t ∧ c = atomCost e t := by simpa [marketClass] using h
    refine ⟨by simp [atomCost,G],by simp [atomCost],?_⟩
    intro S T hs
    simp only [atomCost]
    split_ifs <;> grind
  · have he : c = fun _ => 0 := by simpa [marketClass,hi] using h
    subst c
    exact ⟨fun _ => rfl,rfl,fun _ _ _ => le_rfl⟩

theorem market_total (e : Fin n) (t : ℝ) (A : Finset (Fin n)) :
    totalCost id (market e t) A = if e ∈ A then t else 0 := by
  simp [totalCost,market,atomCost,G]

theorem sampleStar (e : Fin n) (d : ℕ) (H) (hc : ∀ K ∈ H, K.card=d) (W t : ℝ)
    (A : Finset (Fin n)) (he : e ∉ A) :
    lpStar id (rankVal e d W H) 1 (market e t) A = (rank d H A : ℝ) := by
  classical
  let v := rankVal e d W H
  let point (S : Finset (Fin n)) : ℝ := if S = A then 1 else 0
  have hp : IsBFLPFeasible id 1 (market e t) A point := by
    refine ⟨fun S => by simp [point]; split_ifs <;> norm_num,fun S hn => if_neg (by grind),?_,?_⟩
    · simp [point,mul_ite,market_total,he]
    · simp [point]
  let vals := (fun x : Finset (Fin n) → ℝ => ∑ S, v S * x S) '' {x | IsBFLPFeasible id 1 (market e t) A x}
  have member : (rank d H A : ℝ) ∈ vals := ⟨point,hp,by simp [v,point,mul_ite,rank_val_ordinary _ _ _ _ _ he]⟩
  have upper : ∀ z ∈ vals, z ≤ rank d H A := by
    rintro z ⟨x,hx,rfl⟩
    calc
      _ ≤ ∑ S, (rank d H A : ℝ) * x S := by
        apply sum_le_sum
        intro S _
        by_cases hs : S ⊆ A
        · apply mul_le_mul_of_nonneg_right _ (hx.1 _)
          rw [show v S = _ from rank_val_ordinary _ _ _ _ _ (fun h => he (hs h))]
          exact_mod_cast rank_mono d H hc hs
        · simp [hx.2.1 _ hs]
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) hx.2.2.2
  exact le_antisymm (csSup_le ⟨_,member⟩ upper) (le_csSup ⟨_,upper⟩ member)
end MultidimBFMLP
end

section
namespace MultidimBFMLP

/-- The feasible value at purchase probability q is at most min(L, D+(W-D)q).
An optimal solution must compete with the best outcome excluding the seller,
and with the mixture reaching the cap. -/
theorem purchase_probability {W D L t q V : ℝ} (hL : 0 < L) (ht : 0 < t) (hd : D < L)
    (hw : L < W) (hq : 0 ≤ q) (hV : V ≤ L) (henv : V ≤ D+(W-D)*q)
    (hbase : D ≤ V-L*t*q)
    (hcap : L-L*t*((L-D)/(W-D)) ≤ V-L*t*q) :
    (t < (W-D)/L → q = (L-D)/(W-D) ∧ V = D+(W-D)*q) ∧
    ((W-D)/L < t → q = 0) ∧
    (t = (W-D)/L → q ≤ (L-D)/(W-D)) := by
  let x := (L-D)/(W-D)
  have w : 0 < W-D := by linarith
  have hxe : (W-D)*x = L-D := by dsimp [x]; field_simp
  change L-L*t*x ≤ _ at hcap
  have upper : q ≤ x := by
    by_contra! hh
    nlinarith [mul_lt_mul_of_pos_left hh (mul_pos hL ht)]
  refine ⟨?_,?_,fun _ => upper⟩
  · intro h
    have hcost : 0 < (W-D)-L*t := by have := (lt_div_iff₀ hL).mp h; linarith
    have lower : x ≤ q := by
      by_contra! hh
      nlinarith [mul_pos hcost (sub_pos.mpr hh)]
    have eq := le_antisymm upper lower
    exact ⟨eq,by rw [eq]; linarith [show V = L by rw [eq] at hcap; linarith]⟩
  · intro h
    have hcost : 0 < L*t-(W-D) := by have := (div_lt_iff₀ hL).mp h; linarith
    by_contra hn
    nlinarith [mul_pos hcost (lt_of_le_of_ne hq (Ne.symm hn))]

/-- If an input parameter lowers the mass q of a purchased singleton by dq and
its expected payment by dm, its conditional payment increases whenever dm/dq
is below the old conditional payment. -/
theorem conditional_payment_changes {p q dp dq T : ℝ} (hq : 0 < q-dq) (hd : 0 < dq)
    (h : dp < T*dq) (hp : T*q ≤ p) : p/q < (p-dp)/(q-dq) := by
  rw [div_lt_div_iff₀ (by linarith) hq]
  nlinarith [mul_lt_mul_of_pos_right h (by linarith : 0 < q),mul_le_mul_of_nonneg_right hp hd.le]

end MultidimBFMLP
end

section
open MultidimBFM Finset
namespace MultidimBFMLP
variable {n : ℕ}
private abbrev F (n : ℕ) := Finset (Fin n)

noncomputable def mass (e : Fin n) (x : F n → ℝ) := ∑ S, if e ∈ S then x S else 0
noncomputable def value (v x : F n → ℝ) := ∑ S, v S*x S

private noncomputable def pt (A : F n) (S : F n) : ℝ := if S = A then 1 else 0
private noncomputable def coin (A B : F n) (q : ℝ) (S : F n) :=
  pt A S*q + pt B S*(1-q)
private theorem act_coin (g : F n → ℝ) (A B : F n) (q : ℝ) :
    ∑ S, g S * coin A B q S = g A * q + g B * (1-q) := by
  simp [coin,pt,mul_add,←mul_assoc,←sum_mul,mul_ite,sum_add_distrib]
private theorem coin_feas (v : F n → ℝ) {A B U : F n} (ha : A ⊆ U) (hb : B ⊆ U) {q L : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (h : v A*q+v B*(1-q) ≤ L) :
    IsCDLPFeasible v U L (coin A B q) := by
  refine ⟨fun S => ?_,fun S hs => ?_,(act_coin ..).trans_le h,?_⟩
  · unfold coin pt; split_ifs <;> linarith
  · simp [coin,pt,show S ≠ A by rintro rfl; contradiction,show S ≠ B by rintro rfl; contradiction]
  · simpa using (act_coin (fun _ => 1) A B q).le

private theorem cap_obj (e : Fin n) (v : F n → ℝ) (L t : ℝ) (x : F n → ℝ) :
    cdlpObj id v (market e t) L x = value v x - L*t*mass e x := by
  unfold cdlpObj value mass
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  rw [market_total]
  split_ifs <;> ring

private theorem mass_coin (e : Fin n) {A B : F n} (ha : e ∈ A) (hb : e ∉ B) (q : ℝ) :
    mass e (coin A B q) = q := by
  simpa [mass,ite_mul,ha,hb] using act_coin (fun S => if e ∈ S then 1 else 0) A B q

theorem optimal_mass {e : Fin n} {v : F n → ℝ} {L t D W : ℝ} {U B : F n} {x : F n → ℝ}
    (opt : IsCDLPOptimal id v (market e t) U L L x) (he : e ∈ U) (hB : B ⊆ U)
    (hfree : e ∉ B) (vB : v B = D) (vE : v {e} = W) (v0 : v ∅ = 0)
    (hs : ∀ S ⊆ U, e ∉ S → v S ≤ D) (hW : ∀ S, S ≠ {e} → v S < W)
    (ht : 0 < t) (hL : 0 < L) (hD : 0 ≤ D) (hw : L < W) :
    let q := mass e x
    (L ≤ D → q = 0) ∧
    (D < L →
      (t < (W-D)/L → q = (L-D)/(W-D) ∧ ∀ S, e ∈ S → S ≠ {e} → x S = 0) ∧
      ((W-D)/L < t → q = 0) ∧ (q ≤ (L-D)/(W-D))) := by
  classical
  let q := mass e x
  let V := value v x
  have q0 : 0 ≤ q := sum_nonneg (fun S _ => by split_ifs <;> simp [opt.1.1])
  have compare {y} (hy : IsCDLPFeasible v U L y) :
      value v y - L*t*mass e y ≤ V-L*t*q := by simpa only [cap_obj] using opt.2 y hy
  have cap : V ≤ L := opt.1.2.2.1
  have cmp (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (h : W*a + D*(1-a) ≤ L) :
      W*a + D*(1-a) - L*t*a ≤ V-L*t*q := by
    have F := coin_feas v (singleton_subset_iff.mpr he) hB ha ha' (by simpa [vE,vB] using h)
    simpa only [value,act_coin,mass_coin e (mem_singleton_self _) hfree,vE,vB] using compare F
  constructor
  · intro h
    have dp := hL.trans_le h
    let a := L/D
    have ha : 0 ≤ a := div_nonneg hL.le dp.le
    have ha' : a ≤ 1 := (div_le_one dp).mpr h
    have da : D*a = L := by dsimp [a]; field_simp
    have F := coin_feas v hB (empty_subset U) ha ha' (by rw [vB,v0,zero_mul,add_zero,da])
    have m0 : mass e (coin B ∅ a) = 0 := by
      simpa [mass,ite_mul,hfree] using act_coin (fun S => if e ∈ S then 1 else 0) B ∅ a
    have h1 := compare F
    simp [value,act_coin,vB,v0,da,m0] at h1
    exact le_antisymm (by by_contra! H; nlinarith [mul_pos (mul_pos hL ht) H]) q0
  · intro hd
    let r := (L-D)/(W-D)
    have pos : 0 < W-D := by linarith
    have r0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hd.le) pos.le
    have r1 : r ≤ 1 := (div_le_one pos).2 (by linarith)
    have eq : (W-D)*r = L-D := by dsimp [r]; field_simp
    have vR : W*r+D*(1-r) = L := by linarith
    have low := cmp 0 le_rfl (by norm_num) (by linarith)
    have high := cmp r r0 r1 vR.le
    rw [vR] at high
    let g (S : F n) := if e ∈ S then W else D
    have le (S) : v S*x S ≤ g S*x S := by
      by_cases hm : S ⊆ U
      · apply mul_le_mul_of_nonneg_right _ (opt.1.1 _)
        by_cases h : e ∈ S
        · rw [show g S = W by simp [g,h]]
          rcases eq_or_ne S {e} with rfl|hn
          · exact vE.le
          · exact (hW _ hn).le
        · simp [g,h,hs S hm h]
      · simp [opt.1.2.1 S hm]
    have ge : (∑ S, g S*x S) ≤ D+(W-D)*q := by
      have eq' : (∑ S, g S*x S) = D*(∑ S,x S)+(W-D)*q := by
        unfold q mass
        rw [mul_sum,mul_sum,←sum_add_distrib]
        apply sum_congr rfl; intro S _
        unfold g; split_ifs <;> ring
      rw [eq']; gcongr; exact mul_le_of_le_one_right hD opt.1.2.2.2
    have vl : V ≤ ∑ S, g S*x S := sum_le_sum (fun S _ => le S)
    have Hp := purchase_probability hL ht hd hw q0 cap (vl.trans ge) (by simpa using low) high
    have ub : q ≤ r := by
      by_contra! bad
      nlinarith [mul_lt_mul_of_pos_left bad (mul_pos hL ht)]
    refine ⟨fun H => ⟨(Hp.1 H).1,?_⟩,Hp.2.1,ub⟩
    intro S h hn
    by_contra nz
    have strict := mul_lt_mul_of_pos_right (hW S hn) (lt_of_le_of_ne (opt.1.1 _) (Ne.symm nz))
    have lt : V < ∑ S, g S*x S := sum_lt_sum (fun T _ => le T) ⟨S,mem_univ _,by simpa [g,h] using strict⟩
    linarith [(Hp.1 H).2]
end MultidimBFMLP
end

section
open MechanismDesign.IncentiveCompat Finset
namespace MultidimBFMLP

theorem transfer_unique (q p f : ℝ → ℝ)
    (hp : ∀ x ≥ 1, ∀ y ≥ 1, p y - x * q y ≤ p x - x * q x)
    (hf : ∀ x ≥ 1, ∀ y ≥ 1, f y - x * q y ≤ f x - x * q x)
    (b : ℝ) (hb : 1 ≤ b) (heq : p b = f b) : p 1 = f 1 := by
  let S : Set (Fin 1 → ℝ) := {θ | 1 ≤ θ 0}
  let w (a : ℝ) (θ : Fin 1 → ℝ) := -a * θ 0
  let mk (x : ℝ) (hx : 1 ≤ x) : S := ⟨fun _ => x,hx⟩
  have con : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change 1 ≤ a*(x 0)+b*(y 0)
    change 1 ≤ x 0 at hx
    change 1 ≤ y 0 at hy
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hx),mul_nonneg hb (sub_nonneg.mpr hy)]
  have cv (a : ℝ) : ConvexOn ℝ S (w a) := by
    refine ⟨con,?_⟩
    intro x _ y _ t s _ _ _
    change -a*(t*x 0+s*y 0) ≤ t*(-a*x 0)+s*(-a*y 0)
    linarith only [show -a*(t*x 0+s*y 0) = t*(-a*x 0)+s*(-a*y 0) by ring]
  have cont (a : ℝ) : ContinuousOn (w a) S := by unfold w; fun_prop
  let Q (θ : S) := q (θ.val 0)
  let tr (g : ℝ → ℝ) (θ : S) := -g (θ.val 0)
  have H (g : ℝ → ℝ) (h : ∀ x ≥ 1, ∀ y ≥ 1, g y - x*q y ≤ g x - x*q x) :
      IsIC (fun a (θ : S) => w a θ.val) ⟨Q,tr g⟩ := by
    intro x y
    change -q _ * _ - -g _ ≤ -q _ * _ - -g _
    linarith [h (x.val 0) x.property (y.val 0) y.property]
  obtain ⟨z,hz⟩ := (revenue_equivalence S con ⟨(mk 1 le_rfl).val,(mk 1 le_rfl).property⟩ w cv cont Q (tr p) (H p hp) (tr f)).1 (H f hf)
  have h₁ : -f 1 = -p 1 + z := hz (mk 1 le_rfl)
  have h₂ : -f b = -p b + z := hz (mk b hb)
  linarith

theorem threshold_transfer {ι : Type*} [Fintype ι] (T x : ι → ℝ) (q : ℝ → ι → ℝ)
    (bound : ∀ t ≥ 1, ∀ i, 0 ≤ q t i ∧ q t i ≤ x i)
    (low : ∀ t ≥ 1, ∀ i, t < T i → q t i = x i)
    (high : ∀ t ≥ 1, ∀ i, T i < t → q t i = 0)
    (p : ℝ → ℝ)
    (hp : ∀ t ≥ 1, ∀ s ≥ 1, p s - t*(∑ i, q s i) ≤ p t - t*(∑ i, q t i))
    (b : ℝ) (hb : 1 ≤ b) (hbig : ∀ i, T i < b) (hz : p b = 0) :
    p 1 = ∑ i, T i * q 1 i := by
  let f (s : ℝ) := ∑ i, T i*q s i
  apply transfer_unique (fun s => ∑ i, q s i) p f hp _ b hb
  · simp [f,high b hb _ (hbig _),hz]
  · intro t ht s hs
    simp only [f,mul_sum,←sum_sub_distrib,←sub_mul]
    apply sum_le_sum
    intro i _
    rcases lt_trichotomy t (T i) with h|h|h
    · rw [low t ht i h]
      exact mul_le_mul_of_nonneg_left (bound s hs i).2 (by linarith)
    · simp [h]
    · rw [high t ht i h,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (bound s hs i).1
end MultidimBFMLP
end

section
open MultidimBFM Finset
namespace MultidimBFMLP
variable {n : ℕ}
abbrev goodH (d : ℕ) (H : Option (Finset (Fin n))) := ∀ K ∈ H, K.card=d
noncomputable def capL (d : ℕ) (H : Option (Finset (Fin n))) (w : Split n) : ℝ :=
  (rank d H (U1 id w) : ℝ)/2
noncomputable def bestD (e : Fin n) (d : ℕ) (H : Option (Finset (Fin n))) (w : Split n) : ℝ :=
  rank d H ((U2 id w).erase e)
def active (e : Fin n) (d : ℕ) (H) (w : Split n) :=
  e ∈ U2 id w ∧ bestD e d H w < capL d H w
open Classical in
noncomputable def qty (e : Fin n) (d : ℕ) (H : Option (Finset (Fin n))) (W : ℝ) (w : Split n) : ℝ :=
  if active e d H w then (capL d H w-bestD e d H w)/(W-bestD e d H w) else 0
open Classical in
noncomputable def thresh (e : Fin n) (d : ℕ) (H : Option (Finset (Fin n))) (W : ℝ) (w : Split n) : ℝ :=
  if active e d H w then (W-bestD e d H w)/(capL d H w) else 0

theorem rank_le_d (d : ℕ) (H : Option (Finset (Fin n))) (hc : goodH d H) (A : Finset (Fin n)) :
    rank d H A ≤ d := by unfold rank; split_ifs with ha; have := hc _ ha.symm; omega; exact min_le_left _ _

theorem active_bounds (e : Fin n) (d : ℕ) (H) (hc : goodH d H) (W : ℝ)
    (hw : 10*(d:ℝ)+1 < W) (w : Split n) (h : active e d H w) :
    1 < thresh e d H W w ∧ thresh e d H W w < 2*W+1 := by
  have D : bestD e d H w ≤ (d:ℝ) := Nat.cast_le.mpr (rank_le_d d H hc _)
  have L : capL d H w ≤ (d:ℝ)/2 := by
    unfold capL; gcongr; exact rank_le_d d H hc _
  have D0 : 0 ≤ bestD e d H w := Nat.cast_nonneg _
  have L0 := D0.trans_lt h.2
  have LL : (1:ℝ)/2 ≤ capL d H w := by
    unfold capL at *
    have H' : (0:ℝ) < rank d H (U1 id w) := by linarith
    have pos := Nat.cast_pos.mp H'
    exact div_le_div_of_nonneg_right (by exact_mod_cast pos) (by norm_num)
  have wp : 0 < W := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  simp only [thresh,if_pos h]
  refine ⟨(lt_div_iff₀ L0).2 (by linarith), (div_lt_iff₀ L0).2 ?_⟩
  nlinarith [mul_nonneg (show 0 ≤ 2*W+1 by linarith) (sub_nonneg.mpr LL)]

noncomputable def raw (e : Fin n) (v : Finset (Fin n) → ℝ)
    (sel : Split n → Profile n n → Finset (Fin n) → ℝ) (t : ℝ) (w : Split n) (S : Finset (Fin n)) :=
  if 0 < lpV1 id v 1 (market e t) w then sel w (market e t) S else 0

theorem raw_law (e : Fin n) (d : ℕ) (H) (hc : goodH d H) (W : ℝ) (hw : (n:ℝ) < W)
    (hwd : 10*(d:ℝ)+1 < W) (sel) (hs : IsBFInExpSel id (marketClass e) (rankVal e d W H) 1 (1/2) sel)
    (t : ℝ) (ht : 1 ≤ t) (w : Split n) :
    let v := rankVal e d W H
    let xs := raw e v sel t w
    let q := mass e xs
    0 ≤ q ∧ q ≤ qty e d H W w ∧
      (t < thresh e d H W w → q = qty e d H W w) ∧
      (thresh e d H W w < t → q = 0) ∧
      (t = 1 → ∀ S, e ∈ S → S ≠ {e} → xs S = 0) := by
  classical
  dsimp only
  let v := rankVal e d W H
  let c := market e t
  let x := sel w c
  let U := U2 id w
  let B := U.erase e
  let D := bestD e d H w
  let L := capL d H w
  have wp : 0 < W := (Nat.cast_nonneg n).trans_lt hw
  have pos : 0 < t := by linarith
  have L0 : 0 ≤ L := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  have La : L ≤ (d:ℝ)/2 := by
    unfold L capL; gcongr; exact rank_le_d d H hc _
  have lW : L < W := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  change let xs := raw e v sel t w
    let q := mass e xs
    0 ≤ q ∧ q ≤ qty e d H W w ∧
      (t < thresh e d H W w → q = qty e d H W w) ∧
      (thresh e d H W w < t → q = 0) ∧
      (t = 1 → ∀ S, e ∈ S → S ≠ {e} → xs S = 0)
  by_cases branch : 0 < lpV1 id v 1 c w
  · have rawEq : raw e v sel t w = x := by funext S; exact if_pos branch
    change 0 ≤ mass e (raw e v sel t w) ∧ _
    rw [rawEq]
    have O := hs w c (market_mem _ _ ht) branch
    have xn := O.1.1
    have q0 : 0 ≤ mass e x := sum_nonneg (fun S _ => by split_ifs <;> simp [x,xn])
    by_cases he : e ∈ U
    · have he' : e ∉ U1 id w := by simpa [U,U2,U1] using he
      have lval : lpV1 id v 1 c w = (rank d H (U1 id w) : ℝ) := sampleStar e d H hc W t _ he'
      rw [lval] at O
      have OP : IsCDLPOptimal id v c U L L x := by simpa only [div_one,capL,L,div_eq_mul_inv,one_mul,inv_one,mul_comm] using O
      have Z : v ∅ = 0 := by simp [v,rank_val_ordinary,rank]
      have hsB (S : Finset (Fin n)) (h : S ⊆ U) (heS : e ∉ S) : v S ≤ D := by
        rw [show v S = _ from rank_val_ordinary e d W H S heS]
        exact Nat.cast_le.mpr (rank_mono d H hc (subset_erase.mpr ⟨h,heS⟩))
      have hp := optimal_mass OP he (erase_subset e U) (notMem_erase e U)
        (rank_val_ordinary e d W H B (notMem_erase e U)) (rank_val_star e d W H wp) Z
        hsB
        (rank_val_lt e d W H hw) pos (by unfold L capL; linarith) D0 lW
      by_cases act : active e d H w
      · have hm := hp.2 act.2
        simp only [qty,thresh,if_pos act,rawEq]
        refine ⟨q0,hm.2.2,fun h => (hm.1 h).1,hm.2.1,?_⟩
        rintro rfl
        have hh := (active_bounds e d H hc W hwd w act).1
        simp [thresh,act] at hh
        exact (hm.1 hh).2
      · have dz : L ≤ D := le_of_not_gt (fun hl => act ⟨he,hl⟩)
        have no := hp.1 dz
        simp only [qty,thresh,if_neg act,rawEq,no,le_refl,true_and,implies_true]
        intro _ S hem _
        have le : (if e ∈ S then x S else 0) ≤ mass e x :=
          single_le_sum (f := fun T => if e ∈ T then x T else 0) (fun T _ => by split_ifs <;> simp [x,xn]) (mem_univ S)
        exact le_antisymm (by simpa only [if_pos hem,no] using le) (xn S)
    · have act : ¬ active e d H w := fun h => he h.1
      have no (S) (heS : e ∈ S) : x S = 0 := O.1.2.1 S (fun h => he (h heS))
      have mq : mass e x = 0 := by apply sum_eq_zero; intro S _; split_ifs with h; exact no _ h; rfl
      simp only [qty,thresh,if_neg act,rawEq,mq,le_refl,implies_true,true_and]; exact fun _ S hh _ => no S hh
  · have rawEq : raw e v sel t w = fun _ => 0 := by funext S; exact if_neg branch
    have act : ¬active e d H w := by
      intro h
      have he' : e ∉ U1 id w := by simpa [U1,U2] using h.1
      have lval : lpV1 id v 1 c w = (rank d H (U1 id w) : ℝ) := sampleStar e d H hc W t _ he'
      have hl := D0.trans_lt h.2
      unfold capL at hl
      exact branch (by rw [lval]; linarith)
    change 0 ≤ mass e (raw e v sel t w) ∧ _
    simp [qty,thresh,act,rawEq,mass]
end MultidimBFMLP
end

section
open MultidimBFM Finset
namespace MultidimBFMLP
variable {n : ℕ}
noncomputable def coeff (n : ℕ) : ℝ := 1/2^n
theorem coeff_pos (n : ℕ) : 0 < coeff n := by unfold coeff; positivity

private theorem prob_hit (e : Fin n) (v : Finset (Fin n) → ℝ) (sel) (t : ℝ)
    (S : Finset (Fin n)) (he : e ∈ S) :
    bfInExpProb id v 1 sel (market e t) S = coeff n * ∑ w : Split n, raw e v sel t w S := by
  have ne : S ≠ ∅ := ne_empty_of_mem he
  simp [bfInExpProb,raw,coeff,ne]
private theorem sum_mass (e : Fin n) (v : Finset (Fin n) → ℝ) (sel) (t : ℝ) :
    mass e (bfInExpProb id v 1 sel (market e t)) =
      ∑ w : Split n, coeff n * mass e (raw e v sel t w) := by
  unfold mass
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  by_cases he : e ∈ S
  · simp [he,prob_hit _ _ _ _ _ he,mul_sum]
  · simp [he]
private theorem sum_single {e : Fin n} {f : Finset (Fin n) → ℝ}
    (h : ∀ S, e ∈ S → S ≠ {e} → f S = 0) : mass e f = f {e} := by
  unfold mass
  rw [sum_eq_single {e}]
  · simp
  · intro S _ hn
    split_ifs with he; exact h _ he hn; rfl
  · simp

theorem lottery_price (e : Fin n) (d : ℕ) (H) (hc : goodH d H) (W : ℝ) (hw : (n:ℝ) < W)
    (hwd : 10*(d:ℝ)+1 < W) (sel) (hs : IsBFInExpSel id (marketClass e) (rankVal e d W H) 1 (1/2) sel)
    (pay) (hbf : (LotteryMech.mk (bfInExpProb id (rankVal e d W H) 1 sel) pay).IsBFInExpectation
      id (marketClass e) 1) :
    let M := LotteryMech.mk (bfInExpProb id (rankVal e d W H) 1 sel) pay
    M.prob (market e 1) {e} = coeff n * ∑ w, qty e d H W w ∧
    pay (market e 1) {e} e * (∑ w, qty e d H W w) = ∑ w, thresh e d H W w * qty e d H W w := by
  classical
  let v := rankVal e d W H
  let M := LotteryMech.mk (bfInExpProb id v 1 sel) pay
  let c := market e
  let q (t : ℝ) (w : Split n) := coeff n * mass e (raw e v sel t w)
  let X (w : Split n) := coeff n * qty e d H W w
  let T := thresh e d H W
  let p (t : ℝ) := ∑ S, M.prob (c t) S * pay (c t) S e
  have cp := (coeff_pos n).le
  have hp (t) (ht : 1 ≤ t) (w) := raw_law e d H hc W hw hwd sel hs t ht w
  have massEq (t) : mass e (M.prob (c t)) = ∑ w, q t w := sum_mass e v sel t
  have dpos (t) (ht : 1 ≤ t) (S) : 0 ≤ M.prob (c t) S :=
    (hbf.1 _ (market_mem e t ht)).1 S
  have util (t s : ℝ) : M.expUtility id e (atomCost e t) (c s) = p s - t*mass e (M.prob (c s)) := by
    unfold LotteryMech.expUtility p mass
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    simp only [atomCost,Finset.mem_inter,G,mem_filter,mem_univ,true_and,id_eq,and_true]
    split_ifs <;> ring
  have ic (t) (ht : 1 ≤ t) (s) (hs' : 1 ≤ s) :
      p s-t*(∑ w,q s w) ≤ p t-t*(∑ w,q t w) := by
    have iv := hbf.2.1 _ (market_mem e t ht) e _ (market_mem e s hs' e)
    have upd : Function.update (c t) e (c s e) = c s := by
      funext i S
      by_cases h : i=e
      · subst i; simp
      · simp [Function.update_of_ne h,c,market,h]
    have ce : c t e = atomCost e t := by funext S; simp [c,market]
    change M.expUtility id e (c t e) (Function.update (c t) e (c s e)) ≤ M.expUtility id e (c t e) (c t) at iv
    simpa only [upd,ce,util,massEq] using iv
  have bound (t) (ht : 1 ≤ t) (w) : 0 ≤ q t w ∧ q t w ≤ X w :=
    ⟨mul_nonneg cp (hp _ ht w).1,mul_le_mul_of_nonneg_left (hp _ ht w).2.1 cp⟩
  have low (t) (ht : 1 ≤ t) (w) (h : t < T w) : q t w = X w :=
    congrArg (coeff n * ·) ((hp _ ht w).2.2.1 h)
  have high (t) (ht : 1 ≤ t) (w) (h : T w < t) : q t w = 0 := by
    exact (congrArg (coeff n * ·) ((hp _ ht w).2.2.2.1 h)).trans (mul_zero _)
  let b := 2*W+1
  have wp : 0 < W := (Nat.cast_nonneg n).trans_lt hw
  have hb : 1 ≤ b := by unfold b; linarith
  have big (w) : T w < b := by
    by_cases h : active e d H w
    · exact (active_bounds e d H hc W hwd w h).2
    · simp [T,thresh,h,b]; linarith
  have zero : mass e (M.prob (c b)) = 0 := by simp [massEq,high b hb _ (big _)]
  have npt (t) (ht : 1 ≤ t) (S) (he : e ∉ S) :
      M.prob (c t) S * pay (c t) S e = 0 := by
    rcases eq_or_lt_of_le (dpos t ht S) with h|h
    · simp [←h]
    · have gi : G (id : Fin n → Fin n) e = {e} := by ext; simp [G]
      have nop := hbf.2.2.2.2 _ (market_mem e t ht) S h e (by rw [gi,inter_singleton_of_notMem he])
      exact mul_eq_zero_of_right _ nop
  have pb : p b = 0 := by
    apply sum_eq_zero
    intro S _
    by_cases he : e ∈ S
    · have hle : (if e ∈ S then M.prob (c b) S else 0) ≤ mass e (M.prob (c b)) :=
        single_le_sum (f := fun A => if e ∈ A then M.prob (c b) A else 0)
          (fun A _ => by split_ifs <;> simp [dpos b hb]) (mem_univ S)
      have eq := le_antisymm (by simpa [he,zero] using hle : M.prob (c b) S ≤ 0) (dpos b hb S)
      simp [eq]
    · exact npt _ hb _ he
  have eq := threshold_transfer T X q bound low high p ic b hb big pb
  have qeq (w) : q 1 w = X w := by
    by_cases h : active e d H w
    · exact low 1 le_rfl w (active_bounds e d H hc W hwd w h).1
    · have hz : X w = 0 := by simp [X,qty,h]
      exact le_antisymm (bound 1 le_rfl w).2 (hz ▸ (bound 1 le_rfl w).1)
  have onlyS (S) (he : e ∈ S) (hne : S ≠ {e}) : M.prob (c 1) S = 0 := by
    rw [show M.prob (c 1) S = _ from prob_hit e v sel 1 S he]
    apply mul_eq_zero_of_right
    exact sum_eq_zero (fun w _ => (hp 1 le_rfl w).2.2.2.2 rfl _ he hne)
  have sing : M.prob (c 1) {e} = coeff n * ∑ w, qty e d H W w := by
    rw [←sum_single onlyS,massEq]; simp [qeq,X,mul_sum]
  have p1 : p 1 = M.prob (c 1) {e} * pay (c 1) {e} e := by
    unfold p
    apply sum_eq_single (f := fun S => M.prob (c 1) S * pay (c 1) S e) {e}
    · intro S _ hn
      by_cases he : e ∈ S
      · simp [onlyS S he hn]
      · exact npt _ le_rfl _ he
    · simp
  refine ⟨sing,?_⟩
  rw [p1,sing] at eq
  simp only [qeq,X,T,mul_left_comm (thresh _ _ _ _ _) (coeff n),←mul_sum] at eq
  apply (mul_right_inj' (coeff_pos n).ne').mp
  convert eq using 1 <;> ring
end MultidimBFMLP
end

section
open MultidimBFM Finset
namespace MultidimBFMLP

def sampleOf {n : ℕ} (S : Finset (Fin n)) : Split n := fun i => decide (i ∉ S)
theorem u1_sample {n : ℕ} (S : Finset (Fin n)) : U1 id (sampleOf S) = S := by ext; simp [U1,sampleOf]
theorem u2_sample {n : ℕ} (S : Finset (Fin n)) : U2 id (sampleOf S) = Sᶜ := by ext; simp [U2,sampleOf]
theorem sample_u1 {n : ℕ} (w : Split n) : sampleOf (U1 id w) = w := by
  funext j; simp [sampleOf,U1]

private theorem qty_nn {n : ℕ} (e : Fin n) (d : ℕ) (H) (hc : goodH d H) (W : ℝ)
    (hw : (d:ℝ) < W) (w) : 0 ≤ qty e d H W w := by
  unfold qty; split_ifs with h
  · have hb : bestD e d H w ≤ (d:ℝ) := Nat.cast_le.mpr (rank_le_d _ _ hc _)
    exact div_nonneg (sub_nonneg.mpr h.2.le) (sub_nonneg.mpr (hb.trans hw.le))
  · rfl

theorem price_change {h : ℕ} (hpos : 1 ≤ h) (e : Fin (5*h+1)) (K : Finset (Fin (5*h+1)))
    (he : e ∉ K) (hc : K.card = 4*h) :
    let d := 4*h
    let W : ℝ := 50*h
    let Q (H : Option (Finset (Fin (5*h+1)))) := ∑ w, qty e d H W w
    let P (H : Option (Finset (Fin (5*h+1)))) := ∑ w, thresh e d H W w * qty e d H W w
    0 < Q none ∧ 0 < Q (some K) ∧ P none / Q none < P (some K) / Q (some K) := by
  classical
  let w₀ := sampleOf K
  let d := 4*h
  let W : ℝ := 50*h
  let x := qty e d none W
  let y := qty e d (some K) W
  let u (w) := thresh e d none W w*x w
  let v (w) := thresh e d (some K) W w*y w
  change 0 < ∑ w, x w ∧ 0 < ∑ w, y w ∧ (∑ w,u w)/(∑ w,x w) < (∑ w,v w)/(∑ w,y w)
  have hH : goodH d (some K) := by intro A hA; exact (Option.some.inj hA).symm ▸ hc
  have hN : goodH d (none : Option (Finset (Fin (5*h+1)))) := by intro A ha; cases ha
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hpos
  have hd : (d:ℝ) < W := by dsimp [d,W]; push_cast; linarith
  have xn := qty_nn e d none hN W hd
  have yn := qty_nn e d (some K) hH W hd
  have er : e ∈ U2 id w₀ := by simpa [w₀,u2_sample] using he
  have card (w : Split (5*h+1)) (hit : e ∈ U2 id w) :
      ((U2 id w).erase e).card + (U1 id w).card = 5*h := by
    have eq : U2 id w = (U1 id w)ᶜ := by ext j; simp [U1,U2]
    have h := card_erase_of_mem hit
    rw [eq,card_compl,Fintype.card_fin] at h
    have b := (U1 id w).card_le_univ
    simp only [Fintype.card_fin] at b
    have he' : e ∉ U1 id w := by simpa [U1,U2] using hit
    have lt := card_lt_card (ssubset_univ_iff.mpr (show U1 id w ≠ univ by intro hh; rw [hh] at he'; simp at he'))
    simp only [card_univ,Fintype.card_fin] at lt
    rw [eq]; omega
  have hh₀ : ((U2 id w₀).erase e).card = h := by
    have g := card w₀ er
    rw [show U1 id w₀ = K from u1_sample _,hc] at g
    omega
  have bne : (U2 id w₀).erase e ≠ K := by intro eq; rw [eq,hc] at hh₀; omega
  have cbase : capL d none w₀ = 2*h := by simp [capL,rank,w₀,u1_sample,hc,d]; ring
  have calt : capL d (some K) w₀ = 2*h-1/2 := by
    simp [capL,rank,w₀,u1_sample,hc,Nat.cast_sub (by omega : 1 ≤ 4*h)]; ring
  have db : bestD e d none w₀ = h := by simp [bestD,rank,hh₀,d,show h ≤ 4*h by omega]
  have da : bestD e d (some K) w₀ = h := by simp [bestD,rank,bne,hh₀,d,show h ≤ 4*h by omega]
  have ab : active e d none w₀ := ⟨er,by rw [db,cbase]; linarith⟩
  have aa : active e d (some K) w₀ := ⟨er,by rw [da,calt]; linarith⟩
  have wx : x w₀ = (h:ℝ)/(49*h) := by simp [x,qty,ab,cbase,db,W]; ring
  have wy : y w₀ = ((h:ℝ)-1/2)/(49*h) := by simp [y,qty,aa,calt,da,W]; ring
  have wu : u w₀ = 1/2 := by
    simp only [u,thresh,if_pos ab,cbase,db,W,wx]; field_simp; ring
  have wv : v w₀ = ((h:ℝ)-1/2)/(2*h-1/2) := by
    simp only [v,thresh,if_pos aa,calt,da,W,wy]; field_simp; ring
  have diff (w) (hn : w ≠ w₀) : x w = y w ∧ u w = v w := by
    have as : U1 id w ≠ K := by intro eq; apply hn; rw [←sample_u1 w,eq]
    have cl : capL d (some K) w = capL d none w := by simp [capL,rank,as]
    by_cases hh : (U2 id w).erase e = K
    · by_cases ee : e ∈ U2 id w
      · have sz := card w ee
        rw [hh,hc] at sz
        have sz' : (U1 id w).card = h := by omega
        have hla : capL d none w ≤ h := by simp [capL,rank,sz',d,show h ≤ 4*h by omega]
        have ne₁ : ¬ active e d none w := by
          rintro ⟨_,gt⟩; simp [bestD,rank,hh,hc,d] at gt; linarith
        have ne₂ : ¬ active e d (some K) w := by
          rintro ⟨_,gt⟩; rw [cl] at gt
          simp [bestD,rank,hh,hc,Nat.cast_sub (by omega : 1 ≤ 4*h)] at gt; linarith
        simp [x,y,u,v,qty,ne₁,ne₂]
      · have ne₁ : ¬ active e d none w := fun h => ee h.1
        have ne₂ : ¬ active e d (some K) w := fun h => ee h.1
        simp [x,y,u,v,qty,ne₁,ne₂]
    · have dd : bestD e d (some K) w = bestD e d none w := by simp [bestD,rank,hh]
      have iff : active e d (some K) w ↔ active e d none w := by unfold active; rw [dd,cl]
      by_cases hit : active e d none w
      · have hh := iff.mpr hit
        simp [x,y,u,v,qty,thresh,hit,hh,dd,cl]
      · have hh : ¬active e d (some K) w := fun h => hit (iff.mp h)
        simp [x,y,u,v,qty,thresh,hit,hh]
  have diffSum (f g : Split (5*h+1) → ℝ) (hh : ∀ w, w ≠ w₀ → f w = g w) :
      (∑ w,f w)-(∑ w,g w) = f w₀-g w₀ := by
    rw [←sum_sub_distrib,sum_eq_single w₀]
    · intro w _ hn; rw [hh w hn,sub_self]
    · simp
  have dQ := diffSum x y (fun w hn => (diff w hn).1)
  have dP := diffSum u v (fun w hn => (diff w hn).2)
  have Qpos : 0 < ∑ w, y w := (show 0 < y w₀ by rw [wy]; apply div_pos <;> linarith).trans_le
      (single_le_sum (fun w _ => yn w) (mem_univ w₀))
  have dq : 0 < x w₀ - y w₀ := by rw [wx,wy,←sub_div]; apply div_pos <;> linarith
  have lower : 20*(∑ w, x w) ≤ ∑ w,u w := by
    rw [mul_sum]; apply sum_le_sum; intro w _
    by_cases hit : active e d none w
    · apply mul_le_mul_of_nonneg_right _ (xn w)
      simp only [thresh,if_pos hit]
      have L : capL d none w ≤ (d:ℝ)/2 := by unfold capL; gcongr; exact rank_le_d _ _ hN _
      have D : bestD e d none w ≤ (d:ℝ) := Nat.cast_le.mpr (rank_le_d _ _ hN _)
      have pos := (show 0 ≤ bestD e d none w from Nat.cast_nonneg _).trans_lt hit.2
      apply (le_div_iff₀ pos).2
      dsimp [d,W] at *; push_cast at *; linarith
    · simp [u,x,qty,hit]
  have dl : u w₀-v w₀ < 20*(x w₀-y w₀) := by
    rw [wu,wv,wx,wy,←sub_div]
    have pn : (0:ℝ) < 49*h := by linarith
    have pd : (0:ℝ) < 2*h-1/2 := by linarith
    rw [show (1/2:ℝ) - (h-1/2)/(2*h-1/2) = (1/4)/(2*h-1/2) by apply (eq_div_iff pd.ne').2; rw [sub_mul,div_mul_cancel₀ _ pd.ne']; ring, ←mul_div_assoc, div_lt_div_iff₀ pd pn]
    linarith
  have strict := conditional_payment_changes (p := ∑ w,u w) (q := ∑ w,x w)
    (by rw [←dQ]; linarith : 0 < (∑ w,x w)-(x w₀-y w₀)) dq dl lower
  rw [←dP,←dQ] at strict
  exact ⟨by linarith,Qpos,by simpa using strict⟩
end MultidimBFMLP
end

section
open MultidimBFM Finset SantaClausNSW.MaxMin
namespace MultidimBFMLP
variable {n : ℕ}
open Classical in
private noncomputable def rat (x : ℝ) : ℚ :=
  if h : ∃ q : ℚ, (q : ℝ) = x then h.choose else 0
private theorem rat_eq {x : ℝ} (h : ∃ q : ℚ, (q : ℝ) = x) : (rat x : ℝ) = x := by
  simp only [rat,dif_pos h]; exact h.choose_spec

def decode (n : ℕ) (l : List ℚ) : Finset (Fin n) := univ.filter (fun i => l.getD i.val 0 = 1)
theorem decode_enc (S : Finset (Fin n)) : decode n (encSet S) = S := by
  ext i
  simp [decode,encSet,List.getD_eq_getElem?_getD]

private noncomputable def demand (e : Fin n) (d : ℕ) (H : Option (Finset (Fin n))) (W : ℝ)
    (c : Profile n n) (κ : ℚ) (A : Finset (Fin n)) : Finset (Fin n) :=
  if e ∈ A ∧ (rank d H (A.erase e) : ℝ) < W-κ*totalCost id c {e} then {e} else A.erase e

noncomputable def rankOracle (e : Fin n) (d : ℕ) (H : Option (Finset (Fin n))) (W : ℝ)
    (c : Profile n n) : Oracle := fun l =>
  let tag := l.headD (-1)
  let arg := l.tail.headD 0
  let A := decode n l.tail.tail
  if tag = 0 then encSet (demand e d H W c arg A)
  else if tag = 1 then [rat (rankVal e d W H (decode n l.tail))]
  else if tag = 2 then
    if h : ⌊arg⌋.toNat < n then [rat (c ⟨⌊arg⌋.toNat,h⟩ A)] else []
  else []

def relevant (e : Fin n) (l : List ℚ) : Finset (Fin n) :=
  (decode n (if l.headD (-1) = 0 then l.tail.tail else l.tail)).erase e

theorem agree_outside (e : Fin n) (d : ℕ) (K : Finset (Fin n)) (W : ℝ)
    (c : Profile n n) (l : List ℚ) (h : relevant e l ≠ K) :
    rankOracle e d none W c l = rankOracle e d (some K) W c l := by
  unfold rankOracle
  by_cases zero : l.headD (-1) = 0
  · have hh : (decode n l.tail.tail).erase e ≠ K := by simpa only [relevant,if_pos zero] using h
    simp only [zero,ite_true,demand,rank,Option.some.injEq,hh,if_false,reduceCtorEq]
  · have hh : (decode n l.tail).erase e ≠ K := by simpa only [relevant,if_neg zero] using h
    simp only [if_neg zero,rankVal,rank,Option.some.injEq,hh,if_false,reduceCtorEq]

private theorem in_market (e : Fin n) (c : Profile n n) (hc : InClass (marketClass e) c) :
    ∃ t, 1 ≤ t ∧ c = market e t := by
  obtain ⟨t,ht,he⟩ : ∃ t, 1 ≤ t ∧ c e = atomCost e t := by simpa [marketClass] using hc e
  refine ⟨t,ht,?_⟩
  funext i S
  by_cases h : i=e
  · subst i; simp [market,he]
  · have HH : c i = fun _ => 0 := by simpa [marketClass,h] using hc i
    simp [market,h,HH]

theorem oracle_correct (e : Fin n) (d : ℕ) (H : Option (Finset (Fin n))) (hc : ∀ K ∈ H, K.card=d)
    (W : ℝ) (hw : (n:ℝ) < W) :
    IsDemandOracleFamily id (marketClass e) (rankVal e d W H) (rankOracle e d H W) := by
  have wp : 0 < W := (Nat.cast_nonneg n).trans_lt hw
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c c' κ A hag
    simp only [rankOracle,List.headD_cons,List.tail_cons,ite_true,decode_enc,demand]
    by_cases ha : e ∈ A
    · rw [hag _ (singleton_subset_iff.mpr ha)]
    · simp [ha]
  · intro c c' κ Val A _
    norm_num [rankOracle]
  · intro c hcl hr
    obtain ⟨t,ht,rfl⟩ := in_market e c hcl
    obtain ⟨σ,hv,hc'⟩ := hr
    refine ⟨?_,?_,?_⟩
    · intro κ A hk
      let B := A.erase e
      let v := rankVal e d W H
      let D := (rank d H B : ℝ)
      have vB : v B = D := rank_val_ordinary _ _ _ _ _ (notMem_erase e A)
      have vE : v {e} = W := rank_val_star _ _ _ _ wp
      have maxB (T : Finset (Fin n)) (hs : T ⊆ A) (he : e ∉ T) : v T ≤ D := by
        rw [show v T = _ from rank_val_ordinary _ _ _ _ _ he]
        exact Nat.cast_le.mpr (rank_mono d H hc (subset_erase.mpr ⟨hs,he⟩))
      refine ⟨demand e d H W (market e t) κ A,by simp [rankOracle,decode_enc],?_⟩
      have hh : demand e d H W (market e t) κ A = if e ∈ A ∧ D < W-κ*t then {e} else B := by
        simp [demand,market_total,D,B]
      rw [hh]
      by_cases hit : e ∈ A ∧ D < W-κ*t
      · rw [if_pos hit]
        refine ⟨singleton_subset_iff.mpr hit.1,?_⟩
        intro T sub
        change v T - _ ≤ v {e} - _
        simp only [vE,market_total,mem_singleton_self,ite_true]
        by_cases he : e ∈ T
        · rw [if_pos he]
          apply sub_le_sub_right
          rcases eq_or_ne T {e} with rfl|hn
          · exact vE.le
          · exact (rank_val_lt _ _ _ _ hw _ hn).le
        · simp [he]; exact (maxB T sub he).trans hit.2.le
      · rw [if_neg hit]
        refine ⟨erase_subset _ _,?_⟩
        intro T sub
        change v T - _ ≤ v B - _
        have hb : e ∉ B := notMem_erase _ _
        simp only [vB,market_total,if_neg hb,mul_zero,sub_zero]
        by_cases he : e ∈ T
        · have H' : W-κ*t ≤ D := le_of_not_gt (fun hh => hit ⟨sub he,hh⟩)
          rw [if_pos he]
          rcases eq_or_ne T {e} with rfl|hn
          · simpa only [vE] using H'
          · exact (sub_le_sub_right (rank_val_lt _ _ _ _ hw _ hn).le _).trans H'
        · simpa [he] using maxB T sub he
    · intro S
      refine ⟨_,by norm_num [rankOracle,decode_enc],rat_eq ?_⟩
      obtain ⟨q,hq,_⟩ := hv S
      exact ⟨q,hq⟩
    · intro i S
      refine ⟨_,?_,rat_eq ?_⟩
      · norm_num [rankOracle,decode_enc,i.isLt]
      · obtain ⟨q,hq,_⟩ := hc' i S
        exact ⟨q,hq⟩
end MultidimBFMLP
end

section
open MultidimBFM Finset SantaClausNSW.MaxMin Polynomial Filter
open scoped Topology
namespace MultidimBFMLP
private theorem nat_size (a : ℕ) : bitSizeQ (a:ℚ) ≤ a+1 := by
  simp only [bitSizeQ,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  have h := Nat.size_le.mpr (Nat.lt_two_pow_self (n := a))
  have : Nat.size 1 = 1 := by decide
  omega

def sigma (h : ℕ) := 50*h+2
theorem rat_report {h : ℕ} (e : Fin (5*h+1)) (H) (hh : 1 ≤ h) :
    IsRatInstance (sigma h) (rankVal e (4*h) (50*h) H) (market e 1) := by
  have lift (m : ℕ) (hm : m ≤ 50*h) : IsRatBounded (sigma h) (m:ℝ) :=
    ⟨(m:ℚ),by simp,(nat_size m).trans (by unfold sigma; omega)⟩
  constructor
  · intro A
    have b : (A.erase e).card ≤ 50*h := (by simpa using (A.erase e).card_le_univ : (A.erase e).card ≤ 5*h+1).trans (by omega)
    by_cases he : e ∈ A
    · simp only [rankVal,if_pos he,max_def]
      split_ifs
      · simpa [Nat.cast_sub b] using lift (50*h-(A.erase e).card) (Nat.sub_le ..)
      · exact lift _ ((rank_le_card ..).trans b)
    · rw [rank_val_ordinary _ _ _ _ _ he]
      exact lift _ ((rank_le_card ..).trans ((by simpa using A.card_le_univ : A.card ≤ 5*h+1).trans (by omega)))
  · intro i S
    simp only [market,atomCost]
    split_ifs <;> first | simpa using lift 0 (by omega) | simpa using lift 1 (by omega)

private theorem list_bound (l : List ℚ) (m : ℕ) (h : ∀ x ∈ l, bitSizeQ x ≤ m) :
    listBits l ≤ l.length*(m+1) := by
  unfold listBits
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    nlinarith

noncomputable def sizePoly : Polynomial ℕ := (C 100 * X + C 100)^2
theorem input_size (h : ℕ) :
    instSize (sigma h) (mechInput (id : Fin (5*h+1) → Fin (5*h+1)) (sigma h) 1) ≤ sizePoly.eval h := by
  let n := 5*h+1
  let l := mechInput (id : Fin n → Fin n) (sigma h) 1
  have len : l.length = n+4 := by simp [l,mechInput,headerInput]; omega
  have B : ∀ x ∈ l, bitSizeQ x ≤ sigma h+1 := by
    intro x hx
    simp only [l,mechInput,headerInput,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn,id_eq] at hx
    rcases hx with ((h1|h1|h1)|⟨j,h1⟩)|h1 <;> subst x
    · exact (nat_size _).trans (by unfold n sigma; omega)
    · exact (nat_size _).trans (by unfold n sigma; omega)
    · exact nat_size _
    · exact (nat_size _).trans (by have := j.isLt; unfold n sigma at *; omega)
    · simpa using (nat_size 1).trans (by unfold sigma; omega : 1+1 ≤ sigma h+1)
  have hh := list_bound _ _ B
  rw [len] at hh
  change sigma h + listBits l ≤ sizePoly.eval h
  simp [sizePoly,sigma,n] at *
  nlinarith

private theorem mono_eval (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => intro a b hab; simpa using Nat.add_le_add (hp hab) (hq hab)
  | monomial i c => intro a b hab; simp only [eval_monomial]; gcongr

private theorem exp_grows (p : Polynomial ℕ) :
    Tendsto (fun j : ℕ => ((p.eval j : ℕ) : ℝ)/(2:ℝ)^j) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [add_div] using hp.add hq
  | monomial i c =>
    simpa [mul_div_assoc] using (tendsto_pow_const_div_const_pow_of_one_lt i (by norm_num : 1 < (2:ℝ))).const_mul (c:ℝ)

theorem choose_size (p : Polynomial ℕ) :
    ∃ h : ℕ, 1 ≤ h ∧ p.eval (instSize (sigma h)
        (mechInput (id : Fin (5*h+1) → Fin (5*h+1)) (sigma h) 1))+1 < (5*h).choose (4*h) := by
  have ev := (exp_grows (p.comp sizePoly + C 1)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨h,hh,he⟩ := (ev.and (eventually_ge_atTop 4)).exists
  have S : p.eval (sizePoly.eval h)+1 < 2^h := by
    have g := (div_lt_one (by positivity : 0 < (2:ℝ)^h)).mp hh
    calc
      _ = (p.comp sizePoly + C 1).eval h := by rw [eval_add,eval_comp,eval_C]
      _ < _ := by exact_mod_cast g
  have cent := Nat.four_pow_lt_mul_centralBinom h he
  have pow : 2^h ≤ h.centralBinom := by
    by_contra! hn
    rw [show 4^h = 2^h * 2^h by rw [←Nat.mul_pow]] at cent
    have h1 := Nat.lt_two_pow_self (n := h)
    nlinarith
  have C := Nat.choose_le_choose h (by omega : 2*h ≤ 5*h)
  rw [←Nat.centralBinom_eq_two_mul_choose] at C
  refine ⟨h,by omega,?_⟩
  rw [Nat.choose_symm_of_eq_add (show 5*h = 4*h+h by omega)]
  exact (Nat.add_le_add_right (mono_eval p (input_size h)) 1).trans_lt (S.trans_le (pow.trans C))
end MultidimBFMLP
end

section
open SantaClausNSW.MaxMin MultidimBFM Finset
namespace MultidimBFMLP
theorem prob_pos_iff {α : Type*} (μ : PMF α) (E : α → Prop) :
    0 < probOf μ E ↔ ∃ a ∈ μ.support, E a := by
  let s := {a | E a}
  have hb : μ.toOuterMeasure s ≤ 1 := by
    have H : μ.toOuterMeasure Set.univ = 1 := (μ.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)
    rw [←H]
    exact μ.toOuterMeasure.mono (Set.subset_univ _)
  change 0 < (μ.toOuterMeasure s).toReal ↔ _
  rw [ENNReal.toReal_pos_iff, and_iff_left (lt_of_le_of_lt hb ENNReal.one_lt_top),pos_iff_ne_zero,
    ne_eq,μ.toOuterMeasure_apply_eq_zero_iff,Set.not_disjoint_iff]
  rfl

theorem encoded_unique {n k : ℕ} {S T : Finset (Fin n)} {a b : Fin k → ℝ} {l : List ℚ}
    (h : IsOutcomeList S a l) (g : IsOutcomeList T b l) : S=T ∧ a=b := by
  obtain ⟨q,rfl,hq⟩ := h
  obtain ⟨r,eq,hr⟩ := g
  have take (A : Finset (Fin n)) (v : Fin k → ℚ) : (encSet A ++ List.ofFn v).take n = encSet A := by
    have hn : (encSet A).length = n := by simp [encSet]
    simpa only [←hn] using (List.take_left : (encSet A ++ List.ofFn v).take (encSet A).length = encSet A)
  have same := congrArg (fun l : List ℚ => l.take n) eq
  simp only [take] at same
  have se : S = T := by simpa [decode_enc] using congrArg (decode n) same
  subst T
  have qr : q = r := List.ofFn_inj.mp (List.append_right_injective (encSet S) eq)
  subst r
  exact ⟨rfl, funext (fun i => (hq i).symm.trans (hr i))⟩

theorem possible_output {n k : ℕ} (M : LotteryMech n k) (c : Profile n k) (P : Program)
    (O : Oracle) (input : List ℚ) (b : ℕ) (r : RealizesLottery P O input b M c)
    (hn : ∀ S, 0 ≤ M.prob c S) (S : Finset (Fin n)) (hp : 0 < M.prob c S)
    (l : List ℚ) (hl : IsOutcomeList S (M.pay c S) l) :
    ∃ z ∈ (run P O (b+1) (initState input)).support, outList z.mem = l := by
  classical
  apply (prob_pos_iff _ _).1
  change 0 < outProb P O input b (fun l' => l'=l)
  rw [r.2]
  apply sum_pos'
  · intro T _
    exact mul_nonneg (hn T) (by split_ifs <;> norm_num)
  · exact ⟨S,mem_univ _,by simpa [hl] using hp⟩

theorem valid_output {n k : ℕ} (M : LotteryMech n k) (c : Profile n k) (P : Program)
    (O : Oracle) (input : List ℚ) (b : ℕ) (r : RealizesLottery P O input b M c)
    (z : State) (h : z ∈ (run P O (b+1) (initState input)).support) :
    ∃ S, IsOutcomeList S (M.pay c S) (outList z.mem) := by
  classical
  have hp : 0 < outProb P O input b (· = outList z.mem) := (prob_pos_iff _ _).2 ⟨z,h,rfl⟩
  rw [r.2] at hp
  by_contra! ha
  simp [outcomeLaw,ha] at hp

private noncomputable abbrev ratField := (⊤ : Subfield ℚ).map (algebraMap ℚ ℝ)
private theorem qty_rat {n : ℕ} (e : Fin n) (d : ℕ) (H) (W : ℕ) (w : Split n) :
    qty e d H W w ∈ ratField ∧ thresh e d H W w ∈ ratField := by
  have D : bestD e d H w ∈ ratField := natCast_mem ratField _
  have L : capL d H w ∈ ratField := ratField.div_mem (natCast_mem ratField _) (natCast_mem ratField 2)
  have wm := natCast_mem ratField W
  unfold qty thresh
  split_ifs <;> first
    | exact ⟨ratField.div_mem (ratField.sub_mem L D) (ratField.sub_mem wm D),ratField.div_mem (ratField.sub_mem wm D) L⟩
    | exact ⟨ratField.zero_mem,ratField.zero_mem⟩

theorem rational_price {n : ℕ} (e : Fin n) (d : ℕ) (H) (W : ℕ) (p : ℝ)
    (hp : p*(∑ w, qty e d H (W:ℝ) w) = ∑ w, thresh e d H W w * qty e d H W w)
    (hq : 0 < ∑ w, qty e d H (W:ℝ) w) : ∃ r : ℚ, (r:ℝ)=p := by
  have mem : p ∈ ratField := by
    rw [←eq_div_iff hq.ne'] at hp
    rw [hp]
    apply ratField.div_mem
    · apply ratField.sum_mem
      intro w _; exact ratField.mul_mem (qty_rat e d H W w).2 (qty_rat e d H W w).1
    · apply ratField.sum_mem
      intro w _; exact (qty_rat e d H W w).1
  obtain ⟨r,_,eq⟩ := mem
  exact ⟨r,eq⟩
end MultidimBFMLP
end

section
open MultidimBFM Finset SantaClausNSW.MaxMin MultidimBFMLP

private theorem missed {n : ℕ} (e : Fin n) (b d : ℕ) (h : b < (n-1).choose d)
    (qs : List (List ℚ)) (len : qs.length ≤ b) :
    ∃ K : Finset (Fin n), e ∉ K ∧ K.card = d ∧ ∀ q ∈ qs, relevant e q ≠ K := by
  classical
  let all := (univ.erase e).powersetCard d
  let seen := (qs.map (relevant e)).toFinset
  have a : all.card = (n-1).choose d := by simp [all,card_erase_of_mem]
  have s : seen.card ≤ qs.length := by simpa [seen] using (List.toFinset_card_le (l := qs.map (relevant e)))
  obtain ⟨K,hin,hout⟩ := not_subset.mp (show ¬all ⊆ seen by intro hh; have := card_le_card hh; omega)
  obtain ⟨sub,cardK⟩ := mem_powersetCard.mp hin
  exact ⟨K,fun h => notMem_erase _ _ (sub h),cardK,fun q h heq => hout (by simp [seen]; exact ⟨q,h,heq⟩)⟩

theorem solution : ¬ (
    (∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℝ), 0 < B →
      ∀ (xsel : Split k → Profile n k → Finset (Fin n) → ℝ), IsBFInExpSel owner C v B (1 / 2) xsel →
      ∃ pay : Profile n k → Finset (Fin n) → Fin k → ℝ,
        (LotteryMech.mk (bfInExpProb owner v B xsel) pay).IsBFInExpectation owner C B ∧
        ∀ c, InClass C c →
          optBench owner v B c / 64 ≤
            (LotteryMech.mk (bfInExpProb owner v B xsel) pay).expValue v c) ∧
    (∃ P : Program, ∃ p : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsDemandOracleFamily owner C v orc →
      ∃ xsel : Split k → Profile n k → Finset (Fin n) → ℝ,
        IsBFInExpSel owner C v (B : ℝ) (1 / 2) xsel ∧
      ∃ pay : Profile n k → Finset (Fin n) → Fin k → ℝ,
        (LotteryMech.mk (bfInExpProb owner v (B : ℝ) xsel) pay).IsBFInExpectation owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          optBench owner v (B : ℝ) c / 64 ≤
            (LotteryMech.mk (bfInExpProb owner v (B : ℝ) xsel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesLottery P (orc c) (mechInput owner σ B)
            (p.eval (instSize σ (mechInput owner σ B)))
            (LotteryMech.mk (bfInExpProb owner v (B : ℝ) xsel) pay) c)) := by
  classical
  intro hypothesis
  obtain ⟨P,p,halg⟩ := hypothesis.2
  obtain ⟨h,hh,large⟩ := choose_size p
  let n := 5*h+1
  let e : Fin n := Fin.last (5*h)
  let d := 4*h
  let W : ℝ := 50*h
  let c := market e 1
  let input := mechInput (id : Fin n → Fin n) (sigma h) 1
  let b := p.eval (instSize (sigma h) input)
  let RF (H : Option (Finset (Fin n))) := rankOracle e d H W c
  let X (H : Option (Finset (Fin n))) := ∑ w, qty e d H W w
  let Y (H : Option (Finset (Fin n))) := ∑ w, thresh e d H W w * qty e d H W w
  have hd : 0 < d := by dsimp [d]; omega
  have hn : 0 < n := Nat.zero_lt_succ _
  have wr : (n:ℝ) < W := by dsimp [n,W]; push_cast; linarith [show (1:ℝ) ≤ h by exact_mod_cast hh]
  have wr' : 10*(d:ℝ)+1 < W := by dsimp [d,W]; push_cast; linarith [show (1:ℝ) ≤ h by exact_mod_cast hh]
  have cl := market_mem e 1 le_rfl
  have cert (H : Option (Finset (Fin n))) (hc : goodH d H) :
      ∃ M : LotteryMech n n, RealizesLottery P (RF H) input b M c ∧
        IsDistribution (M.prob c) ∧
        (∀ i, i ≠ e → 0 < M.prob c {e} → M.pay c {e} i = 0) ∧
        M.prob c {e} = coeff n * X H ∧ M.pay c {e} e * X H = Y H := by
    let v := rankVal e d W H
    have hv : IsValuation v := by
      refine ⟨?_,fun S => (Nat.cast_nonneg _).trans (le_max_left _ _)⟩
      simp [v,rank_val_ordinary,rank]
    obtain ⟨sel,hs,pay,hbf,_,hrun⟩ := halg hn id (marketClass e) (market_valid e) v hv
      (rank_xos e d W H hd hc) 1 (by decide) _ (oracle_correct e d H hc W wr)
    simp only [Rat.cast_one] at hs hbf hrun
    let M := LotteryMech.mk (bfInExpProb id v 1 sel) pay
    change M.IsBFInExpectation id (marketClass e) 1 at hbf
    refine ⟨M,hrun c cl (sigma h) (rat_report e H hh),hbf.1 c cl,?_,?_⟩
    · intro i hi hp
      apply hbf.2.2.2.2 c cl {e} hp i
      have : G (id : Fin n → Fin n) i = {i} := by ext; simp [G]
      rw [this,inter_singleton_of_notMem (by simpa using hi)]
    · exact lottery_price e d H hc W wr wr' sel hs pay hbf
  have seek (qs : List (List ℚ)) (len : qs.length ≤ b+1) :=
    missed e (b+1) d (by simpa [n,d,b,input] using large) qs len
  obtain ⟨K₀,he₀,hc₀,_⟩ := seek [] (by simp)
  have x0 : 0 < X none := (price_change hh e K₀ he₀ hc₀).1
  obtain ⟨M,r,dist,npt,pr,eq⟩ := cert none (by intro K h; cases h)
  have pos : 0 < M.prob c {e} := pr ▸ mul_pos (coeff_pos n) x0
  obtain ⟨a,ha⟩ := rational_price e d none (50*h) (M.pay c {e} e)
    (by simpa [X,Y,W] using eq) (by simpa [X,W] using x0)
  let pays (i : Fin n) : ℚ := if i=e then a else 0
  let l := encSet {e} ++ List.ofFn pays
  have enc : IsOutcomeList {e} (M.pay c {e}) l := by
    refine ⟨pays,rfl,?_⟩
    intro i; by_cases hit : i=e
    · subst i; simpa [pays] using ha
    · simp [pays,hit,npt i hit pos]
  obtain ⟨z,hz,hout⟩ := possible_output M c P _ input b r dist.1 {e} pos l enc
  obtain ⟨qs,len,hagree⟩ := MultidimBFMTrace.trace (b+1) _ _ hz
  obtain ⟨K,heK,hK,miss⟩ := seek qs len
  have same : ∀ q ∈ qs, RF none q = RF (some K) q := fun q hq =>
    agree_outside e d K W c q (miss q hq)
  obtain ⟨M',r',_,_,_,eq'⟩ := cert (some K) (by intro A hA; exact (Option.some.inj hA).symm ▸ hK)
  have hz' := hagree _ same
  obtain ⟨S,enc'⟩ := valid_output M' c P _ input b r' z hz'
  rw [hout] at enc'
  obtain ⟨hset,hpay⟩ := encoded_unique enc enc'
  subst S
  have P0 := congrFun hpay e
  obtain ⟨_,xK,diff⟩ := price_change hh e K heK hK
  change 0 < X (some K) at xK
  change Y none / X none < Y (some K) / X (some K) at diff
  rw [←eq_div_iff x0.ne'] at eq
  rw [←eq_div_iff xK.ne'] at eq'
  linarith
end
