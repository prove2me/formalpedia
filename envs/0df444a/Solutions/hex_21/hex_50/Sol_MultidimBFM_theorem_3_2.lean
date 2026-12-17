-- Prove2me | solution 1 for MultidimBFM.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:04:12.695721+00:00
-- url     : https://prove2.me/submissions/98e5d0bf-8648-457f-80f6-a69dec942a67

import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism
open MultidimBFM Finset
private abbrev sole {n : ℕ} : Fin n → Fin 1 := fun _ => 0
private theorem allG {n : ℕ} (i : Fin 1) : G (@sole n) i = univ := by
  ext x; simp [G,Subsingleton.elim (sole x) i]
private noncomputable def wt {n : ℕ} (K : ℝ) (i j : Fin n) : ℝ :=
  if j < i then K else if j = i then 1 else 0
private noncomputable def prof {n : ℕ} (K : ℝ) (i : Fin n) : Profile n 1 :=
  fun _ S => ∑ j ∈ S, wt K i j
private theorem cls {n : ℕ} (K : ℝ) (hK : 1 ≤ K) (i : Fin n) :
    InClass (additiveCostClass sole) (prof K i) := by
  intro t
  refine ⟨wt K i,fun j => ?_,fun S => by simp [prof,allG]⟩
  unfold wt; split_ifs <;> linarith
private noncomputable def marg {n : ℕ} (M : LotteryMech n 1) (c : Profile n 1) (j : Fin n) :=
  ∑ S, M.prob c S * (if j ∈ S then 1 else 0)
private noncomputable def ec {n : ℕ} (M : LotteryMech n 1) (c : Profile n 1) (f : CostFn n) :=
  ∑ S, M.prob c S * f S
private theorem util {n : ℕ} (M : LotteryMech n 1) (c : Profile n 1) (f : CostFn n) :
    M.expUtility sole 0 f c = M.expPayment c - ec M c f := by
  simp [LotteryMech.expUtility,LotteryMech.expPayment,ec,allG,mul_sub,sum_sub_distrib,Fin.sum_univ_one]
private theorem hit {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ S, (if j = i then (1:ℝ) else 0)) = (if i ∈ S then 1 else 0) := by simp
private theorem inc {n : ℕ} (K : ℝ) (hK : 1 ≤ K) (i j : Fin n) (hij : j.val = i.val+1) (S) :
    prof K i 0 S + (if j ∈ S then 1 else 0) ≤ prof K j 0 S := by
  rw [← hit S j]
  unfold prof
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t _
  unfold wt
  split_ifs <;> first | linarith | omega
private theorem diag {n : ℕ} (K : ℝ) (hK : 1 ≤ K) (i : Fin n) (S) :
    (if i ∈ S then 1 else 0) ≤ prof K i 0 S := by
  rw [← hit S i]
  apply sum_le_sum
  intro t _
  unfold wt
  split_ifs <;> first | linarith | omega
private theorem cheap {n : ℕ} (hn : 0 < n) (K : ℝ) (hK : 1 ≤ K) (M : LotteryMech n 1)
    (h : M.IsBFInExpectation sole (additiveCostClass sole) 1) :
    ∃ i : Fin n, marg M (prof K i) i ≤ 1/(n:ℝ) := by
  classical
  let c := @prof n K
  have cl := @cls n K hK
  let u (i : Fin n) := M.expUtility sole 0 (c i 0) (c i)
  have nonneg (i) : 0 ≤ u i := by
    unfold u LotteryMech.expUtility
    apply sum_nonneg
    intro S _
    have p := (h.1 _ (cl i)).1 S
    rcases eq_or_lt_of_le p with hp|hp
    · simp [c,← hp]
    · exact mul_nonneg p (sub_nonneg.mpr (h.2.2.2.1 _ (cl i) S hp 0))
  have step (i j : Fin n) (hj : j.val = i.val+1) : u j + marg M (c j) j ≤ u i := by
    have tr := h.2.1 _ (cl i) 0 _ (cl j 0)
    have upd : Function.update (c i) 0 (c j 0) = c j := by funext t; fin_cases t; simp
    rw [upd] at tr
    apply le_trans _ tr
    simp only [u,util]
    have inc' : ec M (c j) (c i 0) + marg M (c j) j ≤ ec M (c j) (c j 0) := by
      unfold ec marg
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro S _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (inc K hK i j hj S) ((h.1 _ (cl j)).1 S)
    linarith
  by_contra! bad
  let z : Fin n := ⟨0,hn⟩
  have hz : u z < 1 - 1/(n:ℝ) := by
    have H : marg M (c z) z ≤ ec M (c z) (c z 0) :=
      sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (diag K hK z S) ((h.1 _ (cl z)).1 S))
    have P := h.2.2.1 _ (cl z)
    dsimp only [u]; rw [util]
    linarith [bad z]
  have ub (t : ℕ) (ht : t < n) : u ⟨t,ht⟩ < 1 - (t+1 : ℕ)/(n:ℝ) := by
    induction t with
    | zero => simpa [z] using hz
    | succ t ih =>
      have lt : t < n := by omega
      have H := step ⟨t,lt⟩ ⟨t+1,ht⟩ rfl
      have B := bad (⟨t+1,ht⟩ : Fin n)
      push_cast at *
      rw [add_div]; change 1 / (n : ℝ) < marg M (c _) _ at B; linarith [ih lt]
  have HH := ub (n-1) (by omega)
  rw [Nat.sub_add_cancel hn,div_self (by positivity),sub_self] at HH
  exact (nonneg _).not_gt HH

private noncomputable def valw {n : ℕ} (r : ℝ) (i : Fin n) := r ^ (n-i.val)
private theorem bundle_le {n : ℕ} (r : ℝ) (hr : 1 ≤ r) (i : Fin n) (S : Finset (Fin n)) :
    ∑ j ∈ S, valw r j ≤ prof (r^(n+1)) i 0 S / r +
      (if i ∈ S then 1 else 0) * valw r i + n * (valw r i / r) := by
  have rp : 0 < r := by linarith
  have vp : 0 < valw r i := pow_pos rp _
  have bound (j : Fin n) : valw r j ≤ wt (r^(n+1)) i j / r +
      (if j = i then 1 else 0) * valw r i + valw r i / r := by
    by_cases h : j < i
    · simp [wt,h,ne_of_lt h]
      have H : valw r j ≤ r^(n+1)/r := by
        apply (le_div_iff₀ rp).2
        rw [valw,←pow_succ]
        exact pow_le_pow_right₀ hr (by omega)
      linarith [div_pos vp rp]
    by_cases he : j = i
    · subst j; simp [wt]; linarith [inv_nonneg.mpr rp.le,div_pos vp rp]
    · simp [wt,h,he]
      apply (le_div_iff₀ rp).2
      rw [valw,valw,←pow_succ]
      apply pow_le_pow_right₀ hr
      have : i < j := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)
      omega
  have H := sum_le_sum (s := S) (fun j _ => bound j)
  rw [sum_add_distrib,sum_add_distrib,← sum_div,←sum_mul,hit] at H
  simp only [sum_const,nsmul_eq_mul] at H
  exact H.trans (by unfold prof; gcongr; exact_mod_cast (by simpa using S.card_le_univ : S.card ≤ n))

theorem solution :
    ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (owner : Fin n → Fin k)
      (v : Finset (Fin n) → ℝ), IsValuation v ∧ IsAdditive v ∧ ∃ B : ℝ, 0 < B ∧
        ∀ M : LotteryMech n k, M.IsBFInExpectation owner (additiveCostClass owner) B →
          ∃ c, InClass (additiveCostClass owner) c ∧ 0 < optAlg owner v B c ∧
            M.expValue v c ≤ optAlg owner v B c * ((1 + ε) / n) := by
  classical
  intro n hn ε he
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let r := 1 + ((n:ℝ)+1)*n/ε
  have hr : 1 ≤ r := by dsimp [r]; linarith [div_pos (mul_pos (by linarith : 0 < (n:ℝ)+1) np) he]
  have rp : 0 < r := by linarith
  let K := r^(n+1)
  have hK : 1 ≤ K := one_le_pow₀ hr
  let v (S : Finset (Fin n)) := ∑ j ∈ S, valw r j
  refine ⟨1,sole,v,⟨by simp [v],fun S => sum_nonneg (fun j _ => pow_nonneg rp.le _)⟩,
    ⟨valw r,fun _ => rfl⟩,1,by norm_num,?_⟩
  intro M H
  obtain ⟨i,hi⟩ := cheap hn K hK M H
  let c := @prof n K i
  have hc := cls K hK i
  let W := @valw n r i
  have hw : 1 ≤ W := one_le_pow₀ hr
  have wo : W ≤ optAlg sole v 1 c := by
    have hmem : {i} ∈ univ.filter (fun S => totalCost sole c S ≤ 1) := by
      simp [totalCost,allG,c,prof,wt]
    unfold optAlg fmax
    rw [dif_pos ⟨_,hmem⟩]
    simpa [v,W] using le_sup' v hmem
  refine ⟨c,hc,by linarith,?_⟩
  have hdist := H.1 c hc
  have E : ec M c (c 0) ≤ 1 := by
    apply le_trans _ (H.2.2.1 _ hc)
    unfold ec LotteryMech.expPayment
    apply sum_le_sum
    intro S _
    rcases eq_or_lt_of_le (hdist.1 S) with hp|hp
    · rw [←hp]; simp
    · apply mul_le_mul_of_nonneg_left _ hp.le
      simpa [allG] using H.2.2.2.1 _ hc S hp 0
  have point (S) := mul_le_mul_of_nonneg_left (bundle_le r hr i S) (hdist.1 S)
  have total := sum_le_sum (s := univ) (fun S _ => point S)
  change M.expValue v c ≤ ∑ S, M.prob c S * (c 0 S / r + (if i ∈ S then 1 else 0)*W + n*(W/r)) at total
  simp only [mul_add,mul_div_assoc',←mul_assoc,sum_add_distrib,←sum_div,←sum_mul,hdist.2,one_mul] at total
  have margH : marg M c i * W ≤ (1/(n:ℝ))*W := mul_le_mul_of_nonneg_right hi (by linarith)
  have rem : ((n:ℝ)+1)*n ≤ ε*r := by dsimp [r]; field_simp; nlinarith
  have er : (1+(n:ℝ))/r ≤ ε/n := by
    rw [div_le_div_iff₀ rp np]
    linarith
  calc
    M.expValue v c ≤ ec M c (c 0) / r + marg M c i * W + n * (W/r) := by
      convert total using 1 <;> simp [ec,marg,← sum_mul,mul_assoc,hdist.2,mul_div_assoc]
    _ ≤ W/r + (1/(n:ℝ))*W + n*(W/r) := by gcongr <;> linarith
    _ = W * ((1+(n:ℝ))/r) + (1/(n:ℝ))*W := by ring
    _ ≤ W*(ε/n) + (1/(n:ℝ))*W := by gcongr
    _ = W*((1+ε)/n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right wo (by positivity)
