-- Prove2me | solution 1 for LaborFisherCE.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:36:15.459656+00:00
-- url     : https://prove2.me/submissions/6c9ec458-413f-43b3-b3a8-885fce78cd61

import Theorems.hex_30.hex_52.Thm_LaborFisherCE_reachable_invariant
import Theorems.hex_d9.hex_99.Thm_LaborFisherCE_small_surplus_prices
import Theorems.hex_e4.hex_2c.Thm_LaborFisherCE_lemma_4
import Theorems.hex_65.hex_6f.Thm_LaborFisherCE_lemma_6
import Theorems.hex_91.hex_48.Thm_LaborFisherCE_algorithm_progress
import Theorems.hex_6e.hex_4a.Thm_LaborFisherCE_operations_through_iteration
open LaborFisherCE Finset Classical
private lemma firstMax {k} (hk : 0 < k) (v : Fin k → ℝ) : ∃! l, IsFirstArgmax v l := by
  haveI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨l,_,hl⟩ := exists_max_image univ v univ_nonempty
  let S := univ.filter (fun r => ∀ t, v t ≤ v r)
  have H : S.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,fun t => hl t (mem_univ _)⟩⟩
  let r := S.min' H
  have hr := (mem_filter.mp (min'_mem S H)).2
  have hfirst : IsFirstArgmax v r := ⟨hr,fun t ht => min'_le _ _ (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩
  exact ⟨r,hfirst,fun z hz => le_antisymm (hz.2 _ hr) (hfirst.2 _ hz.1)⟩

private lemma firstMin {k} (hk : 0 < k) (v : Fin k → ℝ) : ∃! l, IsFirstArgmin v l := by
  simpa [IsFirstArgmax,IsFirstArgmin] using firstMax hk (fun t => -v t)

private lemma rows {k} {P : Fin k → Prop} (h : ∃! l, P l) (a : ℝ) :
    (∑ l, if P l then a else 0) = a := by
  obtain ⟨l,hl,hu⟩ := h
  have H t : P t ↔ t=l := ⟨hu _,fun he => he ▸ hl⟩
  simp [H]

private lemma initial_bound {n m k} (M : LinearMarket n m k) (hM : M.Standing) :
    potential (AlgState.init M) ≤ (∑ i, M.B i)^2 + (∑ j, M.E j)^2 := by
  let s := AlgState.init M
  let b l := ∑ i, s.b i l
  let e l := ∑ j, s.e j l
  have hn i l : 0 ≤ s.b i l := by
    dsimp [s,AlgState.init]
    split <;> first | exact (hM.1.2.2.2.1 i).le | rfl
  have he j l : 0 ≤ s.e j l := by
    dsimp [s,AlgState.init]
    split <;> first | exact (hM.1.2.2.2.2.1 j).le | rfl
  have hbn l : 0 ≤ b l := sum_nonneg fun i _ => hn i l
  have hen l : 0 ≤ e l := sum_nonneg fun j _ => he j l
  have hb : ∑ l, b l = ∑ i, M.B i := by
    unfold b; rw [sum_comm]
    exact sum_congr rfl fun i _ => rows (firstMax hM.1.2.2.1 (M.v i)) _
  have hw : ∑ l, e l = ∑ j, M.E j := by
    unfold e; rw [sum_comm]
    exact sum_congr rfl fun j _ => rows (firstMin hM.1.2.2.1 (M.c j)) _
  change ∑ l, (b l - e l)^2 ≤ _
  calc
    _ ≤ ∑ l, ((b l)^2 + (e l)^2) := sum_le_sum fun l _ => by nlinarith [mul_nonneg (hbn l) (hen l)]
    _ = _ := sum_add_distrib
    _ ≤ _ := by
      rw [← hb,← hw]
      exact add_le_add (sum_sq_le_sq_sum_of_nonneg fun l _ => hbn l) (sum_sq_le_sq_sum_of_nonneg fun l _ => hen l)

private noncomputable def rate (k : ℕ) : ℝ := 1-0.01/(k:ℝ)^7

private lemma params {k : ℕ} (h : 0<k) : 0 < lamStar k ∧ lamStar k < 1 ∧ 0 < rate k := by
  have H : (1:ℝ) ≤ k := by exact_mod_cast h
  have hp : 0 < (k:ℝ) := by positivity
  have H4 : 1 ≤ (k:ℝ)^4 := one_le_pow₀ H
  have H7 : 1 ≤ (k:ℝ)^7 := one_le_pow₀ H
  unfold lamStar rate
  constructor
  · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  · exact ⟨sub_lt_self _ (by positivity),sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))⟩

private lemma step_iter {n m k} {M : LinearMarket n m k} {eps lam s t} (st : Step M eps lam s t) :
    (t.phase = Phase.check → t.iter=s.iter+1) ∧
    (t.phase ≠ Phase.check → t.iter=s.iter) ∧
    (t.phase=Phase.done → s.phase=Phase.check ∧ potential t = potential s) := by
  cases st with
  | stop ph _ => simp [ph,potential]
  | spend => dsimp [spendMove]; split <;> simp
  | earn => dsimp [earnMove]; split <;> simp
  | _ => simp

private lemma iterated {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    (hi : M.IntegralEndowments) {eps : ℝ} (heps : 0<eps) {s} (hs : Reachable M eps (lamStar k) s) :
    ∃ t, Reachable M eps (lamStar k) t ∧ Relation.ReflTransGen (Step M eps (lamStar k)) t s ∧
      t.phase=Phase.check ∧ s.iter=t.iter ∧ 1≤t.iter ∧
      (s.phase=Phase.check → s=t) ∧ (s.phase=Phase.done → potential s=potential t) ∧
      potential t ≤ rate k^(t.iter-1)*potential (AlgState.init M) := by
  induction hs with
  | refl =>
    refine ⟨_,.refl,.refl,rfl,rfl,by change 1 ≤ 1; decide,fun _ => rfl,fun _ => rfl,?_⟩
    simp [AlgState.init]
  | @tail s u hs st ih =>
    obtain ⟨t,ht,hpath,ph,iter,ge,hcheck,hdone,hpot⟩ := ih
    obtain ⟨inc,same,done⟩ := step_iter st
    by_cases H : u.phase=Phase.check
    · have it := inc H
      have it' : u.iter=t.iter+1 := by omega
      refine ⟨u,hs.tail st,.refl,H,rfl,by omega,fun _ => rfl,fun _ => rfl,?_⟩
      have h := lemma_4 M hm ha hi eps heps t u ht (hpath.tail st) ph H it'
      calc
        _ ≤ rate k * potential t := h
        _ ≤ rate k * (rate k^(t.iter-1)*potential (AlgState.init M)) :=
          mul_le_mul_of_nonneg_left hpot (params hm.1.2.2.1).2.2.le
        _ = _ := by rw [show u.iter-1=t.iter-1+1 by omega,pow_succ]; ring
    · refine ⟨t,ht,hpath.tail st,ph,(same H).trans iter,ge,fun ch => (H ch).elim,?_,hpot⟩
      intro hd
      obtain ⟨h₁,h₂⟩ := done hd
      rw [h₂,hcheck h₁]

private lemma small_after {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    (hi : M.IntegralEndowments) {eps : ℝ} (heps : 0<eps) {s} (hs : Reachable M eps (lamStar k) s)
    (hp : s.phase = Phase.check ∨ s.phase = Phase.done) (hit : iterBound M < (s.iter:ℝ)-1) :
    ∀ l, surplus s.b s.e l < 1/(k:ℝ) := by
  obtain ⟨t,_,_,_,it,ge,chk,done,H⟩ := iterated M hm ha hi heps hs
  have hpot : potential s = potential t := hp.elim (fun h => congrArg potential (chk h)) done
  have hk := hm.1.2.2.1
  have kpos : (0:ℝ)<k := by exact_mod_cast hk
  have k1 : (1:ℝ)≤k := by exact_mod_cast hk
  let z := potential (AlgState.init M)
  let N := t.iter-1
  have nz : 0 ≤ z := sum_nonneg fun _ _ => sq_nonneg _
  have H' : potential s ≤ rate k^N*z := hpot ▸ H
  have small : potential s < (1/(k:ℝ))^2 := by
    rcases nz.eq_or_lt with hz|hz
    · rw [← hz,mul_zero] at H'
      exact H'.trans_lt (sq_pos_of_pos (by positivity))
    let c := 0.01/(k:ℝ)^7
    have hc : 0 < c := by dsimp [c]; positivity
    have hN : (N:ℝ)=(s.iter:ℝ)-1 := by simp [N,Nat.cast_sub ge,it]
    have cancel : c*(100*(k:ℝ)^7)=1 := by dsimp [c]; field_simp; ring
    change 100*(k:ℝ)^7*(Real.log z+4*Real.log k) < _ at hit
    have HH := mul_lt_mul_of_pos_left hit hc
    rw [← mul_assoc,cancel,one_mul,← hN] at HH
    have hr : rate k ≤ Real.exp (-c) := by
      simpa [rate,c,sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-c)
    calc
      _ ≤ rate k^N*z := H'
      _ ≤ Real.exp (-c)^N*z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (params hk).2.2.le hr _) hz.le
      _ = Real.exp ((N:ℝ)*(-c)+Real.log z) := by rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hz]
      _ < Real.exp (-Real.log ((k:ℝ)^2)) := by
        apply Real.exp_lt_exp.mpr
        rw [Real.log_pow]
        norm_num only [Nat.cast_ofNat]; nlinarith only [HH,Real.log_nonneg k1]
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by positivity)]; ring
  intro l
  have hh : (surplus s.b s.e l)^2 ≤ potential s := single_le_sum (fun t _ => sq_nonneg (surplus s.b s.e t)) (mem_univ l)
  exact lt_of_not_ge (fun h => (hh.trans_lt small).not_ge (pow_le_pow_left₀ (by positivity) h 2))

private lemma endowment_max_ge_one {a : ℕ} (ha : 0<a) (f : Fin a → ℝ) (hp : ∀ i, 0<f i)
    (hz : ∀ i, ∃ z : ℤ, f i = z) : 1 ≤ ⨆ i, f i := by
  let i : Fin a := ⟨0,ha⟩
  obtain ⟨z,h⟩ := hz i
  have H := hp i
  rw [h] at H
  have H' : (0:ℤ)<z := by exact_mod_cast H
  apply le_trans _ (le_ciSup (Set.finite_range f).bddAbove i)
  rw [h]
  exact_mod_cast (show (1:ℤ) ≤ z by omega)

private lemma bound_iterations {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    (hi : M.IntegralEndowments) :
    iterBound M ≤ 800*(1+n+m+k+Real.log (⨆ i,M.B i)+Real.log (⨆ j,M.E j))^8 := by
  let A := ⨆ i,M.B i
  let F := ⨆ j,M.E j
  let R : ℝ := 1+n+m+k+Real.log A+Real.log F
  let z := potential (AlgState.init M)
  have hA : 1 ≤ A := endowment_max_ge_one hm.1.1 _ hm.1.2.2.2.1 hi.1
  have hF : 1 ≤ F := endowment_max_ge_one hm.1.2.1 _ hm.1.2.2.2.2.1 hi.2
  have la := Real.log_nonneg hA
  have lf := Real.log_nonneg hF
  have hn : 0<(n:ℝ) := by exact_mod_cast hm.1.1
  have hk : 0<(k:ℝ) := by exact_mod_cast hm.1.2.2.1
  have mn := Nat.cast_nonneg (α := ℝ) m
  have hR : 1≤R := by dsimp only [R]; linarith only [la,lf,hn,hk,mn]
  have kr : (k:ℝ)≤R := by dsimp only [R]; linarith only [la,lf,hn,hk,mn]
  have nr : (n:ℝ)+m+1≤R := by dsimp only [R]; linarith only [la,lf,hk]
  have hnA : (n:ℝ)+Real.log A≤R := by dsimp only [R]; linarith only [la,lf,hn,hk,mn]
  have zn : 0≤z := sum_nonneg fun _ _ => sq_nonneg _
  have sa : ∑i,M.B i ≤ (n:ℝ)*A := calc
    _ ≤ ∑ _ : Fin n,A := sum_le_sum fun i _ => le_ciSup (Set.finite_range M.B).bddAbove i
    _ = _ := by simp
  have sb : 0≤ ∑i,M.B i := sum_nonneg fun i _ => (hm.1.2.2.2.1 i).le
  have zmax : z≤2*((n:ℝ)*A)^2 := by
    have H := initial_bound M hm
    have balance : ∑i,M.B i = ∑j,M.E j := hm.1.2.2.2.2.2
    rw [←balance] at H
    change potential (AlgState.init M) ≤ _
    linarith only [H,pow_le_pow_left₀ sb sa 2]
  have logz : Real.log z ≤ 4*R := by
    rcases zn.eq_or_lt with h|h
    · rw [←h,Real.log_zero]; linarith only [hR]
    have le := Real.log_le_log h zmax
    have a0 : 0<A := by linarith only [hA]
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_mul hn.ne' a0.ne'] at le
    norm_num only [Nat.cast_ofNat] at le
    linarith only [le,hR,hnA,Real.log_le_sub_one_of_pos hn,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  change iterBound M ≤ 800*R^8
  calc
    _ ≤ 100*(k:ℝ)^7*(8*R) := mul_le_mul_of_nonneg_left (by
      change Real.log z + 4*Real.log k ≤ _
      linarith only [logz,kr,Real.log_le_sub_one_of_pos hk]) (by positivity)
    _ ≤ 100*R^7*(8*R) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le kr _) (by norm_num)) (by linarith only [hR])
    _ = _ := by ring

private lemma combine_bounds (n m k R t T o : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m) (hk : 0 ≤ k)
    (ht : 0 ≤ t) (hR : 1 ≤ R) (kr : k ≤ R) (nr : n+m+1 ≤ R)
    (hit : t ≤ T+2) (tb : T ≤ 800*R^8)
    (op : o ≤ (n+m+1)*(k+1)^3*((8*((n+m)*k)+4)*(t+1))) : o ≤ 1000000*R^14 := by
  have hr : 0 ≤ R := by linarith only [hR]
  have it : t+1  ≤  803*R^8 := by linarith only [hit,tb,one_le_pow₀ (n:=8) hR]
  have hnm : n+m  ≤  R := by linarith only [nr]
  have hmul : (n+m)*k  ≤  R*R := mul_le_mul hnm kr hk hr
  have rk : 8*((n+m)*k)+4  ≤  20*R^2 := by nlinarith only [hmul,one_le_pow₀ (n:=2) hR]
  have k2 : k+1 ≤ 2*R := by linarith only [kr,hR]
  have left := mul_le_mul nr (pow_le_pow_left₀ (by linarith only [hk]) k2 3) (by positivity) hr
  have right := mul_le_mul rk it (by linarith only [ht]) (by positivity)
  calc
    _  ≤  _ := op
    _  ≤  R*(2*R)^3*((20*R^2)*(803*R^8)) := mul_le_mul left right (by positivity) (by positivity)
    _ = 128480*R^14 := by ring
    _  ≤  _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hr _)

private lemma polynomial {n m k} (M : LinearMarket n m k) (hm : M.Standing) (ha : M.Assumption1)
    (hi : M.IntegralEndowments) {eps} (heps : 0<eps) (s) (hs : Reachable M eps (lamStar k) s)
    (hit : (s.iter:ℝ) ≤ iterBound M+2) :
    (s.ops:ℝ) ≤ 1000000*(1+n+m+k+Real.log (⨆ i,M.B i)+Real.log (⨆ j,M.E j))^14 := by
  let A := ⨆ i,M.B i
  let F := ⨆ j,M.E j
  let R : ℝ := 1+n+m+k+Real.log A+Real.log F
  have hA : 1 ≤ A := endowment_max_ge_one hm.1.1 _ hm.1.2.2.2.1 hi.1
  have hF : 1 ≤ F := endowment_max_ge_one hm.1.2.1 _ hm.1.2.2.2.2.1 hi.2
  have la := Real.log_nonneg hA
  have lf := Real.log_nonneg hF
  have hn : 0<(n:ℝ) := by exact_mod_cast hm.1.1
  have hk : 0<(k:ℝ) := by exact_mod_cast hm.1.2.2.1
  have mn := Nat.cast_nonneg (α := ℝ) m
  have hR : 1≤R := by dsimp only [R]; linarith only [la,lf,hn,hk,mn]
  have kr : (k:ℝ)≤R := by dsimp only [R]; linarith only [la,lf,hn,hk,mn]
  have nr : (n:ℝ)+m+1≤R := by dsimp only [R]; linarith only [la,lf,hk]
  have tb : iterBound M ≤ 800*R^8 := bound_iterations M hm ha hi
  have step := operations_through_iteration M hm ha eps (lamStar k) heps (params hm.1.2.2.1).2.1 s hs
  unfold opsPerStep at step
  have op : (s.ops:ℝ) ≤ ((n:ℝ)+m+1)*(k+1:ℝ)^3*((8*(((n:ℝ)+m)*k)+4)*((s.iter:ℝ)+1)) := by exact_mod_cast step
  exact combine_bounds n m k R s.iter (iterBound M) s.ops hn.le mn hk.le (Nat.cast_nonneg _) hR kr nr hit tb op

theorem solution :
    ∃ C D : ℕ, ∀ (n m k : ℕ) (M : LinearMarket n m k), M.Standing → M.Assumption1 →
      M.IntegralEndowments → ∀ ε : ℝ, 0 < ε →
        potential (AlgState.init M) ≤ (∑ i, M.B i) ^ 2 + (∑ j, M.E j) ^ 2 ∧
        ∀ s : AlgState n m k, Reachable M ε (lamStar k) s →
          (((s.phase = Phase.check ∨ s.phase = Phase.done) ∧ iterBound M < (s.iter : ℝ) - 1) →
              M.IsCEPrice s.p) ∧
          ((s.phase = Phase.done ∧ ε < 1 / (k : ℝ)) → M.IsCEPrice s.p) ∧
          ((s.iter : ℝ) ≤ iterBound M + 2 →
              (s.ops : ℝ) ≤ C * (1 + n + m + k + Real.log (⨆ i, M.B i) +
                Real.log (⨆ j, M.E j)) ^ D) ∧
          (s.phase ≠ Phase.done → ∃ s', Step M ε (lamStar k) s s') := by
  refine ⟨1000000,14,?_⟩
  intro n m k M hm ha hi eps heps
  refine ⟨initial_bound M hm,?_⟩
  intro s hs
  obtain ⟨hl,hu,_⟩ := params hm.1.2.2.1
  have inv := reachable_invariant M hm ha heps hu s hs
  refine ⟨?_,?_,?_,algorithm_progress M hm ha eps (lamStar k) heps hl hu s hs⟩
  · intro h
    exact small_surplus_prices M hm hi s inv.pp inv.bn inv.en inv.br inv.er inv.bs inv.es
      (small_after M hm ha hi heps hs h.1 h.2)
  · intro h
    exact lemma_6 M hm ha hi eps (lamStar k) heps h.2 hl hu s hs h.1
  · exact polynomial M hm ha hi heps s hs
