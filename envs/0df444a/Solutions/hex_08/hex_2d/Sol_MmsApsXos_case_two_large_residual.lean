-- Prove2me | solution 1 for MmsApsXos.case_two_large_residual
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:27:26.870188+00:00
-- url     : https://prove2.me/submissions/2341b0cb-9709-497f-acee-e22c945acd55

import Definitions.hex_65.hex_33.Def_MmsApsXos_Bipartite
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
import Definitions.hex_36.hex_ab.Def_MmsApsXos_Algorithm2
noncomputable section
open MmsApsXos Real
private lemma tangent {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    (x - a * log x) - (y - a * log y) ≤ (1 - a / x) * (x - y) := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have := mul_le_mul_of_nonneg_left h ha
  field_simp at this ⊢
  nlinarith

private def L (a e x : ℝ) := 3/(4*a)*(x-(e+a)*log x)
private def H (a e x : ℝ) := 1/(2*(1-3*a))*(x-(e+12*a-3)*log x)
private def dl (a e x : ℝ) := 3/(4*a)*(1-(e+a)/x)
private def dh (a e x : ℝ) := 1/(2*(1-3*a))*(1-(e+12*a-3)/x)
private def pot (a e b x : ℝ) := if x ≤ b then L a e x else L a e b + H a e x - H a e b
private lemma slope_cmp {a e x : ℝ} (ha : 3/11 ≤ a) (ha1 : a<1/3)
    (hx : 3*a+e ≤ x) (hx0 : 0<x) : dl a e x ≤ dh a e x := by
  have ha0 : 0<a := by linarith
  have hp : 0<1-3*a := by linarith
  unfold dl dh
  field_simp
  nlinarith [mul_nonneg (show 0≤11*a-3 by linarith) (sub_nonneg.mpr hx)]

private lemma pot_tan {a e b x y : ℝ} (ha : 3/11 ≤ a) (ha1 : a<1/3) (he : 0≤e)
    (hb : 3*a+e ≤ b) (hy : 0<y) (hyx : y ≤ x) :
    pot a e b x - pot a e b y ≤
      (if 3*a ≤ x-e then dh a e x else dl a e x)*(x-y) := by
  have ha0 : 0<a := by linarith
  have hp : 0<1-3*a := by linarith
  have hx := hy.trans_le hyx
  have hlt {z w : ℝ} (hz : 0<z) (hw : 0<w) : L a e z - L a e w ≤ dl a e z*(z-w) := by
    unfold L dl
    nlinarith [mul_le_mul_of_nonneg_left (tangent (show 0 ≤ e+a by linarith) hz hw)
      (by positivity : 0 ≤ 3/(4*a))]
  have hht {z w : ℝ} (hz : 0<z) (hw : 0<w) : H a e z - H a e w ≤ dh a e z*(z-w) := by
    unfold H dh
    nlinarith [mul_le_mul_of_nonneg_left (tangent (show 0 ≤ e+12*a-3 by linarith) hz hw)
      (by positivity : 0 ≤ 1/(2*(1-3*a)))]
  by_cases hxb : x ≤ b
  · simp only [pot,if_pos hxb,if_pos (hyx.trans hxb)]
    split
    next h => exact (hlt hx hy).trans (mul_le_mul_of_nonneg_right (slope_cmp ha ha1 (by linarith) hx) (sub_nonneg.mpr hyx))
    next => exact hlt hx hy
  · have hh : 3*a ≤ x-e := by linarith
    simp only [pot,if_neg hxb,if_pos hh]
    split
    next hyb =>
      have hb0 : 0<b := by linarith
      have hmono : dh a e b ≤ dh a e x := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1/(2*(1-3*a)))
        have := div_le_div_of_nonneg_left (show 0≤e+12*a-3 by linarith) hb0 (le_of_not_ge hxb)
        linarith
      have := mul_le_mul_of_nonneg_right ((slope_cmp ha ha1 hb hb0).trans hmono) (sub_nonneg.mpr hyb)
      linarith [hlt hb0 hy,hht hx hb0]
    next => linarith [hht hx hy]

private lemma fbar {a e b r β : ℝ} {n k : ℕ} (ha : 3/11 ≤ a) (ha1 : a<1/3)
    (he : 0≤e) (hr : a+e < r) (hrβ : r≤β) (hb : 3*a+e ≤ b) (hn : 0<n)
    (ht : (k:ℝ)/n ≤ pot a e b β - pot a e b r) : r ≤ gammaF a n β e k := by
  have ha0 : 0<a := by linarith
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hr0 : 0<r := by linarith
  have hp : 0<1-3*a := by linarith
  have hi (j : ℕ) (hj : j+1 ≤ k) :
      r ≤ gammaF a n β e (j+1) ∧
      pot a e b β - pot a e b (gammaF a n β e (j+1)) ≤ (j:ℝ)/n := by
    induction j with
    | zero => simpa [gammaF] using hrβ
    | succ j ih =>
      obtain ⟨hx,hL⟩ := ih (by omega)
      let x := gammaF a n β e (j+1)
      let y := gammaF a n β e (j+2)
      let g := if 3*a ≤ x-e then dh a e x else dl a e x
      have hx0 : 0<x := hr0.trans_le hx
      have hlow : 0<x-e-a := by dsimp only [x]; linarith
      have hstep : g*(x-y)=1/(n:ℝ) := by
        dsimp only [g,y,gammaF]
        change (if 3*a ≤ x-e then _ else _)*(x-(if 3*a ≤ x-e then (1-2*(1-3*a)/((x-e-12*a+3)*n))*x else (1-4*a/(3*(x-e-a)*n))*x)) = _
        split
        next h =>
          have hne : x-e-12*a+3 ≠ 0 := by linarith
          change (1/(2*(1-3*a))*(1-(e+12*a-3)/x))*
            (x-(1-2*(1-3*a)/((x-e-12*a+3)*n))*x) = _
          rw [show 1-(e+12*a-3)/x = (x-e-12*a+3)/x by field_simp; ring]
          generalize hz : x-e-12*a+3 = z at hne ⊢
          field_simp
          ring
        next h =>
          dsimp [dl]
          field_simp
          ring
      have hg : 0<g := by
        dsimp only [g]
        split
        next h =>
          have hhi : (e+12*a-3)/x < 1 := (div_lt_one hx0).mpr (by linarith)
          exact mul_pos (by positivity) (sub_pos.mpr hhi)
        next =>
          exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one hx0).mpr (by linarith)))
      have hyx : y ≤ x := by
        by_contra! hh
        nlinarith [mul_neg_of_pos_of_neg hg (sub_neg.mpr hh),one_div_pos.mpr hn']
      have hyr : r ≤ y := by
        by_contra! hh
        have htan := pot_tan ha ha1 he hb hr0 hx
        change pot a e b x - pot a e b r ≤ g*(x-r) at htan
        have hlt := mul_lt_mul_of_pos_left (show x-r < x-y by linarith) hg
        have hj' : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
        have ht' := (div_le_div_of_nonneg_right hj' hn'.le).trans ht
        rw [add_div] at ht'
        change pot a e b β - pot a e b x ≤ _ at hL
        linarith
      have htan := pot_tan ha ha1 he hb (hr0.trans_le hyr) hyx
      change pot a e b x - pot a e b y ≤ g*(x-y) at htan
      change pot a e b β - pot a e b x ≤ _ at hL
      refine ⟨hyr,?_⟩
      change pot a e b β - pot a e b y ≤ ((j+1:ℕ):ℝ)/n
      rw [Nat.cast_add_one,add_div]
      linarith
  cases k with
  | zero => exact hrβ
  | succ k => exact (hi k le_rfl).1

private lemma budget {q a t : ℝ} (hq :
    2*(12*q-3)*log (3*q) = (1-3*q)*(3*log 3-4))
    (hq1 : q<1/3) (ha : 3/11 ≤ a) (hat : a<t) (htq : t<q) :
    1 < L a 0 (3*q) + H a 0 1 - H a 0 (3*q) - L a 0 t := by
  have ha0 : 0<a := by linarith
  have ht0 : 0<t := by linarith
  have hq0 : 0<q := by linarith
  have hpa : 0<1-3*a := by linarith
  have hpq : 0<1-3*q := by linarith
  have hc : L q 0 (3*q) + H q 0 1 - H q 0 (3*q) - L q 0 q = 1 := by
    unfold L H
    simp only [zero_add,log_one,mul_zero,sub_zero]
    rw [log_mul (by norm_num : (3:ℝ)≠0) hq0.ne'] at hq ⊢
    field_simp
    nlinarith [congrArg (fun r : ℝ => q*r) hq]
  have hlo : L q 0 (3*q)-L q 0 q ≤ L a 0 (3*q)-L a 0 q := by
    unfold L
    simp only [zero_add]
    field_simp
    nlinarith [mul_nonneg hq0.le (show 0≤q-a by linarith)]
  have hhi : H q 0 1-H q 0 (3*q) ≤ H a 0 1-H a 0 (3*q) := by
    have hl := log_le_sub_one_of_pos (show 0<3*q by positivity)
    unfold H
    simp only [zero_add,log_one,mul_zero,sub_zero]
    field_simp
    nlinarith [mul_nonneg (show 0≤q-a by linarith) (show 0 ≤ 3*q-1-log (3*q) by linarith)]
  have hstrict : L a 0 t < L a 0 q := by
    apply mul_lt_mul_of_pos_left _ (by positivity : 0<3/(4*a))
    have htan := tangent ha0.le ht0 hq0
    have hd' : 0 < 1-a/t := sub_pos.mpr ((div_lt_one ht0).mpr hat)
    simp only [zero_add]
    nlinarith [mul_neg_of_pos_of_neg hd' (sub_neg.mpr htq)]
  linarith


open Finset
open scoped Topology
open Set in
private lemma crit : ∃ q : ℝ, 69/250<q ∧ q<1/3 ∧
    2*(12*q-3)*log (3*q) = (1-3*q)*(3*log 3-4) := by
  let f (x : ℝ) := 2*(12*x-3)*log (3*x) - (1-3*x)*(3*log 3-4)
  have hc : ContinuousOn f (Icc (69/250) (7/25)) := by
    intro x hx
    have hx' : 69/250 ≤ x := hx.1
    have hp : 3*x ≠ 0 := by linarith
    dsimp [f]
    fun_prop (disch := assumption)
  have hlo : 0 < f (69/250) := by
    have hh := abs_log_sub_add_sum_range_le (x:=43/250) (by norm_num) 5
    norm_num [sum_range_succ] at hh
    dsimp [f]
    norm_num
    linarith [(abs_le.mp hh).1, log_three_lt_d9]
  have hhi : f (7/25) ≤ 0 := by
    have hh := abs_log_sub_add_sum_range_le (x:=4/25) (by norm_num) 5
    norm_num [sum_range_succ] at hh
    dsimp [f]
    norm_num
    linarith [(abs_le.mp hh).2, log_three_gt_d9]
  obtain ⟨q,hq,hfq⟩ := intermediate_value_Icc' (by norm_num : (69/250:ℝ) ≤ 7/25) hc ⟨hhi,hlo.le⟩
  exact ⟨q,lt_of_le_of_ne hq.1 (fun h => by subst q; linarith),by linarith [hq.2],sub_eq_zero.mp hfq⟩

private lemma three_parts {m : ℕ} (T : Finset (Fin m)) (w : Fin m → ℝ) (a : ℝ)
    (hw : ∀ e, 0≤w e) (ha : 0<a) (hsmall : ∀ e ∈ T, w e<a) (hbig : 2*a ≤ ∑ e ∈ T,w e) :
    ∃ P Q R : Finset (Fin m), Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
      P ∪ Q ∪ R = T ∧ ∀ X ∈ [P,Q,R], (∑ e ∈ X,w e) ≤ (∑ e ∈ T,w e)/2 := by
  classical
  let h := (∑ e ∈ T,w e)/2
  let F := T.powerset.filter (fun X => (∑ e ∈ X,w e) ≤ h)
  have hF : ∅ ∈ F := by simp [F,h]; linarith
  obtain ⟨P,hP,hmax⟩ := exists_max_image F card ⟨∅,hF⟩
  obtain ⟨hp,hval⟩ := mem_filter.mp hP
  have hPT := mem_powerset.mp hp
  have hne : T \ P ≠ ∅ := by
    intro he
    have := sdiff_eq_empty_iff_subset.mp he
    have hh := le_antisymm hPT this
    subst T
    dsimp [h] at hval
    linarith
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hne
  have heT := (mem_sdiff.mp he).1
  have heP := (mem_sdiff.mp he).2
  have hlarge : h < ∑ j ∈ insert e P,w j := by
    by_contra! hc
    have hi : insert e P ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heT hPT),hc⟩
    simpa [heP] using hmax _ hi
  let Q := ({e} : Finset (Fin m))
  let R := T \ insert e P
  have hdis : Disjoint (insert e P) R := by rw [Finset.disjoint_left]; simp [R]; tauto
  have hcov : insert e P ∪ R = T := union_sdiff_of_subset (insert_subset heT hPT)
  have hsum := sum_union (f:=w) hdis
  rw [hcov] at hsum
  have hQR : P ∪ Q = insert e P := by ext; simp [Q]
  refine ⟨P,Q,R,by simp [Q,heP],hdis.mono_left (subset_insert _ _),
    hdis.mono_left (by simp [Q]),by rw [hQR,hcov],?_⟩
  intro X hX
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
  rcases hX with rfl|rfl|rfl
  · exact hval
  · simp [Q]; linarith [hsmall e heT]
  · dsimp [h] at hlarge
    linarith

private lemma split_ready {m : ℕ} (S T : Finset (Fin m)) (v : Finset (Fin m) → ℝ)
    (a : ℝ) (ha : 0<a) (hs : ∀ e∈T, v {e}<a) (hTS : T ⊆ S) (w : Fin m → ℝ)
    (hw : ∀ e,0≤w e) (hval : ∀ U, U ⊆ S → v U = ∑ e ∈ U,w e) :
    ∃ Bs, IsA3Split v a T Bs := by
  classical
  by_cases h2 : 2*a ≤ v T
  · obtain ⟨P,Q,R,hPQ,hPR,hQR,hcov,hpart⟩ := three_parts T w a hw ha (fun e he => by
      have hh := hval {e} (singleton_subset_iff.mpr (hTS he))
      simpa [hh] using hs e he) (by simpa [hval T hTS] using h2)
    have hPT : P⊆T := hcov ▸ (subset_union_left.trans subset_union_left)
    have hQT : Q⊆T := hcov ▸ (subset_union_right.trans subset_union_left)
    have hRT : R⊆T := hcov ▸ subset_union_right
    have hd (X : Finset (Fin m)) (hX : X⊆T) (hm : X ∈ [P,Q,R]) : a ≤ v (T\X) := by
      have hh := sum_sdiff (f:=w) hX
      rw [hval _ (sdiff_subset.trans hTS)]
      rw [hval _ hTS] at h2
      linarith [hpart X hm]
    by_cases h3 : 3*a ≤ v T
    · have hsum : v T = v P + v Q + v R := by
        rw [hval _ hTS,hval _ (hPT.trans hTS),hval _ (hQT.trans hTS),hval _ (hRT.trans hTS),← hcov,
          sum_union (Finset.disjoint_union_left.mpr ⟨hPR,hQR⟩),sum_union hPQ]
      obtain ⟨X,hX,hXT,hv⟩ : ∃ X ∈ [P,Q,R], X ⊆ T ∧ a ≤ v X := by
        by_cases hp : a≤v P
        · exact ⟨P,by simp,hPT,hp⟩
        by_cases hq : a≤v Q
        · exact ⟨Q,by simp,hQT,hq⟩
        exact ⟨R,by simp,hRT,by linarith⟩
      refine ⟨[X,T\X],fun _ h => by linarith,fun _ => ⟨rfl,?_,?_⟩⟩
      · intro B hB
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
        rcases hB with rfl|rfl
        · exact ⟨hXT,hv⟩
        · exact ⟨sdiff_subset,hd _ hXT hX⟩
      · simp [Finset.disjoint_left]; tauto
    · refine ⟨[T\P,T\Q,T\R],fun _ _ => ⟨rfl,?_,?_⟩,fun h => (h3 h).elim⟩
      · intro B hB
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
        rcases hB with rfl|rfl|rfl
        · exact ⟨sdiff_subset,hd _ hPT (by simp)⟩
        · exact ⟨sdiff_subset,hd _ hQT (by simp)⟩
        · exact ⟨sdiff_subset,hd _ hRT (by simp)⟩
      · intro e
        have hmem : e∈T ↔ e∈P ∨ e∈Q ∨ e∈R := by rw [← hcov]; simp [or_assoc]
        by_cases h : e∈T <;> by_cases hp : e∈P <;> by_cases hq : e∈Q <;>
          by_cases hr : e∈R <;> simp_all
  · exact ⟨[],fun h _ => (h2 h).elim,fun h => (h2 (by linarith)).elim⟩

private noncomputable def valAt {m : ℕ} (p : Fin m → ℝ) (B : Finset (Fin m)) (e : Fin m) :=
  if e ∈ B then p e else 0
private noncomputable def price {m : ℕ} (p : Fin m → ℝ) (B : Finset (Fin m)) := ∑ e, valAt p B e
private noncomputable def countWeight (a x : ℝ) : ℝ :=
  if x < a then 0 else if x < 2*a then 1 else if x < 3*a then 3/2 else 2

private lemma pack_two {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e, 0≤p e) {B C T : Finset (Fin m)}
    (hB : B⊆T) (hC : C⊆T) (hd : Disjoint B C) : price p B + price p C ≤ price p T := by
  unfold price
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have h : e∈B → e∉C := fun he => Finset.disjoint_left.mp hd he
  by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;> by_cases ht : e ∈ T <;>
    simp_all [valAt] <;> grind

private lemma pack_three {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e, 0≤p e) {B C D T : Finset (Fin m)}
    (hB : B⊆T) (hC : C⊆T) (hD : D⊆T)
    (hd : ∀ e, ([B,C,D].filter (fun X => decide (e∈X))).length ≤ 2) :
    price p B + price p C + price p D ≤ 2*price p T := by
  unfold price
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro e _
  specialize hd e
  by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;> by_cases hh : e ∈ D <;> by_cases ht : e ∈ T <;>
    simp_all [valAt] <;> first | linarith [hp e] | grind

private lemma local_cost {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e,0≤p e) {S T : Finset (Fin m)}
    {v : Finset (Fin m) → ℝ} {a d : ℝ} (ha : 0<a) (hTS : T ⊆ S) (Bs : List (Finset (Fin m)))
    (hsp : IsA3Split v a T Bs)
    (hmid : a ≤ v T → v T < 2*a → d ≤ price p T)
    (hhi : 2*a ≤ v T → ∀ B ∈ Bs, a ≤ v B → d ≤ price p B) :
    countWeight a (v T) * d ≤ price p T := by
  unfold countWeight
  split
  next => simp only [zero_mul]; exact sum_nonneg fun e _ => by unfold valAt; split <;> first | exact hp e | exact le_rfl
  next h1 =>
    split
    next h2 => simpa using hmid (le_of_not_gt h1) h2
    next h2 =>
      have h2' := le_of_not_gt h2
      split
      next h3 =>
        obtain ⟨hn,hm,hd⟩ := hsp.1 h2' h3
        match Bs with
        | [B,C,D] =>
          have hb := hm B (by simp)
          have hc := hm C (by simp)
          have hh := hm D (by simp)
          linarith [pack_three hp hb.1 hc.1 hh.1 hd, hhi h2' B (by simp) hb.2,
            hhi h2' C (by simp) hc.2,hhi h2' D (by simp) hh.2]
        | [] | [_] | [_,_] | _::_::_::_::_ => simp at hn
      next h3 =>
        obtain ⟨hn,hm,hd⟩ := hsp.2 (le_of_not_gt h3)
        match Bs with
        | [B,C] =>
          have hb := hm B (by simp)
          have hc := hm C (by simp)
          have hdis : Disjoint B C := (List.pairwise_cons.mp hd).1 C (by simp)
          linarith [pack_two hp hb.1 hc.1 hdis,hhi h2' B (by simp) hb.2,hhi h2' C (by simp) hc.2]
        | [] | [_] | _::_::_::_ => simp at hn

private lemma packing {m : ℕ} (p : Fin m → ℝ) (hp : ∀ e,0≤p e) (lam : Finset (Fin m) → ℝ)
    (r : ℝ) (hl : ∀ e, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => e ∈ S), lam S ≤ r) :
    ∑ S, lam S * price p S ≤ r * price p univ := by
  unfold price valAt
  simp only [mem_univ,if_true,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  have hh := mul_le_mul_of_nonneg_right (hl e) (hp e)
  simpa [sum_mul,sum_filter] using hh

private lemma affine (a x : ℝ) (ha : 0<a) (ha' : a≤1/3) (hx : x≤1) :
    (a≤3/11 → 2*(x-a) ≤ (1-a)*countWeight a x) ∧
    (3/11≤a → x-12*a+3 ≤ 2*(1-3*a)*countWeight a x) ∧
    (3/11≤a → 3*(x-a) ≤ 4*a*countWeight a x) := by
  unfold countWeight
  split_ifs <;> refine ⟨fun _ => ?_, fun _ => ?_,fun _ => ?_⟩ <;> linarith

private lemma weighted_affine {ι : Type*} [Fintype ι] (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i,w i = 1) (A B C : ℝ) (h : ∀ i, 0 < w i → A*x i+B ≤ C*y i) :
    A*(∑ i,w i*x i)+B ≤ C*(∑ i,w i*y i) := by
  have lh : ∑ i,w i*(A*x i+B) = A*(∑ i,w i*x i) + B := by
    simp only [mul_add,sum_add_distrib]
    rw [← sum_mul,hw1,one_mul,mul_sum]
    congr 1; apply sum_congr rfl; intros; ring
  have rh : ∑ i,w i*(C*y i) = C*(∑ i,w i*y i) := by
    rw [mul_sum]; apply sum_congr rfl; intros; ring
  rw [← lh,← rh]
  apply sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with he|hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h i hp) hp.le

private lemma convert_loss {d Z b n A L : ℝ} (hd : 0≤d) (hn : 0<n) (hA : 0<A)
    (hL : 0<L) (h : Z*d ≤ 1/n*b) (hl : L ≤ A*Z) :
    (1-A/(L*n))*b ≤ b-d := by
  have hh := mul_le_mul_of_nonneg_right hl hd
  have h' := mul_le_mul_of_nonneg_left h hA.le
  have h'' : L*d ≤ A*(1/n*b) := by linarith only [hh,h', show (A*Z)*d = A*(Z*d) by ring]
  have hs := mul_le_mul_of_nonneg_right h'' hn.le
  have he : A*(1/n*b)*n = A*b := by field_simp
  rw [he] at hs
  have hbound : d ≤ A*b/(L*n) := (le_div_iff₀ (mul_pos hL hn)).mpr (by nlinarith)
  convert (sub_le_sub_left hbound b) using 1 <;> ring


private abbrev target : ℝ := 69/250

private structure Cert {m : ℕ} (n : ℕ) (M : Finset (Fin m)) (v : Finset (Fin m) → ℝ) (z : ℝ) where
  w : Finset (Fin m) → ℝ
  W : Finset (Fin m) → Fin m → ℝ
  pos : ∀ S,0≤w S
  total : ∑ S,w S = 1
  inside : ∀ S,0<w S → S⊆M
  load : ∀ e, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => e∈S),w S ≤ 1/(n:ℝ)
  wpos : ∀ S e,0≤W S e
  unit : ∀ S,0<w S → ∑ e ∈ S,W S e=1
  minor : ∀ S,0<w S → ∀ B⊆S, z*(∑ e ∈ B,W S e) ≤ v B


open AnyPriceShare.Bidding
private abbrev a : ℝ := 2751/10000
private lemma xmono {m : ℕ} {v : Finset (Fin m) → ℝ} (h : DSICHardRev.IsXOS v) :
    Monotone v ∧ v ∅=0 := by
  obtain ⟨W,hW,hp,hv⟩ := h
  refine ⟨?_,by simp [hv]⟩
  intro S T h
  rw [hv,hv]
  exact sup'_le _ _ fun w hw => (sum_le_sum_of_subset_of_nonneg h fun j _ _ => hp w hw j).trans (le_sup' _ hw)

private lemma attain {m n : ℕ} (v : Finset (Fin m) → ℝ) :
    ∃ w : Finset (Fin m) → ℝ, (∑ S,w S=1) ∧ (∀ S,0≤w S) ∧
      (∀ S,0<w S → anyPriceDual (1/(n:ℝ)) v univ ≤ v S) ∧
      ∀ e, (∑ S ∈ univ.filter (fun S : Finset (Fin m) => e∈S), w S) ≤ 1/(n:ℝ) := by
  classical
  let F (b : ℝ) := ∃ w : Finset (Fin m) → ℝ, (∑ S,w S=1) ∧ (∀ S,0≤w S) ∧
    (∀ S,v S<b → w S=0) ∧ ∀ e,(∑ S ∈ univ.filter (fun S : Finset (Fin m) => e∈S),w S) ≤ 1/(n:ℝ)
  let A := (univ.image v).filter F
  have em : F (v ∅) := by
    refine ⟨fun S => if S=∅ then 1 else 0,by simp,?_,?_,?_⟩
    · intro S; by_cases hh : S=∅ <;> simp [hh]
    · intro S h; by_cases hh : S=∅ <;> simp_all
    · intro e; simp
  have live : A.Nonempty := ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),em⟩⟩
  have best := (mem_filter.mp (max'_mem A live)).2
  have hsup : anyPriceDual (1/(n:ℝ)) v univ ≤ A.max' live := by
    unfold anyPriceDual
    simp only [powerset_univ,mem_univ,true_implies]
    apply csSup_le (s:={b | F b}) ⟨_,em⟩
    rintro b ⟨w,hw,hp,hb,hl⟩
    let S := univ.filter (fun T => 0<w T)
    have hS : S.Nonempty := by
      by_contra! h
      have zero : ∀ T, w T=0 := fun T => le_antisymm (le_of_not_gt (fun hT => by
        have : T ∈ S := mem_filter.mpr ⟨mem_univ _,hT⟩
        simpa [h] using this)) (hp T)
      simp [zero] at hw
    obtain ⟨T,hT,hmin⟩ := exists_min_image S v hS
    have hfar : F (v T) := by
      refine ⟨w,hw,hp,fun B hB => ?_,hl⟩
      exact le_antisymm (le_of_not_gt (fun h => (not_lt_of_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩))) hB)) (hp _)
    have bb : b ≤ v T := le_of_not_gt (fun h => (ne_of_gt (mem_filter.mp hT).2) (hb _ h))
    exact bb.trans (le_max' _ _ (mem_filter.mpr ⟨mem_image_of_mem v (mem_univ T),hfar⟩))
  obtain ⟨w,hw,hp,hb,hl⟩ := best
  exact ⟨w,hw,hp,fun S hs => hsup.trans (le_of_not_gt (fun h => hs.ne' (hb _ h))),hl⟩

private lemma supporting {m : ℕ} {v : Finset (Fin m) → ℝ} (hv : DSICHardRev.IsXOS v)
    (A : Finset (Fin m)) : ∃ w : Fin m → ℝ, (∀ e, 0≤w e) ∧ (∑ e ∈ A,w e)=v A ∧
      ∀ B, (∑ e ∈ B,w e) ≤ v B := by
  obtain ⟨W,hW,hp,he⟩ := hv
  obtain ⟨w,hw,h⟩ := exists_mem_eq_sup' hW (fun w => ∑ e ∈ A,w e)
  exact ⟨w,hp _ hw,(he A ▸ h.symm),fun B => (le_sup' (fun w => ∑ e ∈ B,w e) hw).trans_eq (he B).symm⟩

private lemma expected_price {m : ℕ} (p : Fin m → ℝ) (hp : ∀ e,0≤p e)
    (lam : Finset (Fin m) → ℝ) (r : ℝ)
    (hl : ∀ e, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => e∈S),lam S ≤ r) :
    (∑ S,lam S*(∑ e ∈ S,p e)) ≤ r*∑ e,p e := by
  classical
  have rep (S : Finset (Fin m)) : (∑ e∈S,p e)=∑ e, if e∈S then p e else 0 := by
    rw [← sum_filter]; simp
  simp_rw [rep,mul_sum]
  rw [sum_comm]
  simp only [mem_univ,if_true]
  apply sum_le_sum
  intro e _
  simpa [sum_filter,sum_mul,mul_ite] using mul_le_mul_of_nonneg_right (hl e) (hp e)

private lemma finish_matching {n m : ℕ} (hn : 0<n) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, Monotone (v i)) (z : Fin n → ℝ) (U : Finset (Fin n)) (W : Finset (Fin m))
    (M : Finset (Fin n × Fin m)) (hm : IsPerfectMatchingBetween (fun i e => z i ≤ v i {e}) U W M)
    (Q : Fin n → Finset (Fin m)) (inside : ∀ i ∉ U, Disjoint W (Q i))
    (sep : ∀ i ∉ U,∀ j ∉ U,i≠j → Disjoint (Q i) (Q j)) (val : ∀ i ∉ U,z i ≤ v i (Q i)) :
    ∃ P : Fin m → Fin n, ∀ i,z i ≤ v i (allocBundle P i) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let P (e : Fin m) : Fin n := if h : ∃ p ∈ M,p.2=e then h.choose.1 else
    if h : ∃ j ∉ U,e ∈ Q j then h.choose else 0
  refine ⟨P,fun i => ?_⟩
  by_cases hi : i ∈ U
  · obtain ⟨p,hp,rfl⟩ := hm.2.2.1 _ hi
    refine (hm.1.1 _ hp).trans (hv _ (singleton_subset_iff.mpr ?_))
    have wit : ∃ q∈M,q.2=p.2 := ⟨p,hp,rfl⟩
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa only [P,dif_pos wit] using congrArg Prod.fst (hm.1.2.2 _ wit.choose_spec.1 _ hp wit.choose_spec.2)
  · apply (val i hi).trans (hv _ ?_)
    intro e he
    have no : ¬ ∃ q∈M,q.2=e := by
      rintro ⟨q,hq,rfl⟩
      exact disjoint_left.mp (inside i hi) (hm.2.1 q hq).2 he
    have wit : ∃ j ∉ U,e∈Q j := ⟨i,hi,he⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [P,dif_neg no,dif_pos wit]
    by_contra hne
    exact disjoint_left.mp (sep _ wit.choose_spec.1 _ hi hne) wit.choose_spec.2 he


private lemma p_sum {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) :
    price p S = ∑ e∈S,p e := by simp [price,valAt,← sum_filter]
private def mass {m : ℕ} (w : Finset (Fin m) → ℝ) (W : Finset (Fin m) → Fin m → ℝ)
    (F : Finset (Fin m) → Finset (Fin m)) := ∑ S,w S*(∑ e∈F S,W S e)
private def rate (g e : ℝ) (n : ℕ) := if 3*target ≤ g-e then
    2*(1-3*target)/((g-e-12*target+3)*n) else 4*target/(3*(g-e-target)*n)
private lemma gamma_step (n k : ℕ) (b e : ℝ) (hk : 1≤k) :
    gammaF target n b e (k+1) = (1-rate (gammaF target n b e k) e n)*gammaF target n b e k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [gammaF,rate]
  split <;> simp_all
private lemma rate_pos {g e : ℝ} {n : ℕ} (hn : 0<n) (h : target < g-e) : 0 < rate g e n := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  dsimp [rate]
  split
  next hh => exact div_pos (by norm_num [target]) (mul_pos (by dsimp [target] at *; linarith) hn')
  next => exact div_pos (by norm_num [target]) (mul_pos (by linarith) hn')
private lemma perturbed :
    ∃ e : ℝ, 0<e ∧ e<1/100 ∧ ∀ n : ℕ,0<n → ∀ k≤n,
      target+e < gammaF target n (1-e) e k := by
  obtain ⟨q,htq,hq,heq⟩ := crit
  let r := (target+q)/2
  have hat : target<r := by dsimp [r,target] at *; linarith
  have hrq : r<q := by dsimp [r,target] at *; linarith
  have hbudget := budget heq hq (by norm_num [target] : 3/11 ≤ target) hat hrq
  let f (e : ℝ) := L target e (3*q) + H target e (1-e) - H target e (3*q) - L target e r
  have hf : ContinuousAt f 0 := by
    unfold f L H; fun_prop (disch := norm_num)
  have h0 : 1<f 0 := by simpa [f] using hbudget
  have near :=  (hf.eventually (lt_mem_nhds h0)).and
    ((gt_mem_nhds (show (0 : ℝ) < min (1/100) (min (r-target) (min (1-3*q) (3*q-3*target))) by
      simp only [lt_min_iff]; exact ⟨by norm_num,by linarith,by linarith,by linarith⟩)))
  obtain ⟨d,hd,ball⟩ := Metric.eventually_nhds_iff.mp near
  let e := d/2
  have he : 0<e := by dsimp [e]; linarith
  obtain ⟨hb,hs⟩ := ball (y:=e) (by rw [Real.dist_eq,sub_zero,abs_of_pos he]; dsimp [e]; linarith)
  simp only [lt_min_iff,Set.mem_Iio] at hs
  refine ⟨e,he,hs.1,fun n hn k hk => ?_⟩
  have ep : e < r-target := hs.2.1
  have ep' : e<1-3*q := hs.2.2.1
  have ep'' : e<3*q-3*target := hs.2.2.2
  apply lt_of_lt_of_le (show target+e<r by linarith)
  apply @fbar target e (3*q) r (1-e) n k (by norm_num [target]) (by norm_num [target])
    he.le (by linarith) (by dsimp [r,target] at *; linarith) (by linarith) hn
  have frac := (div_le_one (by exact_mod_cast hn : 0<(n:ℝ))).mpr (by exact_mod_cast hk : (k:ℝ)≤n)
  apply frac.trans
  simpa [pot,show ¬(1-e≤3*q) by linarith,show r≤3*q by dsimp [r,target] at *; linarith,f] using hb.le

private lemma offer {m n : ℕ} {M : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n M v z) (hn : 0<n) (hz : 0<z) (F : Finset (Fin m) → Finset (Fin m))
    (hF : ∀ S,F S ⊆ S) (hsmall : ∀ S,0<C.w S → ∀ e∈F S,v {e} < target*z)
    (g δ : ℝ) (hg : target < g-δ) (hcur : g-δ ≤ mass C.w C.W F)
    (p : Fin m → ℝ) (hp : ∀ e,0≤p e) :
    ∃ S, 0<C.w S ∧ ∃ B⊆F S, target ≤ ∑ e∈B,C.W S e ∧
      price p B ≤ rate g δ n * price p univ := by
  classical
  let y := fun S => ∑ e ∈ F S,C.W S e
  let Z := ∑ S,C.w S*countWeight target (y S)
  have ha : 0<target := by norm_num [target]
  have hne : ∃ S, 0<C.w S ∧ target≤y S := by
    by_contra! h
    have hh : ∑ S,C.w S*y S ≤ ∑ S,C.w S*target := by
      apply sum_le_sum; intro S _
      rcases (C.pos S).eq_or_lt with h0|h'
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (h S h').le h'.le
    rw [← sum_mul,C.total,one_mul] at hh
    exact hg.not_ge (hcur.trans hh)
  let A := univ.filter (fun B => ∃ S,0<C.w S ∧ B⊆F S ∧ target≤∑ e∈B,C.W S e)
  have hA : A.Nonempty := by
    obtain ⟨S,hs,ht⟩ := hne
    exact ⟨F S,mem_filter.mpr ⟨mem_univ _,S,hs,Subset.rfl,ht⟩⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image A (price p) hA
  obtain ⟨S,hs,sub,hv⟩ := (mem_filter.mp hB).2
  refine ⟨S,hs,B,sub,hv,?_⟩
  let d := price p B
  have hd : 0≤d := by dsimp [d]; rw [p_sum]; exact sum_nonneg (fun e _ => hp e)
  have hlocal (S) (hs : 0<C.w S) : countWeight target (y S)*d ≤ price p S := by
    let T := F S
    let u (X : Finset (Fin m)) := ∑ e∈X,C.W S e
    have hsm : ∀ e∈T,C.W S e<target := by
      intro e he
      have hh := C.minor S hs {e} (singleton_subset_iff.mpr (hF S he))
      simp at hh
      nlinarith [hsmall S hs e he]
    obtain ⟨Bs,hBs⟩ := split_ready T T u target ha (fun e he => by simpa [u] using hsm e he) le_rfl (C.W S) (C.wpos S)
      (fun _ _ => rfl)
    have cheap (X : Finset (Fin m)) (hX : X⊆T) (hv : target≤u X) : d≤price p X :=
      hmin X (mem_filter.mpr ⟨mem_univ _,S,hs,hX,hv⟩)
    apply (local_cost hp ha (hF S) Bs hBs (fun h _ => cheap _ le_rfl h) (fun h X hm hX => ?_)).trans
    · rw [p_sum,p_sum]; exact sum_le_sum_of_subset_of_nonneg (hF S) (fun e _ _ => hp e)
    · by_cases h3 : 3*target≤u T
      · exact cheap _ ((hBs.2 h3).2.1 X hm).1 hX
      · exact cheap _ ((hBs.1 h (lt_of_not_ge h3)).2.1 X hm).1 hX
  have hZ : Z*d ≤ 1/(n:ℝ)*price p univ := by
    apply le_trans _ (packing p hp C.w _ C.load)
    dsimp only [Z]; rw [sum_mul]; apply sum_le_sum; intro S _
    rcases (C.pos S).eq_or_lt with he|he
    · simp [← he]
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlocal S he) he.le
  have hy (S) (hs : 0<C.w S) : y S ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (hF S) (fun e _ _ => C.wpos S e)).trans_eq (C.unit S hs)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have bound {A L : ℝ} (hA : 0<A) (hL : 0<L) (hle : L≤A*Z) :
      d ≤ A/(L*n)*price p univ := by
    have aux := mul_le_mul_of_nonneg_right hle hd
    have aux' := mul_le_mul_of_nonneg_left hZ hA.le
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hL hn')]
    rw [one_div_mul_eq_div,← mul_div_assoc] at aux'
    have hp' := (le_div_iff₀ hn').mp aux'
    nlinarith [mul_le_mul_of_nonneg_right aux hn'.le]
  dsimp only [rate]
  split
  next h3 =>
    apply bound (by norm_num [target]) (by dsimp [target] at *; linarith)
    have h := weighted_affine C.w y (fun S => countWeight target (y S)) C.pos C.total
      1 (3-12*target) (2*(1-3*target)) (fun S hs => by linarith [(affine target _ ha (by norm_num [target]) (hy S hs)).2.1 (by norm_num [target])])
    change g-δ ≤ ∑ S,C.w S*y S at hcur
    change _ ≤ 2*(1-3*target)*Z at h
    linarith
  next =>
    apply bound (by norm_num [target]) (by linarith)
    have h := weighted_affine C.w y (fun S => countWeight target (y S)) C.pos C.total
      3 (-3*target) (4*target) (fun S hs => by linarith [(affine target _ ha (by norm_num [target]) (hy S hs)).2.2 (by norm_num [target])])
    change g-δ ≤ ∑ S,C.w S*y S at hcur
    change _ ≤ 4*target*Z at h
    linarith

private noncomputable def certificate {m n : ℕ} (v : Finset (Fin m) → ℝ) (hv : DSICHardRev.IsXOS v)
    (z : ℝ) (hz : 0<z) (h : z=anyPriceDual (1/(n:ℝ)) v univ) : Cert n univ v z := by
  classical
  let lam := (attain (n:=n) v).choose
  obtain ⟨hl,hp,hge,hload⟩ := (attain (n:=n) v).choose_spec
  let W := fun S => (supporting hv S).choose
  have hw S := (supporting hv S).choose_spec
  let ws := fun S e => if 0<v S then W S e/v S else 0
  have vs (S) (hs : 0<lam S) : 0<v S := hz.trans_le (h ▸ hge S hs)
  refine ⟨lam,ws,hp,hl,fun S _ => subset_univ S,hload,?_,?_,?_⟩
  · intro S e
    dsimp only [ws]; split <;> first | exact div_nonneg ((hw S).1 e) (by positivity) | rfl
  · intro S hs
    simp only [ws,if_pos (vs S hs),← sum_div]
    rw [show (∑ e∈S,W S e)=v S from (hw S).2.1,div_self (vs S hs).ne']
  · intro S hs B _
    simp only [ws,if_pos (vs S hs),← sum_div,← mul_div_assoc]
    have hsum : 0≤∑ e∈B,W S e := sum_nonneg fun e _ => (hw S).1 e
    apply le_trans _ ((hw S).2.2 B)
    exact (div_le_iff₀ (vs S hs)).mpr (by nlinarith [mul_le_mul_of_nonneg_right (h ▸ hge S hs : z≤v S) hsum])

private noncomputable def condition_cert {m n k : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ}
    {z : ℝ} (C : Cert n A v z) (R : Finset (Fin m)) (hn : 0<n) (hk : 0<k)
    (hc : k+R.card ≤ n) : Cert k (A \ R) v z := by
  classical
  let T := univ.filter (fun S : Finset (Fin m) => Disjoint S R)
  let b := ∑ S∈T,C.w S
  let p (e : Fin m) : ℝ := if e∈R then 1 else 0
  have ecard (S : Finset (Fin m)) : (∑ e∈S,p e) = ((S∩R).card : ℝ) := by
    dsimp [p]; rw [← sum_filter]; simp [filter_mem_eq_inter]
  have hpp e : 0≤p e := by dsimp [p]; split <;> norm_num
  have price := expected_price p hpp C.w _ C.load
  simp_rw [ecard] at price
  rw [univ_inter,one_div_mul_eq_div] at price
  have keep : 1 ≤ ((R.card : ℝ)/n)+b := by
    have localb (S : Finset (Fin m)) : C.w S ≤ C.w S*(S∩R).card + (if S∈T then C.w S else 0) := by
      by_cases h : Disjoint S R
      · simp [T,h,Finset.disjoint_iff_inter_eq_empty.mp h]
      · have hn' : (S∩R).Nonempty := not_disjoint_iff_nonempty_inter.mp h
        have h1 : (1:ℝ) ≤ (S∩R).card := by exact_mod_cast card_pos.mpr hn'
        simp [T,h]
        nlinarith [mul_le_mul_of_nonneg_left h1 (C.pos S)]
    have hh := sum_le_sum (s:=univ) (fun S _ => localb S)
    simp only [C.total,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at hh
    dsimp only [b]; linarith
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hc' : (k:ℝ)+R.card ≤ n := by exact_mod_cast hc
  have low : (k:ℝ)/n ≤ b := by
    have h := (le_sub_iff_add_le').mpr hc'
    have h' := div_le_div_of_nonneg_right h hn'.le
    rw [sub_div,div_self hn'.ne'] at h'
    linarith
  have hb := (div_pos hk' hn').trans_le low
  let w (S : Finset (Fin m)) := if S∈T then C.w S/b else 0
  have ok (S) (h : 0<w S) : Disjoint S R ∧ 0<C.w S := by
    dsimp [w] at h
    split at h
    next hm => exact ⟨(mem_filter.mp hm).2,(div_pos_iff_of_pos_right hb).mp h⟩
    next => linarith
  refine ⟨w,C.W,fun S => ?_,?_,?_,?_,C.wpos,fun S hs => C.unit S (ok S hs).2,
    fun S hs => C.minor S (ok S hs).2⟩
  · dsimp [w]; split <;> first | exact div_nonneg (C.pos _) hb.le | rfl
  · dsimp [w]; rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_div,show (∑ S∈T,C.w S)=b from rfl,div_self hb.ne']
  · intro S hs e he
    exact mem_sdiff.mpr ⟨C.inside S (ok S hs).2 he,disjoint_left.mp (ok S hs).1 he⟩
  · intro e
    apply le_trans (sum_le_sum (g:=fun S => C.w S/b) (fun S _ => by
      dsimp [w]; split <;> first | rfl | exact div_nonneg (C.pos _) hb.le))
    rw [← sum_div,div_le_iff₀ hb,one_div_mul_eq_div]
    apply (C.load e).trans
    apply (le_div_iff₀ hk').mpr
    simpa only [one_div_mul_eq_div] using low

private def itemMass {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (e : Fin m) := ∑ S,C.w S*valAt (C.W S) S e
private lemma item_pos {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (e : Fin m) : 0 ≤ itemMass C e :=
  sum_nonneg fun S _ => mul_nonneg (C.pos _) (by unfold valAt; split <;> first | exact C.wpos _ _ | rfl)
private lemma item_rep {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (R : Finset (Fin m)) :
    (∑ e∈R,itemMass C e) = mass C.w C.W (fun S => S∩R) := by
  classical
  dsimp [mass,itemMass]; rw [sum_comm]; apply sum_congr rfl; intro S _
  rw [← mul_sum]; congr 1
  unfold valAt
  rw [← sum_filter,filter_mem_eq_inter,inter_comm]
private lemma item_total {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) : (∑ e∈A,itemMass C e) = 1 := by
  rw [item_rep,← C.total]
  apply sum_congr rfl; intro S _
  rcases (C.pos S).eq_or_lt with h|hs
  · simp [← h]
  · simp [inter_eq_left.mpr (C.inside S hs),C.unit S hs]


private def fprice {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (F : Finset (Fin m) → Finset (Fin m)) (e : Fin m) :=
  ∑ S,C.w S*valAt (C.W S) (F S) e
private lemma fp_pos {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (F : Finset (Fin m) → Finset (Fin m)) (e : Fin m) : 0≤fprice C F e :=
  sum_nonneg fun S _ => mul_nonneg (C.pos _) (by unfold valAt; split <;> first | exact C.wpos _ _ | rfl)
private lemma fp_rep {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (F : Finset (Fin m) → Finset (Fin m)) (B : Finset (Fin m)) :
    (∑ e∈B,fprice C F e) = mass C.w C.W (fun S => F S ∩ B) := by
  dsimp [fprice,mass]; rw [sum_comm]; apply sum_congr rfl; intro S _
  rw [← mul_sum]; congr 1; simp [valAt,← sum_filter,filter_mem_eq_inter,inter_comm]
private lemma fp_total {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (F : Finset (Fin m) → Finset (Fin m)) :
    (∑ e,fprice C F e)=mass C.w C.W F := by simp only [fp_rep,inter_univ]
private lemma fp_le {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (F : Finset (Fin m) → Finset (Fin m)) (hF : ∀ S,F S⊆S) (e) :
    fprice C F e ≤ itemMass C e := by
  apply sum_le_sum; intro S _
  apply mul_le_mul_of_nonneg_left _ (C.pos S)
  by_cases he : e∈F S
  · simp [valAt,he,hF S he]
  · simp only [valAt,if_neg he]; split <;> first | exact C.wpos _ _ | rfl
private lemma support_loss {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (F : Finset (Fin m) → Finset (Fin m)) (hF : ∀ S,F S⊆S)
    (u : Fin m → ℝ) (hu : ∀ e,0≤u e) (B : Finset (Fin m)) (bu : (∑ e∈B,u e) ≤ 1)
    (c η : ℝ) (hc : 0<c) (he : 0<η) (param : 1/(n:ℝ)≤c*η) :
    let b := mass C.w C.W F
    let d := ∑ e∈B,fprice C F e
    ∃ G : Finset (Fin m) → Finset (Fin m), (∀ S,G S⊆F S) ∧
      0≤b-mass C.w C.W G ∧ b-mass C.w C.W G≤c ∧ b-mass C.w C.W G≤d ∧
      ∀ S, (∑ e∈G S ∩ B,u e) ≤ η*d/c := by
  classical
  dsimp only
  let d := ∑ e∈B,fprice C F e
  have dp : 0≤d := sum_nonneg (fun e _ => fp_pos _ _ _)
  let I (S : Finset (Fin m)) := F S∩B
  let harm (S : Finset (Fin m)) := ∑ e∈I S,u e
  let cut (S : Finset (Fin m)) := d≤c ∨ η<harm S
  let G (S : Finset (Fin m)) := if cut S then F S \ B else F S
  let loss (S : Finset (Fin m)) := if cut S then ∑ e∈I S,C.W S e else 0
  have gp S : G S ⊆ F S := by dsimp [G]; split <;> first | exact sdiff_subset | rfl
  have lp S : 0≤loss S := by dsimp [loss]; split <;> first | exact sum_nonneg (fun _ _ => C.wpos _ _) | rfl
  have exactL : mass C.w C.W F - mass C.w C.W G = ∑ S,C.w S*loss S := by
    dsimp only [mass]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro S _
    rw [← mul_sub]; congr 1
    by_cases h : cut S
    · simp only [loss,G,if_pos h]
      linarith only [sum_inter_add_sum_sdiff (F S) B (C.W S)]
    · simp [loss,G,h]
  have hle : (∑ S,C.w S*loss S) ≤ d := by
    dsimp only [d]; rw [fp_rep]
    apply sum_le_sum; intro S _
    apply mul_le_mul_of_nonneg_left _ (C.pos _)
    dsimp [loss,I]; split <;> first | rfl | exact sum_nonneg (fun _ _ => C.wpos _ _)
  refine ⟨G,gp,?_,?_,?_,?_⟩
  · rw [exactL]; exact sum_nonneg fun S _ => mul_nonneg (C.pos S) (lp S)
  · rw [exactL]
    by_cases low : d≤c
    · exact hle.trans low
    have priced (S) (hs : 0<C.w S) : η*loss S ≤ harm S := by
      by_cases h : cut S
      · have high := h.resolve_left low
        have l1 : loss S ≤ 1 := by simp only [loss,if_pos h]
                                   exact (sum_le_sum_of_subset_of_nonneg (inter_subset_left.trans (hF S))
                                     (fun _ _ _ => C.wpos _ _)).trans_eq (C.unit S hs)
        nlinarith [mul_le_mul_of_nonneg_left l1 he.le]
      · simp only [loss,if_neg h,mul_zero]; exact sum_nonneg fun _ _ => hu _
    let p (e : Fin m) := if e∈B then u e else 0
    have sp : (∑ e,p e) ≤ 1 := by simpa [p,← sum_filter] using bu
    have ph S : harm S ≤ ∑ e∈S,p e := by
      have hi : I S ⊆ S∩B := inter_subset_inter_right (hF S)
      apply (sum_le_sum_of_subset_of_nonneg hi (fun e _ _ => hu e)).trans_eq
      simp [p,← sum_filter,filter_mem_eq_inter]
    have expc := expected_price p (fun e => by dsimp [p]; split <;> first | exact hu _ | rfl) C.w _ C.load
    have hh : η*(∑ S,C.w S*loss S) ≤ ∑ S,C.w S*(∑ e∈S,p e) := by
      rw [mul_sum]; apply sum_le_sum; intro S _
      rcases (C.pos S).eq_or_lt with h|h
      · simp [← h]
      · nlinarith [mul_le_mul_of_nonneg_left ((priced S h).trans (ph S)) h.le]
    have tot := (hh.trans expc).trans (mul_le_mul_of_nonneg_left sp (by positivity))
    apply le_of_mul_le_mul_left (a:=η) _ he
    nlinarith only [tot,param]
  · rw [exactL]; exact hle
  · intro S
    by_cases h : cut S
    · have rem : G S ∩ B = ∅ := by ext e; simp [G,h]
      rw [rem,sum_empty]; exact div_nonneg (mul_nonneg he.le dp) hc.le
    · have big : c<d := lt_of_not_ge (fun h' => h (Or.inl h'))
      have bound : harm S ≤ η := le_of_not_gt (fun h' => h (Or.inr h'))
      simp only [G,if_neg h]
      apply bound.trans ((le_div_iff₀ hc).mpr (mul_le_mul_of_nonneg_left big.le he.le))

private def coeff (x : ℝ) := max (3*(x-target)/(4*target)) ((x-12*target+3)/(2*(1-3*target)))
private lemma coeff_rate (g e : ℝ) (n : ℕ) : rate g e n = 1/(coeff (g-e)*n) := by
  dsimp [rate,coeff]
  split
  next h =>
    rw [max_eq_right (by norm_num [target] at h ⊢; linarith)]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul]; ring
  next h =>
    rw [max_eq_left (by norm_num [target] at h ⊢; linarith)]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul]; ring
private lemma rate_slack {g δ : ℝ} {n : ℕ} (hn : 0<n) (hd : 0<δ) (hg : target < g-δ) (hu : g ≤ 1) :
    (1+δ/4)*rate g (δ/2) n ≤ rate g δ n := by
  have cp : 0<coeff (g-δ) := lt_max_of_lt_left (div_pos (mul_pos (by norm_num) (sub_pos.mpr hg)) (by norm_num [target]))
  have c1 : coeff (g-δ) ≤ 2 := by rw [coeff,max_le_iff]; norm_num [target] at *; constructor <;> linarith
  have rise : coeff (g-δ)+δ/2 ≤ coeff (g-δ/2) := by
    rw [coeff,coeff,← max_add_add_right, max_le_iff]
    constructor
    · apply le_trans _ (le_max_left _ _)
      norm_num [target]; linarith
    · apply le_trans _ (le_max_right _ _)
      norm_num [target]; linarith
  have cp' : 0<coeff (g-δ/2) := by linarith
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  rw [coeff_rate,coeff_rate,mul_one_div,div_le_div_iff₀ (mul_pos cp' hn') (mul_pos cp hn')]
  have hh : (1+δ/4)*coeff (g-δ) ≤ coeff (g-δ/2) := by nlinarith [mul_le_mul_of_nonneg_left c1 hd.le]
  nlinarith [mul_le_mul_of_nonneg_right hh hn'.le]

private lemma params (δ : ℝ) (hd : 0<δ) :
    ∃ N : ℕ, 2≤N ∧ ∀ n≥N,∃ t c η D : ℝ,0<t ∧ 0<c ∧ 0<η ∧ 0<D ∧
      Real.log n ≤ t*δ/2 ∧ t*c ≤ δ*target/8 ∧ 1/(n:ℝ)≤c*η ∧
      1≤D*δ ∧ η*D/c ≤ target-a := by
  let D := 1/δ
  let h := δ*target/16
  let x := (target-a)*h^2*δ^2/(4*D)
  have hp : 0<h := by dsimp [h,target]; positivity
  have dp : 0<D := by dsimp [D]; positivity
  have xp : 0<x := by dsimp [x]; exact div_pos (mul_pos (mul_pos (by norm_num [target,a]) (sq_pos_of_pos hp)) (sq_pos_of_pos hd)) (by positivity)
  have conv : Filter.Tendsto (fun n : ℕ => (Real.log (n:ℝ))^2/(n:ℝ)) Filter.atTop (nhds 0) := by
    have hh := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [Function.comp_def,Real.rpow_two] using hh
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (conv.eventually (gt_mem_nhds xp))
  refine ⟨max 2 N,by omega,?_⟩
  intro n hn
  have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hnp : 0<(n:ℝ) := by linarith
  have lp := Real.log_pos hn'
  let t := 2*Real.log n/δ
  let c := h/t
  let η := 1/((n:ℝ)*c)
  have tp : 0<t := div_pos (by positivity) hd
  have cp : 0<c := div_pos hp tp
  have ep : 0<η := div_pos zero_lt_one (mul_pos hnp cp)
  have eq : t*c=h := by dsimp [c]; field_simp
  refine ⟨t,c,η,D,tp,cp,ep,dp,?_,?_,?_,?_,?_⟩
  · dsimp [t]; field_simp; linarith
  · rw [eq]; dsimp [h,target]; linarith
  · dsimp [η]; apply le_of_eq; field_simp
  · dsimp [D]; rw [one_div_mul_cancel hd.ne']
  · have hh : Real.log (n:ℝ)^2/(n:ℝ) < x := hN n (by omega)
    dsimp [η,c,t,x] at hh ⊢
    field_simp at hh ⊢
    nlinarith

private lemma mgf_step {t c δ g g' r b b' : ℝ} (ht : 0<t) (hc : 0<c) (hd : 0<δ) (hd1 : δ<1/100)
    (hg : 0<g) (hg' : target≤g') (step : g'=(1-r)*g) (hcap : t*c≤δ*target/8)
    (non : 0≤b-b') (small : b-b'≤c) :
    Real.exp (-t*b'/g') - Real.exp (-t*b/g) ≤
      (t/g')*Real.exp (-t*b/g')*((1+δ/4)*(b-b')-r*b) := by
  have gp : 0<g' := (by norm_num [target] : 0<target).trans_le hg'
  let x := t*(b-b')/g'
  have xp : 0≤x := div_nonneg (mul_nonneg ht.le non) gp.le
  have boundx : x ≤ δ/8 := (div_le_iff₀ gp).mpr (calc _ ≤ t*c := mul_le_mul_of_nonneg_left small ht.le
      _ ≤ δ*target/8 := hcap
      _ ≤ δ/8*g' := by rw [show δ*target/8=δ/8*target by ring]; exact mul_le_mul_of_nonneg_left hg' (by positivity))
  have tx : Real.exp x ≤ 1+(1+δ/4)*x := by
    have xu : x<1 := by linarith
    apply (Real.exp_bound_div_one_sub_of_interval xp xu).trans ((div_le_iff₀ (by linarith : 0<1-x)).mpr ?_)
    have hx' : (1+δ/4)*x ≤ δ/4 := by
      nlinarith [mul_le_mul_of_nonneg_right (show 1+δ/4≤2 by linarith) xp]
    nlinarith [mul_le_mul_of_nonneg_right hx' xp]
  have eq : -t*b'/g' = -t*b/g'+x := by dsimp [x]; ring
  have eq' : -t*b/g = -t*b/g'+t*r*b/g' := by field_simp; rw [step]; ring
  rw [eq,eq',Real.exp_add,Real.exp_add]
  have l := mul_le_mul_of_nonneg_left tx (Real.exp_nonneg (-t*b/g'))
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*r*b/g')) (Real.exp_nonneg (-t*b/g'))
  dsimp [x] at l ⊢
  simp only [div_eq_mul_inv] at l h ⊢
  linarith only [l,h]


private lemma small_allocation {n m : ℕ} (hn : 0<n) (W : Finset (Fin m))
    (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n → ℝ) (hz : ∀ i,0<z i)
    (C : ∀ i,Cert n W (v i) (z i)) (small : ∀ i,∀ e∈W,v i {e}<a*z i)
    (δ t c η D : ℝ) (hd : 0<δ) (hd1 : δ<1/100) (ht : 0<t) (hc : 0<c) (he : 0<η) (hD : 0<D)
    (logn : Real.log n ≤ t*δ/2) (tc : t*c≤δ*target/8) (param : 1/(n:ℝ)≤c*η)
    (initD : 1≤D*δ) (allow : η*D/c ≤ target-a)
    (dom : ∀ k≤n,target+δ < gammaF target n (1-δ) δ k) :
    ∃ Q : Fin n → Finset (Fin m), (∀ i,Q i ⊆ W ∧ a*z i ≤ v i (Q i)) ∧
      ∀ i j,i≠j → Disjoint (Q i) (Q j) := by
  classical
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  let p0 (e : Fin m) := ∑ i,itemMass (C i) e
  let danger (B : Finset (Fin m)) := ∑ e∈B,p0 e
  have p0pos e : 0≤p0 e := sum_nonneg fun i _ => item_pos (C i) e
  have itemtot (i : Fin n) : (∑ e,itemMass (C i) e)=1 := by
    rw [item_rep,← (C i).total]; apply sum_congr rfl; intro S _
    rcases ((C i).pos S).eq_or_lt with h|h
    · simp [← h]
    · simp [(C i).unit S h]
  have ptot : (∑ e,p0 e)=n := by dsimp [p0]; rw [sum_comm]; simp [itemtot]
  let g := gammaF target n (1-δ) δ
  let β (F : Fin n → Finset (Fin m) → Finset (Fin m)) (i : Fin n) := mass (C i).w (C i).W (F i)
  let goal (k : ℕ) (A : Finset (Fin n)) (F : Fin n → Finset (Fin m) → Finset (Fin m)) :=
    (∑ i∈A,Real.exp (-t*β F i/g k)) ≤ (n:ℝ)*Real.exp (-t)
  have run (A : Finset (Fin n)) (k : ℕ) (hk : 1≤k) (count : A.card+k=n+1)
      (upper : g k ≤ 1) (F : Fin n → Finset (Fin m) → Finset (Fin m))
      (inside : ∀ i S,F i S⊆S) (safe : ∀ i S,(F i S).Nonempty → danger S≤D)
      (inv : goal k A F) :
      ∃ Q : Fin n → Finset (Fin m),
        (∀ i∈A,∃ S,0<(C i).w S ∧ Q i⊆F i S ∧ a*z i ≤ v i (Q i)) ∧
        ∀ i∈A,∀ j∈A,i≠j → Disjoint (Q i) (Q j) := by
    induction A using Finset.induction_on generalizing k F with
    | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
    | @insert i A hi ih =>
      rw [card_insert_of_notMem hi] at count
      have hk' : k≤n := by omega
      have hg := dom k hk'
      change target+δ<g k at hg
      have gp : 0<g k := by linarith [show 0<target by norm_num [target]]
      have beta_bound : g k-δ/2 ≤ β F i := by
        have hh := single_le_sum (f:=fun j => Real.exp (-t*β F j/g k))
          (fun j _ => Real.exp_nonneg _) (mem_insert_self i A)
        have hle := hh.trans inv
        rw [← Real.exp_log hn',← Real.exp_add,Real.exp_le_exp] at hle
        have hh' := (div_le_iff₀ gp).mp hle
        have hlg := mul_le_mul_of_nonneg_right logn gp.le
        have htu := mul_le_mul_of_nonneg_left upper (show 0≤t*δ/2 by positivity)
        apply le_of_mul_le_mul_left (a:=t) _ ht
        nlinarith only [hh',hlg,htu]
      let g' := g (k+1)
      let b := β F
      let weight (j : Fin n) := Real.exp (-t*b j/g')
      let p (e : Fin m) := ∑ j∈A,weight j*fprice (C j) (F j) e
      have pp e : 0≤p e := sum_nonneg fun j _ => mul_nonneg (Real.exp_nonneg _) (fp_pos _ _ _)
      have hsm S (hs : 0<(C i).w S) e (hem : e∈F i S) : v i {e}<target*z i :=
        (small i e ((C i).inside S hs (inside i S hem))).trans_le
          (mul_le_mul_of_nonneg_right (by norm_num [a,target]) (hz i).le)
      obtain ⟨S,hs,B,hBF,hunit,cost⟩ := offer (C i) hn (hz i) (F i) (inside i) hsm
        (g k) (δ/2) (lt_sub_iff_add_lt.mpr ((add_le_add (le_refl target) (half_le_self hd.le)).trans_lt hg)) beta_bound p pp
      let u := (C i).W S
      have u0 e : 0≤u e := (C i).wpos _ _
      have hBS := hBF.trans (inside i S)
      have ub : (∑ e∈B,u e)≤1 := (sum_le_sum_of_subset_of_nonneg hBS (fun e _ _ => u0 e)).trans_eq ((C i).unit _ hs)
      have dne : (F i S).Nonempty := by
        by_contra! hem
        have hb0 : B=∅ := subset_empty.mp (hem ▸ hBF)
        norm_num [hb0,target] at hunit
      have dangerB := (sum_le_sum_of_subset_of_nonneg hBS (fun e _ _ => p0pos e)).trans (safe _ _ dne)
      let raw (j : Fin n) := ∑ e∈B,fprice (C j) (F j) e
      have raw0 j : 0≤raw j := sum_nonneg fun e _ => fp_pos _ _ _
      have damage : (∑ j∈A,raw j)≤D := by
        apply le_trans _ dangerB
        dsimp [raw,danger,p0]; rw [sum_comm]
        apply sum_le_sum; intro e _
        exact (sum_le_sum (fun j _ => fp_le (C j) (F j) (inside j) e)).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun j _ _ => item_pos (C j) e))
      -- A last bundle has no later conflicts.
      rcases A.eq_empty_or_nonempty with rfl|hne
      · refine ⟨fun _ => B,?_,?_⟩
        · intro j hj; simp at hj; subst j
          refine ⟨S,hs,hBF,?_⟩
          have hh := (C i).minor S hs B hBS
          nlinarith [mul_le_mul_of_nonneg_right ((by norm_num [a,target] : a≤target).trans hunit) (hz i).le]
        · simp
      have hkn : k+1≤n := by have := card_pos.mpr hne; omega
      have gp' := dom (k+1) hkn
      change target+δ < g' at gp'
      let r := rate (g k) δ n
      have step : g'=(1-r)*g k := gamma_step _ _ _ _ hk
      have r0 : 0≤r := (rate_pos hn (by linarith : target<g k-δ)).le
      have up' : g'≤1 := (show g'≤g k by rw [step]; nlinarith [mul_nonneg r0 gp.le]).trans upper
      choose G sub non cap smaller overlaps using fun j => support_loss (C j) (F j) (inside j) u u0 B ub c η hc he param
      let b' := β G
      have raw_price : (∑ j∈A,weight j*raw j) = price p B := by
        rw [p_sum]; dsimp [p,raw]; rw [sum_comm]; simp [mul_sum]
      have total_price : (∑ j∈A,weight j*b j) = price p univ := by
        rw [p_sum]; dsimp [p,b,β]; rw [sum_comm]; simp [← mul_sum,fp_total]
      have total_non : 0≤price p univ := by rw [p_sum]; exact sum_nonneg (fun e _ => pp _)
      have drift : (1+δ/4)*(∑ j∈A,weight j*(b j-b' j)) ≤ r*∑ j∈A,weight j*b j := by
        have hle := sum_le_sum (s:=A) (fun j _ => mul_le_mul_of_nonneg_left (smaller j) (Real.exp_nonneg (-t*b j/g')))
        change (∑ j∈A,weight j*(b j-b' j)) ≤ ∑ j∈A,weight j*raw j at hle
        rw [raw_price] at hle
        rw [total_price]
        calc _ ≤ (1+δ/4)*(rate (g k) (δ/2) n*price p univ) :=
                mul_le_mul_of_nonneg_left (hle.trans cost) (by positivity)
             _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (rate_slack hn hd (by linarith) upper) total_non
      have exbound (j) : Real.exp (-t*b' j/g')-Real.exp (-t*b j/g k) ≤
          (t/g')*weight j*((1+δ/4)*(b j-b' j)-r*b j) :=
        mgf_step ht hc hd hd1 gp (by linarith) step tc (non j) (cap j)
      have sumdiff := sum_le_sum (s:=A) (fun j _ => exbound j)
      have eqsum : (∑ j∈A,(t/g')*weight j*((1+δ/4)*(b j-b' j)-r*b j)) =
          (t/g')*((1+δ/4)*(∑ j∈A,weight j*(b j-b' j))-r*∑ j∈A,weight j*b j) := by
        simp only [mul_sub,mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
      rw [sum_sub_distrib,eqsum] at sumdiff
      have nextinv : goal (k+1) A G := by
        change (∑ j∈A,Real.exp (-t*b' j/g')) ≤ _
        have decr := mul_nonpos_of_nonneg_of_nonpos (div_nonneg ht.le (by linarith only [gp',hd,show (0:ℝ)<target by norm_num [target]] : 0≤g')) (sub_nonpos.mpr drift)
        apply le_trans (by linarith only [sumdiff,decr] : _ ≤ ∑ j∈A,Real.exp (-t*b j/g k))
        apply le_trans _ inv
        exact sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun j _ _ => Real.exp_nonneg _)
      obtain ⟨Q,hQ,sep⟩ := ih (k+1) (by omega) (by omega) up' G (fun j T => (sub j T).trans (inside j T))
        (fun j T h => safe j T (h.mono (sub j T))) nextinv
      let used := A.biUnion Q
      have lost : (∑ e∈used∩B,u e) ≤ target-a := by
        have key (T : Finset (Fin m)) : (∑ e∈T,if e∈B then u e else 0)=∑ e∈T∩B,u e := by
          rw [← sum_filter,filter_mem_eq_inter]
        have split_sum := sum_biUnion (s:=A) (t:=Q) (f:=fun e => if e∈B then u e else 0) (fun j hj l hl h => sep _ hj _ hl h)
        simp_rw [key] at split_sum
        change (∑ e∈A.biUnion Q ∩ B,u e) ≤ _
        rw [split_sum]
        have each (j) (hj : j∈A) : (∑ e∈Q j∩B,u e) ≤ η*raw j/c := by
          obtain ⟨T,_,st,_⟩ := hQ j hj
          exact (sum_le_sum_of_subset_of_nonneg (inter_subset_inter_right st) (fun e _ _ => u0 e)).trans (overlaps j T)
        apply (sum_le_sum each).trans
        rw [← sum_div,← mul_sum]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left damage he.le) hc.le).trans allow
      let H (j : Fin n) := if j=i then B \ used else Q j
      refine ⟨H,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hA
        · refine ⟨S,hs,by simpa only [H,if_pos rfl] using (sdiff_subset.trans hBF : B \ used ⊆ F j S),?_⟩
          have eq := sum_inter_add_sum_sdiff B used u
          rw [inter_comm] at eq
          change target ≤ ∑ e∈B,u e at hunit
          have lb : a≤∑ e∈B \ used,u e := by linarith
          have hh := (C j).minor S hs (B \ used) (sdiff_subset.trans hBS)
          simpa [H,mul_comm] using (mul_le_mul_of_nonneg_right lb (hz j).le).trans (by simpa [mul_comm,u] using hh)
        · obtain ⟨T,live,bsub,val⟩ := hQ j hA
          have hji : j≠i := fun h => hi (h ▸ hA)
          exact ⟨T,live,by simpa [H,hji] using bsub.trans (sub j T),by simpa [H,hji] using val⟩
      · intro j hj l hl hne'
        by_cases eji : j=i <;> by_cases eli : l=i
        · exact (hne' (eji.trans eli.symm)).elim
        · simp only [H,if_pos eji,if_neg eli]
          exact disjoint_left.mpr fun e h he => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨l,(mem_insert.mp hl).resolve_left eli,he⟩)
        · simp only [H,if_neg eji,if_pos eli]
          exact disjoint_left.mpr fun e he h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨j,(mem_insert.mp hj).resolve_left eji,he⟩)
        · simp only [H,if_neg eji,if_neg eli]
          exact sep j ((mem_insert.mp hj).resolve_left eji) l ((mem_insert.mp hl).resolve_left eli) hne'
  let F (i : Fin n) (S : Finset (Fin m)) := if D<danger S then (∅ : Finset (Fin m)) else S
  have init i : 1-δ ≤ β F i := by
    have mean := expected_price p0 p0pos (C i).w _ (C i).load
    rw [ptot,one_div_mul_cancel hn'.ne'] at mean
    have each S : (C i).w S ≤ (C i).w S*(∑ e∈F i S,(C i).W S e)+(C i).w S*danger S/D := by
      rcases ((C i).pos S).eq_or_lt with h0|hs
      · simp [← h0]
      · by_cases h : D<danger S
        · simp only [F,if_pos h,sum_empty,mul_zero,zero_add]
          exact (le_div_iff₀ hD).mpr (mul_le_mul_of_nonneg_left h.le hs.le)
        · simp only [F,if_neg h,(C i).unit S hs,mul_one]
          linarith [div_nonneg (mul_nonneg hs.le (sum_nonneg (s:=S) (fun e _ => p0pos e))) hD.le]
    have bb := sum_le_sum (s:=univ) (fun S _ => each S)
    rw [(C i).total,sum_add_distrib,← sum_div] at bb
    change 1≤β F i+(∑ S,(C i).w S*danger S)/D at bb
    have hh : (∑ S,(C i).w S*danger S)/D ≤ δ := (div_le_iff₀ hD).mpr (by simpa [mul_comm] using mean.trans initD)
    linarith
  have gp1 : 0<1-δ := by linarith
  have start : goal 1 univ F := by
    apply (sum_le_sum (g:=fun _ => Real.exp (-t)) ?_).trans_eq (by simp)
    intro i _
    apply Real.exp_le_exp.mpr
    change -t*β F i/(1-δ) ≤ _
    apply (div_le_iff₀ gp1).mpr
    nlinarith [mul_le_mul_of_nonneg_left (init i) ht.le]
  obtain ⟨Q,hQ,sep⟩ := run univ 1 le_rfl (by simp) (by dsimp [g,gammaF]; linarith) F
    (fun i S => by dsimp [F]; split <;> first | exact empty_subset _ | rfl)
    (fun i S h => by by_contra! bad; simp [F,bad] at h) start
  refine ⟨Q,fun i => ?_,fun i j => sep i (mem_univ _) j (mem_univ _)⟩
  obtain ⟨S,hs,h,hh⟩ := hQ i (mem_univ _)
  have sub : F i S ⊆ S := by dsimp [F]; split <;> first | exact empty_subset _ | rfl
  exact ⟨h.trans (sub.trans ((C i).inside _ hs)),hh⟩
theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (m : ℕ), n ≤ m → ∀ (v : Fin n → Finset (Fin m) → ℝ),
    (∀ i, DSICHardRev.IsXOS (v i)) → ∀ M : Finset (Fin n × Fin m), IsMaximalMatching (fun (i : Fin n) (e : Fin m) => (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i {e}) M →
      (M.card : ℝ) ≤ (1-ε)*n → ∃ P : Fin m → Fin n, ∀ i, (2751/10000 : ℝ) * AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i (AnyPriceShare.Bidding.allocBundle P i) := by
  classical
  obtain ⟨δ,hd,hd1,dom⟩ := perturbed
  obtain ⟨K,hK,pick⟩ := params δ hd
  obtain ⟨N,hN⟩ := exists_nat_ge ((K:ℝ)/ε)
  refine ⟨max 1 N,?_⟩
  intro n hn m hnm v hv M hM hs
  let z (i : Fin n) := anyPriceDual (1/(n:ℝ)) (v i) univ
  let E (i : Fin n) (e : Fin m) := a*z i ≤ v i {e}
  change IsMaximalMatching E M at hM
  let U := M.image Prod.fst
  let R := M.image Prod.snd
  let J := univ \ U
  let W := univ \ R
  let k := J.card
  have cu : U.card=M.card := card_image_of_injOn (fun x hx y hy => hM.1.2.1 x hx y hy)
  have cr : R.card=M.card := card_image_of_injOn (fun x hx y hy => hM.1.2.2 x hx y hy)
  have ck : k=n-M.card := by simp [k,J,card_sdiff_of_subset (subset_univ U),cu]
  have lm : M.card≤n := cu ▸ (by simpa using card_le_univ U)
  have hk' : K≤k := by
    have le : (K:ℝ) ≤ (n:ℝ)*ε := (div_le_iff₀ hε).mp (hN.trans (by exact_mod_cast (show N≤n by omega)))
    have kk : (k:ℝ)=(n:ℝ)-M.card := by rw [ck,Nat.cast_sub lm]
    exact_mod_cast (show (K:ℝ)≤k by linarith)
  have hk : 0<k := by omega
  have hn' : 0<n := by omega
  have hW : W.Nonempty := card_pos.mp (by
    dsimp [W]; rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,cr]; omega)
  have noedge (i : J) (e : Fin m) (he : e∈W) : v i.val {e} < a*z i.val := by
    apply lt_of_not_ge
    intro h
    rcases hM.2 i.val e h with hu|hr
    · exact (mem_sdiff.mp i.property).2 (mem_image.mpr hu)
    · exact (mem_sdiff.mp he).2 (mem_image.mpr hr)
  have pos (i : J) : 0<z i.val := by
    obtain ⟨e,he⟩ := hW
    have non := (xmono (hv i.val)).1 (empty_subset {e})
    rw [(xmono (hv i.val)).2] at non
    exact pos_of_mul_pos_right (non.trans_lt (noedge i e he)) (by norm_num [a])
  let idx : J ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe J)
  let val (i : Fin k) := v (idx.symm i).val
  let goal (i : Fin k) := z (idx.symm i).val
  let C (i : Fin k) : Cert k W (val i) (goal i) :=
    condition_cert (certificate _ (hv _) _ (pos (idx.symm i)) rfl) R hn' hk (by omega)
  obtain ⟨t,c,η,D,ht,hc,he,hD,logn,tc,param,initD,allow⟩ := pick k hk'
  obtain ⟨Q,valid,apart⟩ := small_allocation hk W val goal (fun i => pos (idx.symm i)) C
    (fun i => noedge (idx.symm i)) δ t c η D hd hd1 ht hc he hD logn tc param initD allow (dom k hk)
  let Bj (i : Fin n) := if h : i∈J then Q (idx ⟨i,h⟩) else ∅
  have perf : IsPerfectMatchingBetween E U R M := ⟨hM.1,fun p hp => ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩,
    fun _ h => mem_image.mp h,fun _ h => mem_image.mp h⟩
  have memJ {i} (h : i∉U) : i∈J := mem_sdiff.mpr ⟨mem_univ _,h⟩
  apply finish_matching hn' v (fun i => (xmono (hv i)).1) (fun i => a*z i) U R M perf Bj
  · intro i hi
    simp only [Bj,dif_pos (memJ hi)]
    exact disjoint_left.mpr fun e he h => (mem_sdiff.mp ((valid _).1 h)).2 he
  · intro i hi j hj hne
    simp only [Bj,dif_pos (memJ hi),dif_pos (memJ hj)]
    apply apart
    intro hh
    exact hne (congrArg Subtype.val (idx.injective hh))
  · intro i hi
    simpa only [Bj,dif_pos (memJ hi),goal,val,Equiv.symm_apply_apply] using (valid (idx ⟨i,memJ hi⟩)).2
