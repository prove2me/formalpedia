-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P63.nonvanishingDefect
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T09:36:06.634384+00:00
-- url     : https://prove2.me/submissions/cf4af843-b43f-4966-b522-cc638f1c712a

import Definitions.hex_25.hex_7e.Def_QAlgorithms_Papers_Independent_Information100_P63
noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

open Filter MeasureTheory

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P63

attribute [local instance] Classical.propDecidable Classical.decEq

open Real Finset
namespace TestBound
set_option maxHeartbeats 1000000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
open Matrix
variable {X : Mat I}

lemma sorted (hX : IsDensityMatrix X) : Antitone (eigen X) := by
  have he : eigen X = hX.1.isHermitian.eigenvalues₀ := by
    funext j; simp [eigen,ascEigenvalues,hX.1.isHermitian]
  rw [he]
  exact hX.1.isHermitian.eigenvalues₀_antitone

lemma eqeig (hX : IsDensityMatrix X) (i : I) :
    eigen X ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
      Fin (Fintype.card I) ≃ I).symm i) = hX.1.isHermitian.eigenvalues i := by
  simp [eigen,ascEigenvalues,hX.1.isHermitian,Matrix.IsHermitian.eigenvalues]

lemma state (hX : IsDensityMatrix X) : (∀ i, 0 ≤ eigen X i) ∧ ∑ i, eigen X i = 1 := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
      Fin (Fintype.card I) ≃ I).symm
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [show eigen X (e i) = _ from eqeig hX i]
    exact hX.1.eigenvalues_nonneg _
  · rw [← e.sum_comp (eigen X)]
    have h := hX.2
    rw [hX.1.isHermitian.trace_eq_sum_eigenvalues] at h
    simp_rw [show ∀ i, eigen X (e i) = _ from eqeig hX]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    exact h

variable {Y : Mat I}
variable {W : Mat I} {b : ℝ}

def heavy (Y : Mat I) (a : ℝ) : ℝ :=
  ∑ i, if a ≤ eigen Y i then eigen Y i else 0

lemma powers (hW : IsDensityMatrix W) (hY : IsDensityMatrix Y)
    (hp : ∀ i, 0 < eigen Y i) (hb : 0 < b)
    (cap : ∀ i, eigen W i ≤ b)
    (he : log b ≤ ∑ i, eigen Y i * log (eigen Y i)) (q : ℝ) (hq : 1 ≤ q) :
    schatten q W ≤ schatten q Y := by
  obtain ⟨hw,ws⟩ := state hW
  obtain ⟨hy,ys⟩ := state hY
  have hq' : 0 ≤ q-1 := by linarith
  apply Real.rpow_le_rpow (sum_nonneg fun i _ => rpow_nonneg (hw i) _) _ (by positivity)
  calc
    _ ≤ ∑ i, eigen W i * b ^ (q - 1) := by
      refine sum_le_sum fun i _ => ?_
      by_cases z : eigen W i = 0
      · rw [z,zero_rpow (by linarith : q ≠ 0),zero_mul]
      have e := mul_le_mul_of_nonneg_left (rpow_le_rpow (hw i) (cap i) hq') (hw i)
      rwa [rpow_sub_one z,mul_div_cancel₀ _ z] at e
    _ = exp (log b * (q-1)) := by rw [← sum_mul,ws,one_mul,rpow_def_of_pos hb]
    _ ≤ exp (∑ i, eigen Y i * (log (eigen Y i) * (q-1))) := by
      simp only [← mul_assoc,← sum_mul]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right he hq')
    _ ≤ ∑ i, eigen Y i * exp (log (eigen Y i) * (q-1)) := by
      exact convexOn_exp.map_sum_le (t:=univ) (fun i _ => hy i) ys
        (fun i _ => show log (eigen Y i) * (q-1) ∈ Set.univ from trivial)
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [← rpow_def_of_pos (hp i),rpow_sub_one (hp i).ne',mul_div_cancel₀ _ (hp i).ne']

lemma top [Nonempty I] (hY : IsDensityMatrix Y)
    (hp : ∀ i, 0 < eigen Y i) (hb : 0 < b)
    (cap : ∀ i, eigen W i ≤ b)
    (he : log b ≤ ∑ i, eigen Y i * log (eigen Y i)) :
    schattenInfinity W ≤ schattenInfinity Y := by
  obtain ⟨hy,ys⟩ := state hY
  let j : Fin (Fintype.card I) := ⟨0,Fintype.card_pos⟩
  have g : b ≤ eigen Y j := by
    apply (Real.log_le_log_iff hb (hp j)).mp
    calc
      _ ≤ _ := he
      _ ≤ ∑ i, eigen Y i * log (eigen Y j) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (log_le_log (hp i) ?_) (hy i)
        exact sorted hY (Fin.le_def.mpr (Nat.zero_le _))
      _ = _ := by rw [← sum_mul,ys,one_mul]
  exact csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨i,rfl⟩
    exact (cap i).trans (g.trans (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self j))))

lemma upper (hW : IsDensityMatrix W) (hY : IsDensityMatrix Y)
    (cap : ∀ i, eigen W i ≤ b) :
    defect W Y ≤ 1 - heavy Y b := by
  have hy := (state hY).1
  have hmass : heavy Y b ≤ 1 := by
    rw [← (state hY).2]
    refine sum_le_sum fun i _ => ?_
    split <;> simp [hy]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  by_cases g : ∀ i : Fin (Fintype.card I), i.val < k.val → b ≤ eigen Y i
  · apply le_trans _ (sub_nonneg.mpr hmass)
    apply sub_nonpos.mpr
    refine sum_le_sum fun i _ => ?_
    split
    · exact (cap i).trans (g i ‹_›)
    · exact le_rfl
  · push Not at g
    obtain ⟨j,hj,h⟩ := g
    apply sub_le_sub
    · rw [← (state hW).2]
      refine sum_le_sum fun i _ => ?_
      split
      · exact le_rfl
      · exact (state hW).1 i
    · refine sum_le_sum fun i _ => ?_
      split_ifs with a c
      · exact le_rfl
      · exact False.elim (h.not_ge ((sorted hY (Fin.le_def.mpr (by omega : j.val ≤ i.val))).trans' a))
      · exact hy i
      · exact le_rfl

lemma lower (hY : IsDensityMatrix Y) (k : Fin (Fintype.card I)) {a ε : ℝ}
    (ha : 0 ≤ a) (hw : 1 - ε ≤ lorenz W k.val) :
    1 - ε - (heavy Y a + k.val * a) ≤ defect W Y := by
  have hu : ∑ i : Fin (Fintype.card I), (if i.val < k.val then a else 0) = k.val * a := by
    simp_rw [← Fin.lt_def]
    rw [← sum_filter, show univ.filter (fun i => i < k) = Iio k by ext; simp]
    simp [Fin.card_Iio]
  have g : lorenz Y k.val ≤ heavy Y a + k.val * a := by
    rw [← hu,heavy,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h := (state hY).1 i
    split_ifs <;> linarith
  let f := fun j : Fin (Fintype.card I + 1) => lorenz W j.val - lorenz Y j.val
  exact (sub_le_sub hw g).trans (le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self k.castSucc))

def diagState (I : Type) [Fintype I] [DecidableEq I] (v : Fin (Fintype.card I) → ℝ) : Mat I :=
  diagonal fun i => (v (Fintype.equivFin I i) : ℂ)

lemma diagSpec (v : Fin (Fintype.card I) → ℝ) (hv : Antitone v)
    (h : (diagState I v).IsHermitian) : eigen (diagState I v) = v := by
  have he : eigen (diagState I v) = h.eigenvalues₀ := by
    funext j; simp [eigen,ascEigenvalues,h]
  rw [he,← List.ofFn_inj,← h.sort_roots_charpoly_eq_eigenvalues₀]
  have g : (diagState I v).charpoly.roots =
      Multiset.map (fun i => (v i:ℂ)) Finset.univ.val := by
    rw [diagState,charpoly_diagonal,← (Fintype.equivFin I).symm.prod_comp,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  rw [g]
  simp_rw [Fin.univ_val_map,Multiset.map_coe,List.map_ofFn,Function.comp_def,
    show ∀ x : ℝ, RCLike.re (x:ℂ) = x from fun x => rfl,Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hv.sortedGE_ofFn

lemma witness (k : Fin (Fintype.card I)) (hk : 0 < k.val) (ε : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) :
    ∃ W : Mat I, IsDensityMatrix W ∧ W.PosDef ∧
      (∀ i, eigen W i ≤ (k.val:ℝ)⁻¹) ∧ 1 - ε ≤ lorenz W k.val := by
  let D := Fintype.card I
  have h : (0:ℝ) < k.val := by exact_mod_cast hk
  have hD : (k.val:ℝ) < D := by exact_mod_cast k.isLt
  have dp : (0:ℝ) < D := h.trans hD
  let u := (1-ε)/k.val
  let v := ε/D
  let w := fun i : Fin (Fintype.card I) => (if i < k then u else 0) + v
  have up : 0 < u := div_pos (by linarith) h
  have vp : 0 < v := div_pos hε dp
  have hp (i) : 0 < w i := by unfold w; split <;> linarith
  have ha : Antitone w := by
    intro i j hij
    unfold w
    split_ifs <;> first | linarith | order
  have hw : (diagState I w).PosDef :=
    PosDef.diagonal fun i => Complex.zero_lt_real.mpr (hp _)
  have e := diagSpec w ha hw.isHermitian
  have sm : (∑ i : Fin D, if i < k then u else 0) = 1-ε := by
    rw [← sum_filter,show univ.filter (fun i => i < k) = Iio k by ext; simp]
    simp [Fin.card_Iio,u]
    exact mul_div_cancel₀ _ h.ne'
  refine ⟨diagState I w,⟨hw.posSemidef,?_⟩,hw,?_,?_⟩
  · rw [diagState,trace_diagonal,← Complex.ofReal_sum,(Fintype.equivFin I).sum_comp]
    unfold w
    rw [sum_add_distrib,sm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change ((1-ε + D*v:ℝ):ℂ) = 1
    unfold v
    rw [mul_div_cancel₀ _ dp.ne',sub_add_cancel,Complex.ofReal_one]
  · rw [e]
    intro i
    have a : v ≤ ε/k.val := div_le_div_of_nonneg_left hε.le h hD.le
    have b : u + ε/k.val = (k.val:ℝ)⁻¹ := by unfold u; field_simp; ring
    unfold w; split <;> linarith
  · rw [lorenz,e,← sm]
    refine sum_le_sum fun i _ => ?_
    simp only [w,← Fin.lt_def]
    split <;> linarith

theorem flatApproximation [Nonempty I] (hY : IsDensityMatrix Y)
    (hp : ∀ i, 0 < eigen Y i) (k : Fin (Fintype.card I)) (hk : 0 < k.val)
    (he : log (k.val:ℝ)⁻¹ ≤ ∑ i, eigen Y i * log (eigen Y i))
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ W : Mat I, IsDensityMatrix W ∧ W.PosDef ∧
      (∀ q : ℝ, 1 ≤ q → schatten q W ≤ schatten q Y) ∧
      schattenInfinity W ≤ schattenInfinity Y ∧
      (∀ a : ℝ, 0 ≤ a → 1 - ε - (heavy Y a + k.val * a) ≤ defect W Y) ∧
      defect W Y ≤ 1 - heavy Y (k.val:ℝ)⁻¹ := by
  obtain ⟨W,hW,hpW,cap,pref⟩ := witness k hk ε hε hε'
  have hb : 0 < (k.val:ℝ)⁻¹ := by positivity
  exact ⟨W,hW,hpW,powers hW hY hp hb cap he,top hY hp hb cap he,
    fun _ ha => lower hY k ha pref,upper hW hY cap⟩

end TestBound

namespace TestBound
open Finset Real
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {Y : Mat I}
def center (Y : Mat I) := exp (∑ i, eigen Y i * log (eigen Y i))

lemma tune (hY : IsDensityMatrix Y) (hp : ∀ i, 0 < eigen Y i)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (light : heavy Y ((1/8) * center Y) < 3/4) :
    ∃ W : Mat I, IsDensityMatrix W ∧ W.PosDef ∧
      (∀ q : ℝ, 1 ≤ q → schatten q W ≤ schatten q Y) ∧
      schattenInfinity W ≤ schattenInfinity Y ∧
      (∀ c : ℝ, 0 < c → 1 - ε - (heavy Y (c * center Y) + 2*c) ≤ defect W Y) ∧
      defect W Y ≤ 1 - heavy Y (center Y) := by
  let b := center Y
  have bp : 0 < b := exp_pos _
  have hs := (state hY).2
  have hb : b ≤ 1 := by
    apply exp_le_one_iff.mpr
    refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i).le (log_nonpos (hp i).le ?_)
    exact (single_le_sum (s:=univ) (f:=eigen Y) (fun j _ => (hp j).le) (mem_univ i)).trans hs.le
  let K := ⌈b⁻¹⌉₊
  have hk : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have ku : (K:ℝ) * b ≤ 2 := by
    have q := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ b⁻¹)).le bp.le
    rw [add_mul,inv_mul_cancel₀ bp.ne',one_mul] at q
    exact q.trans (by linarith)
  have kd : K < Fintype.card I := by
    by_contra! g
    have h : ∑ i, eigen Y i ≤ heavy Y ((1/8)*b) + ∑ _i : Fin (Fintype.card I), (1/8)*b := by
      rw [heavy,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      split <;> linarith
    rw [hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have q := (mul_le_mul_of_nonneg_right (by exact_mod_cast g : (Fintype.card I:ℝ) ≤ K) bp.le).trans ku
    change heavy Y (1/8*b) < 3/4 at light
    linarith
  have kb : (K:ℝ)⁻¹ ≤ b := by
    simpa using one_div_le_one_div_of_le (by positivity : 0 < b⁻¹) (Nat.le_ceil b⁻¹)
  have he := log_le_log (by positivity) kb
  unfold b center at he
  rw [log_exp] at he
  obtain ⟨W,hW,hP,hq,ht,lo,hi⟩ := flatApproximation hY hp ⟨K,kd⟩ hk he ε hε hε'
  refine ⟨W,hW,hP,hq,ht,?_,hi.trans (sub_le_sub_left ?_ _)⟩
  · intro c hc
    apply le_trans _ (lo (c*b) (mul_pos hc bp).le)
    refine sub_le_sub_left (add_le_add le_rfl ?_) _
    change (K:ℝ)*(c*b) ≤ 2*c
    rw [mul_left_comm,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ku hc.le
  · refine sum_le_sum fun i _ => ?_
    split_ifs with a z
    · exact le_rfl
    · exact False.elim (z (kb.trans a))
    · exact (hp i).le
    · exact le_rfl

theorem fromMassLimit {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (hY : ∀ n, IsDensityMatrix (reference d n p))
    (hp : ∀ n i, 0 < eigen (reference d n p) i)
    (clt : ∀ c : ℝ, 0 < c → Tendsto
      (fun n => heavy (reference d n p) (c * center (reference d n p))) atTop (nhds (1/2))) :
    ∃ W : (n : ℕ) → Mat (Fin n → Fin d),
      (∀ n, IsDensityMatrix (W n)) ∧
      (∃ n0 : ℕ, ∀ n ≥ n0, (W n).PosDef ∧
        (∀ q : ℝ, 1 ≤ q → schatten q (W n) ≤ schatten q (reference d n p)) ∧
        schattenInfinity (W n) ≤ schattenInfinity (reference d n p)) ∧
      Tendsto (fun n => defect (W n) (reference d n p)) atTop (nhds (1/2)) := by
  let _ : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let Y := fun n => reference d n p
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  have he : Tendsto ε atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let P := fun n => ε n < 1 ∧ heavy (Y n) ((1/8)*center (Y n)) < 3/4
  have ev : ∀ᶠ n in atTop, P n :=
    (he.eventually (gt_mem_nhds zero_lt_one)).and
      ((clt (1/8) (by norm_num)).eventually (gt_mem_nhds (by norm_num)))
  have ex (n : ℕ) : ∃ W : Mat (Fin n → Fin d), IsDensityMatrix W ∧
      (P n → W.PosDef ∧ (∀ q : ℝ, 1 ≤ q → schatten q W ≤ schatten q (Y n)) ∧
      schattenInfinity W ≤ schattenInfinity (Y n) ∧
      (∀ c : ℝ, 0 < c → 1 - ε n - (heavy (Y n) (c * center (Y n)) + 2*c) ≤ defect W (Y n)) ∧
      defect W (Y n) ≤ 1 - heavy (Y n) (center (Y n))) := by
    by_cases h : P n
    · obtain ⟨W,hw,g⟩ := tune (hY n) (hp n) (ε n) (by unfold ε; positivity) h.1 h.2
      exact ⟨W,hw,fun _ => g⟩
    · exact ⟨Y n,hY n,fun e => False.elim (h e)⟩
  choose W hW h using ex
  obtain ⟨n0,hn⟩ := eventually_atTop.1 ev
  refine ⟨W,hW,⟨n0,fun n g => ?_⟩,tendsto_order.2 ⟨?_,?_⟩⟩
  · obtain ⟨a,b,c,_⟩ := h n (hn n g)
    exact ⟨a,b,c⟩
  · intro b hb
    let c := (1/2-b)/4
    have hc : 0 < c := by unfold c; linarith
    have lim : Tendsto (fun n => 1 - ε n - (heavy (Y n) (c * center (Y n)) + 2*c))
        atTop (nhds (1-0-(1/2+2*c))) :=
      (tendsto_const_nhds.sub he).sub ((clt c hc).add tendsto_const_nhds)
    filter_upwards [ev,lim.eventually (lt_mem_nhds (show b < 1-0-(1/2+2*c) by unfold c; linarith))]
      with n hn' g
    exact lt_of_lt_of_le g ((h n hn').2.2.2.1 c hc)
  · intro b hb
    have lim : Tendsto (fun n => 1 - heavy (Y n) (center (Y n))) atTop (nhds (1-1/2)) := by
      simpa only [one_mul,Y] using (tendsto_const_nhds (x:=(1:ℝ))).sub (clt 1 zero_lt_one)
    filter_upwards [ev,lim.eventually (gt_mem_nhds (show 1-1/2 < b by linarith))] with n hn' g
    exact lt_of_le_of_lt (h n hn').2.2.2.2 g
end TestBound
open Matrix
namespace Depol
variable {d n : ℕ} {p : ℝ}
set_option maxHeartbeats 1200000

lemma params (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    0 < beta d p ∧ 0 ≤ beta d p + (1-p)*d ∧ 0 < alpha d p := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by linarith
  have h2 : (0:ℝ) < (d:ℝ)^2 - 1 := by nlinarith
  have b := (le_div_iff₀ h2).mp hm
  have hc : 0 ≤ beta d p + (1-p)*d := by
    unfold beta
    field_simp
    nlinarith
  refine ⟨div_pos hp hd',hc,?_⟩
  unfold alpha
  field_simp
  nlinarith [mul_pos hp (show (0:ℝ) < (d:ℝ)-1 by linarith)]

def wt (d : ℕ) (p : ℝ) (j : Fin d) := if j.val = 0 then alpha d p else beta d p
def base (d : ℕ) (p : ℝ) : Mat (Fin d) := diagonal fun j => (wt d p j : ℂ)

lemma baseState (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    IsDensityMatrix (base d p) := by
  obtain ⟨hb,_,ha⟩ := params hd hp hm
  have hd' : 0 < d := by omega
  have _ : NeZero d := ⟨hd'.ne'⟩
  refine ⟨PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr ?_),?_⟩
  · unfold wt; split <;> positivity
  have e (j : Fin d) : wt d p j = beta d p + if j = 0 then 1-p else 0 := by
    by_cases hj : j = 0
    · subst j; simp [wt,alpha,beta]; ring
    · have h : j.val ≠ 0 := fun e => hj (Fin.ext e)
      simp [wt,h,hj]
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  simp [base,trace,e,Finset.sum_add_distrib,beta, apply_ite Complex.ofReal]
  field_simp
  ring

end Depol
open Finset Real
namespace ProductScore
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
def weight (p : I → ℝ) (w : Fin n → I) := ∏ i, p (w i)

variable {p : I → ℝ}
omit [DecidableEq I] in
lemma mass (hp : ∑ i, p i = 1) (n : ℕ) : ∑ w : Fin n → I, weight p w = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin n) i => p i)]
  simp [hp]

end ProductScore
open ProductScore Depol TestBound
namespace Half
variable {I : Type} [Fintype I] [DecidableEq I] {Y : Mat I}

omit [Fintype I] in
lemma tensorDiag (n : ℕ) (p : I → ℝ) :
    tensorPower n (diagonal fun i => (p i:ℂ)) =
      diagonal (fun w : Fin n → I => (weight p w:ℂ)) := by
  ext i j
  simp only [tensorPower,diagonal_apply,prod_ite_zero, mem_univ,forall_true_left,
    weight,Complex.ofReal_prod,funext_iff]

lemma spectrumSum (h : Y.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (eigen Y i) = ∑ i, g (h.eigenvalues i) := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
      Fin (Fintype.card I) ≃ I).symm
  rw [← e.sum_comp (fun i => g (eigen Y i))]
  simp [e,eigen,ascEigenvalues,h,IsHermitian.eigenvalues]


def likelihood (p : I → ℝ) (n : ℕ) (c : ℝ) :=
  let w := fun i : Fin n → I => weight p i
  let b := exp (∑ i, w i * log (w i))
  ∑ i, if c * b ≤ w i then w i else 0

def IIDHalf : Prop := ∀ (d : ℕ) (p : Fin d → ℝ), (∀ i, 0 < p i) → (∑ i, p i = 1) →
  (∃ i j, p i ≠ p j) → ∀ c : ℝ, 0 < c →
  Tendsto (fun n => likelihood p n c) atTop (nhds (1/2))

lemma product (p : I → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (n : ℕ) :
    let X := tensorPower n (diagonal fun i => (p i:ℂ))
    IsDensityMatrix X ∧ (∀ i, 0 < eigen X i) ∧
      ∀ c, heavy X (c * center X) = likelihood p n c := by
  dsimp only
  rw [tensorDiag]
  let w := fun i : Fin n → I => weight p i
  let D := diagonal (fun i => (w i:ℂ))
  have hd : D.PosDef := PosDef.diagonal fun i => Complex.zero_lt_real.mpr
    (prod_pos fun j _ => hp _)
  have a : IsDensityMatrix D := by
    refine ⟨hd.posSemidef,?_⟩
    rw [show D = diagonal (fun i => (weight p i:ℂ)) from rfl,trace_diagonal,
      ← Complex.ofReal_sum,mass hs,Complex.ofReal_one]
  have e (g : ℝ → ℝ) : ∑ i, g (eigen D i) = ∑ i, g (w i) := by
    rw [spectrumSum a.1.isHermitian]
    have h : D.charpoly.roots = Multiset.map (fun i => (w i:ℂ)) Finset.univ.val := by
      unfold D
      rw [charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    have z := congrArg (fun m : Multiset ℂ => (m.map fun c => g c.re).sum)
      (a.1.isHermitian.roots_charpoly_eq_eigenvalues.symm.trans h)
    simp only [Multiset.map_map,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re] at z
    exact z
  refine ⟨a,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := (Fintype.equivOfCardEq
      (Fintype.card_fin (Fintype.card (Fin n → I))) : Fin (Fintype.card (Fin n → I)) ≃ (Fin n → I)).symm.surjective i
    rw [eqeig a]
    exact hd.eigenvalues_pos _
  · intro c
    have g : center D = exp (∑ i, w i * log (w i)) := congrArg exp (e fun x => x * log x)
    change heavy D (c * center D) = _
    rw [g]
    exact e (fun x => if c * exp (∑ i, w i * log (w i)) ≤ x then x else 0)

theorem reduction (clt : IIDHalf) (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp : 0 < p) (hpmax : p ≤ pMax d) (hpone : p ≠ 1) :
    ∃ W : (n : ℕ) → Mat (Fin n → Fin d),
      (∀ n, IsDensityMatrix (W n)) ∧
      (∃ n0 : ℕ, ∀ n ≥ n0, (W n).PosDef ∧
        (∀ q : ℝ, 1 ≤ q → schatten q (W n) ≤ schatten q (reference d n p)) ∧
        schattenInfinity (W n) ≤ schattenInfinity (reference d n p)) ∧
      Tendsto (fun n => defect (W n) (reference d n p)) atTop (nhds (1/2)) := by
  have h (i : Fin d) : 0 < wt d p i := by
    obtain ⟨a,_,b⟩ := params hd hp hpmax
    unfold wt; split <;> assumption
  have s : ∑ i, wt d p i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    simpa only [base,trace_diagonal] using (baseState hd hp hpmax).2
  have g : ∃ i j, wt d p i ≠ wt d p j := by
    refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,?_⟩
    simp [wt,alpha,beta]
    intro he
    apply hpone
    linarith
  have r := product _ h s
  apply fromMassLimit hd p (fun n => (r n).1) (fun n => (r n).2.1)
  intro c hc
  have eq (n) : heavy (reference d n p) (c * center (reference d n p)) =
      likelihood (wt d p) n c := (r n).2.2 c
  simp_rw [eq]
  exact clt d _ h s g c hc
end Half
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped ENNReal NNReal Topology ProbabilityTheory
open ProductScore
namespace Half
lemma noAtom {v : ℝ≥0} (hv : v ≠ 0) : gaussianReal 0 v {0} = 0 :=
  gaussianReal_absolutelyContinuous 0 hv (by simp)

lemma symHalf {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ici (0:ℝ)) = 1/2 := by
  let G := gaussianReal 0 v
  have e : G.map (fun x => -x) = G := by simp [G,gaussianReal_map_neg]
  have g : G.real (Set.Ici 0) = G.real (Set.Iic 0) := by
    conv_lhs => rw [← e]
    rw [Measure.real_def,Measure.map_apply (by fun_prop) measurableSet_Ici,Measure.real_def]
    congr 1
    congr 1
    ext x
    simp
  have h : G.real (Set.Iio 0) = G.real (Set.Iic 0) :=
    measureReal_congr (Iio_ae_eq_Iic' (noAtom hv))
  have a := measureReal_compl (μ := G) (measurableSet_Iio (a := (0:ℝ)))
  rw [Set.compl_Iio] at a
  change G.real (Set.Ici 0) = _
  simp only [probReal_univ] at a
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
def centered (P : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℝ) (n : ℕ) (ω : Ω) :=
  (√(n:ℝ))⁻¹ * ((∑ k ∈ range n, X k ω) - n * ∫ x, X 0 x ∂P) + (√(n:ℝ))⁻¹ * (-log c)

lemma cltHalf (X : ℕ → Ω → ℝ) (hX : MemLp (X 0) 2 P) (hi : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hv : Var[X 0; P] ≠ 0) (c : ℝ) :
    Tendsto (fun n => P.real {ω | 0 ≤ centered P X c n ω}) atTop (𝓝 (1/2)) := by
  let v := Var[X 0; P].toNNReal
  let G := gaussianReal 0 v
  have vp : v ≠ 0 := by
    have h : 0 < Var[X 0; P] := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hv)
    exact (Real.toNNReal_pos.mpr h).ne'
  have cl := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (show HasLaw id (gaussianReal 0 Var[X 0; P].toNNReal) G from HasLaw.id) hX hi hid
  let Y := fun (n : ℕ) (_ : Ω) => (√(n:ℝ))⁻¹ * (-log c)
  have lim : TendstoInMeasure P Y atTop (fun _ => (0:ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    refine ae_of_all _ fun ω => ?_
    simpa [Y] using ((Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop.mul_const (-log c))
  have g : TendstoInDistribution (centered P X c) atTop id (fun _ => P) G := by
    have q := cl.add_of_tendstoInMeasure_const lim (fun _ => aemeasurable_const)
    simp only [add_zero] at q
    exact q
  have m := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (E := Set.Ici (0:ℝ)) g.tendsto (by
      change (G.map id) (frontier (Set.Ici (0:ℝ))) = 0
      rw [Measure.map_id,frontier_Ici]
      exact noAtom vp)
  change Tendsto (fun n => P.map (centered P X c n) (Set.Ici 0))
    atTop (𝓝 (G.map id (Set.Ici 0))) at m
  rw [Measure.map_id] at m
  have eq (n : ℕ) : P.map (centered P X c n) (Set.Ici 0) =
      P {ω | 0 ≤ centered P X c n ω} :=
    Measure.map_apply_of_aemeasurable (g.forall_aemeasurable n) measurableSet_Ici
  simp_rw [eq] at m
  rw [← symHalf vp]
  exact (ENNReal.tendsto_toReal (measure_ne_top G _)).comp m

lemma finiteLp {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : A → ℝ) : MemLp f 2 μ := by
  apply MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ j, ‖f j‖)
  exact ae_of_all _ fun i => single_le_sum (f:=fun j => ‖f j‖) (fun j _ => norm_nonneg _) (mem_univ i)

variable {d : ℕ} {p : Fin d → ℝ} {μ : Measure (Fin d)}
  [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure P] in
lemma sumLaw (hp : ∀ i, 0 < p i) (hμ : ∀ i, μ {i} = ENNReal.ofReal (p i))
    (Z : ℕ → Ω → Fin d) (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P)
    (n : ℕ) (f : (Fin n → Fin d) → ℝ) :
    (∫ ω, f (fun i => Z i.val ω) ∂P) = ∑ x, weight p x * f x := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have joint : HasLaw (fun ω (i : Fin n) => Z i.val ω) ν P :=
    (hi.precomp (Fin.val_injective (n:=n))).hasLaw_pi (μ := fun _ => μ) (fun i => hl i.val)
  have g := finiteLp ν f
  refine (joint.integral_comp g.aestronglyMeasurable).trans ?_
  rw [integral_fintype (g.integrable (by norm_num))]
  refine sum_congr rfl fun x _ => ?_
  simp only [smul_eq_mul,Measure.real_def,ν,Measure.pi_singleton,ENNReal.toReal_prod,hμ,
    ENNReal.toReal_ofReal (hp _).le,weight]

omit [MeasurableSpace Ω] in
lemma score (hp : ∀ i, 0 < p i) (n : ℕ) (Z : ℕ → Ω → Fin d) (ω : Ω) :
    log (weight p (fun i : Fin n => Z i.val ω)) =
      ∑ k ∈ range n, log (p (Z k ω)) := by
  rw [weight,log_prod (fun i _ => (hp _).ne')]
  exact Fin.sum_univ_eq_sum_range (fun k => log (p (Z k ω))) n

lemma productHalf (hp : ∀ i, 0 < p i) (hμ : ∀ i, μ {i} = ENNReal.ofReal (p i))
    (hne : ∃ i j, p i ≠ p j)
    (Z : ℕ → Ω → Fin d) (mz : ∀ i, Measurable (Z i)) (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P)
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n => likelihood p n c) atTop (𝓝 (1/2)) := by
  let f := fun i => log (p i)
  let X := fun k => f ∘ Z k
  have hf : Measurable f := measurable_of_finite _
  have hg := finiteLp μ f
  have idf (k) : IdentDistrib (X k) f P μ :=
    ((hl k).identDistrib HasLaw.id).comp hf
  have ident (k) : IdentDistrib (X k) (X 0) P P :=
    (idf k).trans (idf 0).symm
  have hind : iIndepFun X P := hi.comp (fun _ => f) (fun _ => hf)
  have hx (k) : MemLp (X k) 2 P := (idf k).symm.memLp_snd hg
  have hv : Var[X 0; P] ≠ 0 := by
    rw [(idf 0).variance_eq]
    intro he
    have a := ae_iff_of_countable.mp (ae_eq_integral_of_variance_eq_zero hg he)
    have g (i) := a i (by rw [hμ]; exact (ENNReal.ofReal_pos.mpr (hp i)).ne')
    obtain ⟨i,j,hij⟩ := hne
    exact hij (Real.log_injOn_pos (hp i) (hp j) ((g i).trans (g j).symm))
  have mean (n : ℕ) :
      (∑ x : Fin n → Fin d, weight p x * log (weight p x)) = n * ∫ ω, X 0 ω ∂P := by
    rw [← sumLaw hp hμ Z hl hi n (fun x => log (weight p x))]
    simp_rw [score hp]
    change (∫ ω, ∑ k ∈ range n, X k ω ∂P) = _
    rw [integral_finsetSum _ (fun k _ => (hx k).integrable (by norm_num))]
    simp_rw [fun k => (ident k).integral_eq]
    simp
  refine (cltHalf X (hx 0) hind ident hv c).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let b := exp ((n:ℝ) * ∫ ω, X 0 ω ∂P)
  let A := {ω | 0 ≤ centered P X c n ω}
  have eq (ω) : ω ∈ A ↔ c*b ≤ weight p (fun i : Fin n => Z i.val ω) := by
    have h : 0 < weight p (fun i : Fin n => Z i.val ω) := prod_pos fun _ _ => hp _
    rw [← log_le_log_iff (mul_pos hc (exp_pos _)) h, log_mul hc.ne' (exp_pos _).ne',
      score hp]
    rw [log_exp]
    change 0 ≤ (√(n:ℝ))⁻¹ * ((∑ k ∈ range n, X k ω) - n * ∫ x, X 0 x ∂P) +
      (√(n:ℝ))⁻¹ * (-log c) ↔ _ ≤ ∑ k ∈ range n, X k ω
    rw [← mul_add, mul_nonneg_iff_of_pos_left (by positivity : 0 < (√(n:ℝ))⁻¹)]
    rw [← sub_eq_add_neg,sub_nonneg,le_sub_iff_add_le]
  have ma : MeasurableSet A := by
    have mx : ∀ i, Measurable (X i) := by
      intro i
      exact hf.comp (mz i)
    unfold A centered
    exact measurableSet_le measurable_const (by fun_prop)
  have g : A.indicator (1 : Ω → ℝ) =
      fun ω => if c*b ≤ weight p (fun i : Fin n => Z i.val ω) then (1:ℝ) else 0 := by
    funext ω
    simp only [Set.indicator,eq,Pi.one_apply]
  change P.real A = _
  rw [← integral_indicator_one ma,g,sumLaw hp hμ Z hl hi n (fun x => if c*b ≤ weight p x then 1 else 0)]
  simp only [likelihood,mean,mul_ite,mul_one,mul_zero,b]

theorem iid : IIDHalf := by
  intro d p hp hs hne c hc
  have sm : ∑ i, ENNReal.ofReal (p i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hp i).le),hs,ENNReal.ofReal_one]
  let q := PMF.ofFintype (fun i => ENNReal.ofReal (p i)) sm
  let μ := q.toMeasure
  have hμ (i) : μ {i} = ENNReal.ofReal (p i) := q.toMeasure_apply_singleton i (measurableSet_singleton i)
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let Z := fun (k : ℕ) (ω : ℕ → Fin d) => ω k
  have mz (i) : Measurable (Z i) := measurable_pi_apply i
  have law (i) : HasLaw (Z i) μ P :=
    ⟨(mz i).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ => μ) i⟩
  have ind : iIndepFun Z P :=
    iIndepFun_infinitePi (P:=fun _ : ℕ => μ) (X:=fun _ x => x) (fun _ => measurable_id)
  exact productHalf hp hμ hne Z mz law ind c hc

end Half

theorem solution (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp : 0 < p) (hpmax : p ≤ pMax d) (hpone : p ≠ 1) :
    ∃ W : (n : ℕ) → Mat (Fin n → Fin d),
      (∀ n, IsDensityMatrix (W n)) ∧
      (∃ n0 : ℕ, ∀ n ≥ n0, (W n).PosDef ∧
        (∀ q : ℝ, 1 ≤ q → schatten q (W n) ≤ schatten q (reference d n p)) ∧
        schattenInfinity (W n) ≤ schattenInfinity (reference d n p)) ∧
      Tendsto (fun n => defect (W n) (reference d n p)) atTop (nhds (1/2)) := by
  exact Half.reduction Half.iid d hd p hp hpmax hpone

end
