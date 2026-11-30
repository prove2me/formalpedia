-- Prove2me | solution 1 for coordinatewise_dominance_and_sparse_near_optimal_mixtures
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:39:51.553142+00:00
-- url     : https://prove2.me/submissions/75922931-383a-4739-b096-853c3a1d3c4b

import Definitions.hex_41.hex_8e.Def_B66S0204
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators ENNReal
open Set MeasureTheory ProbabilityTheory

namespace S0204

private theorem weightPositive {n : ℕ} {p : Fin n→ℝ} (hp : isMixture p) : ∃ i, 0<p i := by
  by_contra! h
  have a : ∀ i, p i=0 := fun i => le_antisymm (h i) (hp.1 i)
  have hsum := hp.2
  simp [a] at hsum

private theorem weightedMix {m n : ℕ} (cost : retainedCosts m n) (p : Fin n→ℝ) (w : Fin m→ℝ) :
    weighted w (mixtureCost cost p)=∑ i,p i*weighted w (cost i) := by
  unfold weighted mixtureCost
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

private theorem expectedHasTop {n : ℕ} {p : Fin n→ℝ} (hp : isMixture p) (x : Fin n→ℝ) :
    ∃ i, (∑ j,p j*x j) ≤ x i := by
  classical
  by_contra! hn
  obtain ⟨j,hj⟩ := weightPositive hp
  let z := ∑ i,p i*x i
  have h := Finset.sum_lt_sum (s:=Finset.univ) (f:=fun i => p i*x i) (g:=fun i => p i*z)
    (fun i _ => mul_le_mul_of_nonneg_left (hn i).le (hp.1 i))
    ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (hn j) hj⟩
  rw [←Finset.sum_mul,hp.2,one_mul] at h
  exact (lt_irrefl z) h

private noncomputable def mixMap {m n : ℕ} (cost : retainedCosts m n) :
    (Fin n→ℝ) →ₗ[ℝ] (Fin m→ℝ) where
  toFun := mixtureCost cost
  map_add' p q := by
    funext j
    simp [mixtureCost,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a p := by
    funext j
    simp [mixtureCost,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

private theorem exactIff {m n : ℕ} (cost : retainedCosts m n) (x : Fin m→ℝ) :
    lossless cost x ↔ ∃ p, dominates cost p x := by
  constructor
  · intro h
    classical
    let C := mixMap cost '' stdSimplex ℝ (Fin n)
    let D : Set (Fin m→ℝ) := {y | ∀ j, x j≤y j}
    have convexC : Convex ℝ C := (convex_stdSimplex ℝ (Fin n)).linear_image (mixMap cost)
    have compC : IsCompact C := (isCompact_stdSimplex ℝ (Fin n)).image (by
      apply continuous_pi
      intro j
      change Continuous (fun p : Fin n→ℝ => ∑ i, p i*cost i j)
      exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const))
    have convexD : Convex ℝ D := by
      intro u hu v hv a b ha hb hab j
      change x j≤a*u j+b*v j
      calc
        x j = a*x j+b*x j := by rw [←add_mul,hab,one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hu j) ha) (mul_le_mul_of_nonneg_left (hv j) hb)
    have closedD : IsClosed D := by
      have E : D=⋂ j : Fin m, {y : Fin m→ℝ | x j≤y j} := by ext y; simp [D]
      rw [E]
      exact isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))
    by_contra! hn
    have disj : Disjoint C D := Set.disjoint_left.mpr (by
      rintro y ⟨p,hp,rfl⟩ hy
      exact hn p ⟨hp,hy⟩)
    obtain ⟨f,u,v,hu,uv,hv⟩ := geometric_hahn_banach_compact_closed convexC compC convexD closedD disj
    let e : Fin m→Fin m→ℝ := fun j => Pi.single j 1
    let w : Fin m→ℝ := fun j => f (e j)
    have w0 (j : Fin m) : 0≤w j := by
      by_contra! hn
      let t := (f x-v+1)/(-w j)
      have hfx := hv x (fun _ => le_rfl)
      have t0 : 0≤t := div_nonneg (by linarith) (neg_nonneg.mpr hn.le)
      have mem : x+t • e j∈D := by
        intro i
        change x i≤x i+t*e j i
        exact le_add_of_nonneg_right (mul_nonneg t0 (by by_cases hi : i=j <;> simp [e,Pi.single_apply,hi]))
      have H := hv _ mem
      have Te : t*(-w j)=f x-v+1 := div_mul_cancel₀ _ (neg_ne_zero.mpr hn.ne)
      have F : f (x+t • e j)=f x+t*w j := by simp [w,smul_eq_mul]
      rw [F] at H
      nlinarith
    have eval (y : Fin m→ℝ) : f y=weighted w y := by
      have B : (∑ j, y j • e j)=y := by
        funext i
        simp [e,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      calc
        f y = f (∑ j, y j • e j) := congrArg f B.symm
        _ = _ := by
          simp only [map_sum,map_smul,smul_eq_mul,weighted,w]
          apply Finset.sum_congr rfl; intros; ring
    obtain ⟨i,hi⟩ := h w w0
    have mc : cost i ∈ C := by
      refine ⟨fun j => if j=i then 1 else 0,?_ ,?_⟩
      · refine ⟨fun j => ?_,by simp⟩
        change 0≤(if j=i then (1:ℝ) else 0)
        split <;> positivity
      · funext j
        change (∑ k, (if k=i then (1:ℝ) else 0)*cost k j)=_
        simp [ite_mul]
    have a := hu _ mc
    have b := hv x (fun _ => le_rfl)
    rw [←eval,←eval] at hi
    linarith
  · rintro ⟨p,hp,hx⟩ w hw
    have h : weighted w x≤weighted w (mixtureCost cost p) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hx j) (hw j))
    rw [weightedMix] at h
    obtain ⟨i,hi⟩ := expectedHasTop hp (fun j => weighted w (cost j))
    exact ⟨i,h.trans hi⟩

private theorem reduceOnce {m n : ℕ} (hm : 0<m) (cost : retainedCosts m n) {p : Fin n→ℝ}
    (hp : isMixture p) (big : m<(support p).card) :
    ∃ q, isMixture q ∧ (support q).card<(support p).card ∧
      ∀ j, mixtureCost cost p j≤mixtureCost cost q j := by
  classical
  let z : Fin m := ⟨0,hm⟩
  let s := support p
  let v (i : s) (j : Fin m) := if j=z then (1:ℝ) else cost i j
  have dep : ¬LinearIndependent ℝ v := by
    intro independent
    have b := independent.fintype_card_le_finrank
    simpa [s] using (not_le_of_gt big (by simpa using b))
  obtain ⟨h,h0,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  have zeroSum (j : Fin m) : (∑ k : s,h k*v k j)=0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun h0 j
  have hs : (∑ k : s,h k)=0 := by simpa [v] using zeroSum z
  have hc (j : Fin m) (hj : j≠z) : (∑ k : s,h k*cost k j)=0 := by simpa [v,hj] using zeroSum j
  let last := ∑ k : s,h k*cost k z
  let d : s→ℝ := if 0≤last then h else fun k => -h k
  have ds : (∑ k : s,d k)=0 := by
    by_cases H : 0≤last
    · have E : d=h := if_pos H
      rw [E,hs]
    · have E : d=(fun k => -h k) := if_neg H
      rw [E,Finset.sum_neg_distrib,hs,neg_zero]
  have dg (j : Fin m) : 0≤∑ k : s,d k*cost k j := by
    by_cases H : 0≤last
    · have E : d=h := if_pos H
      rw [E]
      by_cases e : j=z
      · subst j; exact H
      · rw [hc _ e]
    · have E : d=(fun k => -h k) := if_neg H
      rw [E]
      simp only [neg_mul,Finset.sum_neg_distrib]
      by_cases e : j=z
      · subst j; exact neg_nonneg.mpr (le_of_not_ge H)
      · rw [hc _ e,neg_zero]
  have nz : d i≠0 := by by_cases H : 0≤last <;> simp [d,H,hi]
  have dn : ∃ k : s, d k<0 := by
    by_contra! hn
    have E := Finset.sum_lt_sum (s:=Finset.univ) (f:=fun _ : s => (0:ℝ)) (g:=d)
      (fun k _ => hn k) ⟨i,Finset.mem_univ i,lt_of_le_of_ne (hn i) nz.symm⟩
    simp only [Finset.sum_const_zero,ds,lt_self_iff_false] at E
  obtain ⟨a,ha,haMin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun k : s => d k<0) (fun k => p k/(-d k))
    (by obtain ⟨j,hj⟩ := dn; exact ⟨j,by simp [hj]⟩)
  let rate := p a / (-d a)
  have an : d a<0 := (Finset.mem_filter.mp ha).2
  have pp (k : s) : 0<p k := (Finset.mem_filter.mp k.property).2
  have rr : 0≤rate := div_nonneg (pp a).le (neg_nonneg.mpr an.le)
  let q (k : Fin n) := if H : k∈s then p k+rate*d ⟨k,H⟩ else 0
  have q0 (k : Fin n) : 0≤q k := by
    by_cases H : k∈s
    · simp only [q,dif_pos H]
      by_cases D : 0≤d ⟨k,H⟩
      · exact add_nonneg (hp.1 k) (mul_nonneg rr D)
      · have dl : 0< -d ⟨k,H⟩ := by linarith
        have hd := (le_div_iff₀ dl).mp (haMin ⟨k,H⟩ (by simp [lt_of_not_ge D]))
        change rate*(-d ⟨k,H⟩)≤p k at hd
        linarith
    · simp [q,H]
  have qa : q a=0 := by
    simp only [q,dif_pos a.property,rate]
    have H := div_mul_cancel₀ (p a) (neg_ne_zero.mpr an.ne)
    linarith
  have qzero (k : Fin n) (hk : k∉s) : q k=0 := by simp [q,hk]
  have pzero (k : Fin n) (hk : k∉s) : p k=0 := by
    apply le_antisymm _ (hp.1 k)
    exact le_of_not_gt (by simpa [s,support] using hk)
  have expand (f : Fin n→ℝ) (g : Fin n→ℝ) (hz : ∀ k, k∉s → f k=0) :
      (∑ k,f k*g k)=∑ k : s,f k*g k := by
    rw [Finset.sum_coe_sort s (fun k : Fin n => f k*g k)]
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    rw [hz k hk,zero_mul]
  have update (f : Fin n→ℝ) :
      (∑ k,q k*f k)=(∑ k,p k*f k)+rate*(∑ k : s,d k*f k) := by
    rw [expand q f qzero,expand p f pzero,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [q,dif_pos k.property]
    ring
  have qsum : (∑ k,q k)=1 := by simpa only [mul_one,hp.2,ds,mul_zero,add_zero] using update (fun _ => 1)
  refine ⟨q,⟨q0,qsum⟩,?_,fun j => ?_⟩
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro k hk
      by_contra he
      have hh : 0<q k := (Finset.mem_filter.mp hk).2
      rw [qzero k he] at hh
      exact (lt_irrefl 0) hh
    · intro e
      have hh : (a:Fin n)∈support q := e ▸ a.property
      exact (lt_irrefl 0) (qa ▸ (Finset.mem_filter.mp hh).2)
  · unfold mixtureCost
    rw [update]
    exact le_add_of_nonneg_right (mul_nonneg rr (dg j))

private theorem exactSparse {m n : ℕ} (hm : 0<m) (cost : retainedCosts m n) (p : Fin n→ℝ)
    (hp : isMixture p) :
    ∃ q, isMixture q ∧ (support q).card≤m ∧ ∀ j,mixtureCost cost p j≤mixtureCost cost q j := by
  generalize H : (support p).card=s
  induction s using Nat.strong_induction_on generalizing p with
  | h s ih =>
    by_cases ok : s≤m
    · exact ⟨p,hp,H.trans_le ok,fun _ => le_rfl⟩
    · obtain ⟨q,hq,hcard,better⟩ := reduceOnce hm cost hp (by omega)
      obtain ⟨z,hz,zcard,hbetter⟩ := ih (support q).card (by omega) q hq rfl
      exact ⟨z,hz,zcard,fun j => (better j).trans (hbetter j)⟩

private theorem boundedMGF {n : ℕ} {p x : Fin n→ℝ} (hp : isMixture p)
    (hx : ∀ i,0≤x i ∧ x i≤1) (t : ℝ) (ht : 0<t) :
    (∑ i,p i*Real.exp (t*((∑ j,p j*x j)-x i)))≤Real.exp (t^2/8) := by
  classical
  letI : MeasurableSpace (Fin n) := ⊤
  letI : MeasurableSingletonClass (Fin n) := ⟨by intro; trivial⟩
  let μ : Measure (Fin n) := ∑ i, ENNReal.ofReal (p i) • Measure.dirac i
  have whole : μ Set.univ=1 := by
    simp only [μ,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i),hp.2,ENNReal.ofReal_one]
  letI : IsProbabilityMeasure μ := ⟨whole⟩
  have μpoint (i : Fin n) : μ {i}=ENNReal.ofReal (p i) := by
    simp [μ,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply,Set.indicator_apply,mul_ite]
  have expect (g : Fin n→ℝ) : (∫ i, g i ∂μ)=∑ i,p i*g i := by
    rw [integral_fintype Integrable.of_finite]
    simp [measureReal_def,μpoint,ENNReal.toReal_ofReal (hp.1 _),smul_eq_mul]
  let z := ∑ i,p i*x i
  let X : Fin n→ℝ := fun i => z-x i
  have mean : (∫ i, X i ∂μ)=0 := by
    rw [expect]
    simp only [X,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hp.2,one_mul,z,sub_self]
  have H := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero
    (μ:=μ) (X:=X) (a:=z-1) (b:=z) Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall (fun i => ⟨by dsimp [X]; linarith [(hx i).2],
      by dsimp [X]; linarith [(hx i).1]⟩)) mean ht
  rw [ProbabilityTheory.mgf,expect] at H
  have E : z-(z-1)=1 := by ring
  convert H using 1
  simp only [E,nnnorm_one,NNReal.coe_one]
  congr 1
  ring

private noncomputable def accumulated {m n : ℕ} (cost : retainedCosts m n) (ref : Fin n→ℝ)
    (t : ℝ) (k : ℕ) (u : Fin n→ℝ) : ℝ :=
  ∑ j, Real.exp (t*((k:ℝ)*mixtureCost cost ref j-mixtureCost cost u j))

private theorem selections {m n : ℕ} (cost : retainedCosts m n) (p : Fin n→ℝ) (hp : isMixture p)
    (hcost : ∀ i j,0≤cost i j ∧ cost i j≤1) (t : ℝ) (ht : 0<t) :
    ∀ k : ℕ, ∃ u : Fin n→ℝ, (∀ i,0≤u i) ∧ (∑ i,u i)=(k:ℝ) ∧ (support u).card≤k ∧
      accumulated cost p t k u ≤ (m:ℝ)*Real.exp ((k:ℝ)*t^2/8) := by
  classical
  intro k
  induction k with
  | zero => refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_,?_⟩ <;> simp [support,accumulated,mixtureCost]
  | succ k ih =>
    obtain ⟨u,u0,us,uc,U⟩ := ih
    let v (j : Fin m) := Real.exp (t*((k:ℝ)*mixtureCost cost p j-mixtureCost cost u j))
    let bonus (i : Fin n) (j : Fin m) := Real.exp (t*(mixtureCost cost p j-cost i j))
    let score (i : Fin n) := ∑ j, v j*bonus i j
    have bound : (∑ i,p i*score i)≤accumulated cost p t k u*Real.exp (t^2/8) := by
      calc
        _ = ∑ j,v j*(∑ i,p i*bonus i j) := by
          simp only [score,Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intros; ring
        _ ≤ ∑ j,v j*Real.exp (t^2/8) := Finset.sum_le_sum (fun j _ =>
          mul_le_mul_of_nonneg_left (boundedMGF hp (fun i => hcost i j) t ht) (Real.exp_pos _).le)
        _ = _ := by rw [←Finset.sum_mul]; rfl
    obtain ⟨i,hi⟩ := expectedHasTop hp (fun i => -score i)
    have low : score i ≤ accumulated cost p t k u*Real.exp (t^2/8) := by
      apply le_trans _ bound
      simpa only [mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff] using hi
    let u' (j : Fin n) := u j+if j=i then 1 else 0
    refine ⟨u',fun j => add_nonneg (u0 j) (by split <;> positivity),?_,?_,?_⟩
    · simp [u',Finset.sum_add_distrib,us,Nat.cast_add,Nat.cast_one]
    · have h : support u'⊆insert i (support u) := by
        intro j hj
        by_cases e : j=i
        · simp [e]
        · have jpos : 0<u j := by simpa [support,u',e] using hj
          exact Finset.mem_insert_of_mem (by simp [support,jpos])
      exact (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ uc))
    · have step : accumulated cost p t (k+1) u'=score i := by
        unfold accumulated score
        apply Finset.sum_congr rfl
        intro j _
        have sh : mixtureCost cost u' j=mixtureCost cost u j+cost i j := by
          simp [mixtureCost,u',add_mul,Finset.sum_add_distrib,ite_mul]
        rw [sh]
        unfold v bonus
        rw [←Real.exp_add]
        push_cast
        congr 1
        ring
      rw [step]
      calc
        _ ≤ _ := low
        _ ≤ ((m:ℝ)*Real.exp ((k:ℝ)*t^2/8))*Real.exp (t^2/8) :=
          mul_le_mul_of_nonneg_right U (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc,←Real.exp_add]; push_cast; congr 2; ring

private theorem approximate {m n : ℕ} (hm : 0<m) (cost : retainedCosts m n) (p : Fin n→ℝ)
    (hp : isMixture p) (hcost : ∀ i j,0≤cost i j ∧ cost i j≤1)
    (ε : ℝ) (hε : 0<ε) :
    ∃ q, isMixture q ∧ (support q).card≤sampleBudget m ε ∧
      ∀ j, mixtureCost cost p j-ε≤mixtureCost cost q j := by
  let k := sampleBudget m ε
  let t := 4*ε
  have kplus : 0<k := by unfold k sampleBudget; omega
  have k0 : 0<(k:ℝ) := by exact_mod_cast kplus
  have m1 : (1:ℝ)≤m := by exact_mod_cast hm
  have m0 : 0<(m:ℝ) := by linarith
  have t0 : 0<t := by dsimp [t]; positivity
  have K : Real.log m < (k:ℝ)*(2*ε^2) := by
    apply (div_lt_iff₀ (by positivity : 0<2*ε^2)).mp
    have E := Nat.lt_floor_add_one (Real.log m/(2*ε^2))
    simpa [k,sampleBudget,Nat.cast_add,Nat.cast_one] using E
  obtain ⟨u,u0,us,uc,U⟩ := selections cost p hp hcost t t0 k
  let q (i : Fin n) := u i/(k:ℝ)
  refine ⟨q,⟨fun i => div_nonneg (u0 i) k0.le,?_⟩,?_,?_⟩
  · simp [q,div_eq_mul_inv,←Finset.sum_mul,us,k0.ne']
  · have e : support q=support u := by
      ext i
      simp [support,q,div_pos_iff_of_pos_right k0]
    rw [e]
    exact uc
  · intro j
    have ej : mixtureCost cost q j=mixtureCost cost u j/(k:ℝ) := by
      unfold mixtureCost
      rw [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl; intros
      unfold q
      ring
    rw [ej]
    by_contra! E
    have lt := (div_lt_iff₀ k0).mp E
    have bump : Real.log m+(k:ℝ)*t^2/8 < t*((k:ℝ)*mixtureCost cost p j-mixtureCost cost u j) := by
      have A : (k:ℝ)*ε < (k:ℝ)*mixtureCost cost p j-mixtureCost cost u j := by linarith
      have B := mul_lt_mul_of_pos_left A t0
      have C : Real.log m+(k:ℝ)*t^2/8 < t*((k:ℝ)*ε) := by dsimp [t]; linarith [K]
      exact C.trans B
    have term : Real.exp (t*((k:ℝ)*mixtureCost cost p j-mixtureCost cost u j)) ≤
        accumulated cost p t k u := by
      unfold accumulated
      exact Finset.single_le_sum (f:=fun c => Real.exp (t*((k:ℝ)*mixtureCost cost p c-mixtureCost cost u c)))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
    have impossible := ((Real.exp_lt_exp.mpr bump).trans_le term).trans_le U
    rw [Real.exp_add,Real.exp_log m0] at impossible
    exact (lt_irrefl _) impossible

end S0204

open S0204

theorem solution (m n : ℕ) (hm : 0<m) (cost : retainedCosts m n) (deleted : Fin m→ℝ) :
    (lossless cost deleted ↔ ∃ p, dominates cost p deleted ∧ (support p).card≤m) ∧
    (∀ (p : Fin n→ℝ), isMixture p → (∀ i j,0≤cost i j ∧ cost i j≤1) →
      ∀ ε : ℝ, 0<ε → ∃ q, isMixture q ∧ (support q).card≤min m (sampleBudget m ε) ∧
        ∀ j,mixtureCost cost p j-ε≤mixtureCost cost q j) := by
  refine ⟨?_,?_⟩
  · rw [exactIff]
    constructor
    · rintro ⟨p,hp,pdom⟩
      obtain ⟨q,hq,b,g⟩ := exactSparse hm cost p hp
      exact ⟨q,⟨hq,fun j => (pdom j).trans (g j)⟩,b⟩
    · rintro ⟨p,hp,_⟩
      exact ⟨p,hp⟩
  · intro p hp hc ε hε
    by_cases H : m≤sampleBudget m ε
    · obtain ⟨q,hq,b,g⟩ := exactSparse hm cost p hp
      refine ⟨q,hq,by simpa [min_eq_left H] using b,fun j => ?_⟩
      exact (sub_le_self _ hε.le).trans (g j)
    · obtain ⟨q,hq,b,g⟩ := approximate hm cost p hp hc ε hε
      exact ⟨q,hq,by simpa [min_eq_right (le_of_lt (lt_of_not_ge H))] using b,g⟩
