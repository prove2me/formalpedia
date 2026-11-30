-- Prove2me | solution 1 for sharp_bernoulli_mixture_crossings
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:43:52.083775+00:00
-- url     : https://prove2.me/submissions/13fbec15-35fc-4721-95a9-e44aa9b40a0b

import Definitions.hex_31.hex_c0.Def_B66S0102

open scoped BigOperators
open Set Filter Topology
noncomputable section

namespace TiltComparison

private def setWeight (k : ℝ→ℕ) (a : ℝ) (v : ℕ) : ℝ→ℕ := fun x => if x=a then v else k x

private theorem weight_sum (T : Finset ℝ) (k : ℝ→ℕ) (a : ℝ) (v : ℕ) (ha : a∉T) :
    (∑ x∈insert a T,setWeight k a v x) = v+∑ x∈T,k x := by
  rw [Finset.sum_insert ha]
  simp only [setWeight,if_pos rfl]
  congr 1
  exact Finset.sum_congr rfl fun x hx => if_neg (fun (e : x=a) => ha (e ▸ hx))

private theorem root_at (f : ℝ→ℝ) (a : ℝ) (fa : AnalyticAt ℝ f a) (k : ℕ)
    (kp : 0<k) (h : (k : ℕ∞)≤analyticOrderAt f a) : f a=0 := by
  by_contra ne
  rw [fa.analyticOrderAt_eq_zero.2 ne] at h
  exact (not_le_of_gt (by exact_mod_cast kp : (0:ℕ∞)<(k:ℕ∞))) h

private theorem order_lost (f : ℝ→ℝ) (a : ℝ) (fa : AnalyticAt ℝ f a) (k : ℕ)
    (kp : 0<k) (ho : (k : ℕ∞)≤analyticOrderAt f a) :
    ((k-1 : ℕ) : ℕ∞) ≤ analyticOrderAt (deriv f) a := by
  have e := fa.analyticOrderAt_deriv_add_one
  rw [root_at f a fa k kp ho] at e
  rw [show (fun x => f x-0) = f from funext (by intro x; simp)] at e
  have D : ((k-1 : ℕ) : ℕ∞)+1 = (k : ℕ∞) := by
    rw [← Nat.cast_one (R:=ℕ∞), ← Nat.cast_add, Nat.sub_add_cancel kp]
  exact (ENat.add_le_add_iff_right (by simp : (1:ℕ∞)≠⊤)).1 (D.symm ▸ ho.trans_eq e.symm)

private theorem root_one (f : ℝ→ℝ) (a : ℝ) (fa : AnalyticAt ℝ f a) (ha : f a=0) :
    (1:ℕ∞)≤analyticOrderAt f a := by
  have Z := (fa.analyticOrderAt_eq_zero).not.mpr (not_not.mpr ha)
  exact Order.one_le_iff_ne_zero.mpr Z

/-- Rolle counts one derivative root between consecutive distinct source roots,
    in addition to the multiplicities remaining at source roots themselves. -/
private theorem transfer (f : ℝ→ℝ) (l : ℝ) (fa : ∀ a, l<a → AnalyticAt ℝ f a)
    (S : Finset ℝ) (k : ℝ→ℕ) (rk : rootWeights f l S k) :
    ∃ T : Finset ℝ,∃ w : ℝ→ℕ,
      (∀ y∈T,l<y ∧ ((w y : ℕ) : ℕ∞)≤analyticOrderAt (deriv f) y ∧
        (∃ a∈S,y≤a) ∧ (∃ a∈S,a≤y)) ∧
      (∑ x∈S,k x)≤(∑ y∈T,w y)+1 := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅,fun _ => 0,by simp,by simp⟩
  | insert a S ordered ih =>
    have an : a∉S := fun h => (lt_irrefl _ (ordered a h))
    have ra := rk a (Finset.mem_insert_self a S)
    have oa := order_lost f a (fa a ra.1) (k a) ra.2.1 ra.2.2
    have small : rootWeights f l S k := fun x hx => rk x (Finset.mem_insert_of_mem hx)
    by_cases e : S=∅
    · subst S
      refine ⟨{a},setWeight k a (k a-1),?_,?_⟩
      · intro y hy
        have Y := Finset.mem_singleton.1 hy
        subst y
        exact ⟨ra.1,by simpa [setWeight] using oa,⟨a,by simp,le_rfl⟩,⟨a,by simp,le_rfl⟩⟩
      · simp [setWeight]
        omega
    · obtain ⟨T,w,tw,count⟩ := ih small
      have NE : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr e
      let m := S.max' NE
      have mem : m∈S := Finset.max'_mem _ _
      have ma : m<a := ordered m mem
      have rm := small m mem
      have cn : ContinuousOn f (Icc m a) := fun y hy => (fa y (rm.1.trans_le hy.1)).continuousAt.continuousWithinAt
      have delta : f m=f a := (root_at _ _ (fa m rm.1) _ rm.2.1 rm.2.2).trans
        (root_at _ _ (fa a ra.1) _ ra.2.1 ra.2.2).symm
      obtain ⟨b,hb,db⟩ := exists_deriv_eq_zero ma cn delta
      have bl : l<b := rm.1.trans hb.1
      have ob := root_one (deriv f) b (fa b bl).deriv db
      have old (y : ℝ) (hy : y∈T) : y≤m := by
        obtain ⟨x,hx,yx⟩ := (tw y hy).2.2.1
        exact yx.trans (Finset.le_max' _ _ hx)
      have bn : b∉T := fun hi => (not_le_of_gt hb.1) (old b hi)
      have an' : a∉insert b T := by
        intro h
        rcases Finset.mem_insert.1 h with h | h
        · exact hb.2.ne' h
        · exact (not_le_of_gt ma) (old a h)
      let ww := setWeight (setWeight w b 1) a (k a-1)
      refine ⟨insert a (insert b T),ww,?_,?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with q | hy
        · subst y
          exact ⟨ra.1,by simpa [ww,setWeight] using oa,⟨a,by simp,le_rfl⟩,⟨a,by simp,le_rfl⟩⟩
        · have ya : y≠a := fun e => an' (e ▸ hy)
          rcases Finset.mem_insert.1 hy with q | hy
          · subst y
            exact ⟨bl,by simpa [ww,setWeight,ya] using ob,⟨a,by simp,hb.2.le⟩,
              ⟨m,Finset.mem_insert_of_mem mem,hb.1.le⟩⟩
          · have yb : y≠b := fun e => bn (e ▸ hy)
            obtain ⟨L,O,⟨x,hx,yx⟩,⟨z,hz,zy⟩⟩ := tw y hy
            exact ⟨L,by simpa [ww,setWeight,ya,yb] using O,
              ⟨x,Finset.mem_insert_of_mem hx,yx⟩,⟨z,Finset.mem_insert_of_mem hz,zy⟩⟩
      · rw [Finset.sum_insert an,weight_sum _ _ _ _ an',weight_sum _ _ _ _ bn]
        omega

private theorem restrict_count {f : ℝ→ℝ} {l : ℝ} {n : ℕ} (bound : rootBound f l n)
    (T : Finset ℝ) (k : ℝ→ℕ) (cert : ∀ y∈T,l<y ∧ ((k y : ℕ) : ℕ∞)≤analyticOrderAt f y) :
    (∑ y∈T,k y)≤n := by
  have hs : rootWeights f l (T.filter fun y => 0<k y) k := by
    intro y hy
    obtain ⟨hm,hp⟩ := Finset.mem_filter.1 hy
    exact ⟨(cert y hm).1,hp,(cert y hm).2⟩
  have sum : (∑ y∈T.filter fun y => 0<k y,k y) = ∑ y∈T,k y := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro y hy hn
    have nna : ¬0<k y := fun p => hn (Finset.mem_filter.2 ⟨hy,p⟩)
    omega
  exact sum ▸ bound _ _ hs

private theorem finite_analytic {ι : Type} (s : Finset ι) (F : ι→ℝ→ℝ) (x : ℝ)
    (fa : ∀ i∈s,AnalyticAt ℝ (F i) x) : AnalyticAt ℝ (fun y => ∑ i∈s,F i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (0:ℝ)) x)
  | @insert a s ha ih =>
    have ah := fa a (Finset.mem_insert_self _ _)
    have bh := ih (fun i hi => fa i (Finset.mem_insert_of_mem hi))
    have E : (fun y => ∑ i∈insert a s,F i y)=(F a)+(fun y => ∑ i∈s,F i y) :=
      funext (fun y => Finset.sum_insert ha)
    rw [E]
    exact ah.add bh

private theorem factor_order {f g h : ℝ→ℝ} {x : ℝ}
    (a : AnalyticAt ℝ g x) (b : AnalyticAt ℝ h x) (gz : g x≠0)
    (e : f=ᶠ[𝓝 x] fun y => g y*h y) : analyticOrderAt f x=analyticOrderAt h x := by
  rw [analyticOrderAt_congr e]
  change analyticOrderAt (g*h) x=_
  rw [analyticOrderAt_mul a b,a.analyticOrderAt_eq_zero.2 gz,zero_add]

private def rational (s : Finset ℝ) (c : ℝ→ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  ∑ i∈s,c i/(x+i)^q

private theorem rational_analytic (s : Finset ℝ) (c : ℝ→ℝ) (q : ℕ)
    (sp : ∀ a∈s,0<a) {x : ℝ} (xp : 0<x) : AnalyticAt ℝ (rational s c q) x := by
  apply finite_analytic
  intro a ha
  have A : AnalyticAt ℝ (fun y : ℝ => y+a) x := by fun_prop
  exact analyticAt_const.div (A.pow q) (pow_ne_zero _ (add_pos xp (sp a ha)).ne')

private def pivot (s : Finset ℝ) (c : ℝ→ℝ) (q : ℕ) (a x : ℝ) : ℝ :=
  c a+∑ i∈s,c i*(x+a)^q/(x+i)^q

private theorem pivot_eq {s : Finset ℝ} {c : ℝ→ℝ} {q : ℕ} {a : ℝ} (an : a∉s)
    (ap : 0<a) {x : ℝ} (xp : 0<x) :
    pivot s c q a x=(x+a)^q*rational (insert a s) c q x := by
  rw [pivot,rational,Finset.sum_insert an,mul_add,Finset.mul_sum]
  have nz : (x+a)^q≠0 := pow_ne_zero _ (add_pos xp ap).ne'
  have e : (x+a)^q*(c a/(x+a)^q)=c a := by field_simp
  rw [e]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [div_eq_mul_inv]
  ring

private theorem piv_analytic (s : Finset ℝ) (c : ℝ→ℝ) (q : ℕ) (a : ℝ)
    (sp : ∀ b∈s,0<b) {x : ℝ} (xp : 0<x) : AnalyticAt ℝ (pivot s c q a) x := by
  have A : AnalyticAt ℝ (fun y : ℝ => y+a) x := by fun_prop
  apply analyticAt_const.add
  apply finite_analytic
  intro b hb
  have B : AnalyticAt ℝ (fun y : ℝ => y+b) x := by fun_prop
  exact (analyticAt_const.mul (A.pow q)).div (B.pow q) (pow_ne_zero _ (add_pos xp (sp b hb)).ne')

private theorem pivot_deriv (s : Finset ℝ) (c : ℝ→ℝ) (q : ℕ) (a : ℝ)
    (qp : 0<q) (ap : 0<a) (sp : ∀ b∈s,0<b) {x : ℝ} (xp : 0<x) :
    deriv (pivot s c q a) x=(x+a)^(q-1)*rational s (fun b => (q:ℝ)*c b*(b-a)) (q+1) x := by
  have term (b : ℝ) (hb : b∈s) :
      HasDerivAt (fun y => c b*(y+a)^q/(y+b)^q)
        ((x+a)^(q-1)*((q:ℝ)*c b*(b-a)/(x+b)^(q+1))) x := by
    have B := (add_pos xp (sp b hb)).ne'
    have A := (add_pos xp ap).ne'
    have U := ((hasDerivAt_id x).add_const a)
    have V := ((hasDerivAt_id x).add_const b)
    have Q := (((U.pow q).const_mul (c b)).div (V.pow q) (pow_ne_zero _ B))
    apply Q.congr_deriv
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero qp.ne'
    simp only [Nat.succ_sub_one,mul_one,id_eq,Pi.pow_apply]
    simp only [pow_succ]
    field_simp [A,B]
    <;> ring
  have D := (HasDerivAt.fun_sum term).const_add (c a)
  unfold pivot rational
  rw [Finset.mul_sum]
  exact D.deriv

private theorem rational_bound (s : Finset ℝ) (c : ℝ→ℝ) (q : ℕ) (qp : 0<q)
    (sp : ∀ a∈s,0<a) (nonzero : ∃ a∈s,c a≠0) : rootBound (rational s c q) 0 (s.card-1) := by
  classical
  induction s using Finset.induction_on generalizing c q with
  | empty => simpa using nonzero
  | @insert a s an ih =>
    intro T k R
    have ap := sp a (Finset.mem_insert_self _ _)
    have ps (b : ℝ) (hb : b∈s) := sp b (Finset.mem_insert_of_mem hb)
    have er (x : ℝ) (xp : 0<x) : analyticOrderAt (pivot s c q a) x =
        analyticOrderAt (rational (insert a s) c q) x := by
      have g : AnalyticAt ℝ (fun y : ℝ => (y+a)^q) x := by fun_prop
      exact factor_order g (rational_analytic _ c q sp xp) (pow_ne_zero _ (add_pos xp ap).ne') (by
        filter_upwards [Ioi_mem_nhds xp] with y hy
        exact pivot_eq an ap hy)
    have rk : rootWeights (pivot s c q a) 0 T k := by
      intro x hx
      obtain ⟨p,kp,h⟩ := R x hx
      exact ⟨p,kp,(er x p).symm ▸ h⟩
    by_cases ex : ∃ b∈s,c b≠0
    · rcases ex with ⟨b,hb,bc⟩
      let cc := fun b => (q:ℝ)*c b*(b-a)
      have qb : (q:ℝ)≠0 := by exact_mod_cast qp.ne'
      have nc : cc b≠0 := mul_ne_zero (mul_ne_zero qb bc) (sub_ne_zero.mpr (fun eq => an (eq ▸ hb)))
      have bound := ih cc (q+1) (by omega) ps ⟨b,hb,nc⟩
      obtain ⟨U,w,H,C⟩ := transfer _ 0 (fun x hx => piv_analytic s c q a ps hx) T k rk
      have du (x : ℝ) (p : 0<x) :
          analyticOrderAt (deriv (pivot s c q a)) x = analyticOrderAt (rational s cc (q+1)) x := by
        have g : AnalyticAt ℝ (fun y : ℝ => (y+a)^(q-1)) x := by fun_prop
        exact factor_order g (rational_analytic _ cc (q+1) ps p) (pow_ne_zero _ (add_pos p ap).ne') (by
          filter_upwards [Ioi_mem_nhds p] with y hy
          exact pivot_deriv s c q a qp ap ps hy)
      have C' := restrict_count bound U w (fun x hx => ⟨(H x hx).1,du x (H x hx).1 ▸ (H x hx).2.1⟩)
      have nn : 0<s.card := Finset.card_pos.mpr ⟨b,hb⟩
      rw [Finset.card_insert_of_notMem an]
      omega
    · push_neg at ex
      obtain ⟨b,bm,bc⟩ := nonzero
      have ba : b=a := (Finset.mem_insert.1 bm).resolve_right (fun h => bc (ex b h))
      have ca : c a≠0 := ba ▸ bc
      have E : T=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro x hx
        obtain ⟨p,kp,h⟩ := rk x hx
        have z := root_at _ x (piv_analytic s c q a ps p) _ kp h
        apply ca
        have E₀ : (∑ j∈s,c j*(x+a)^q/(x+j)^q)=0 := by
          exact Finset.sum_eq_zero (fun j hj => by rw [ex j hj,zero_mul,zero_div])
        rwa [pivot,E₀,add_zero] at z
      simp [E]

private theorem curve_analytic {a x : ℝ} (ap : 0<a) (xp : 0<x) :
    AnalyticAt ℝ (curve a) x := by
  have X : AnalyticAt ℝ (fun y : ℝ => y) x := analyticAt_id
  have Y : AnalyticAt ℝ (fun y : ℝ => y+a) x := by fun_prop
  have Z : AnalyticAt ℝ (fun y : ℝ => (y+a)/(1+a)) x := by
    exact Y.div analyticAt_const (by positivity)
  have a1 : 0<1+a := by linarith
  exact ((X.div Y (add_pos xp ap).ne').mul (analyticAt_log xp)).sub
    (Z.log (div_pos (add_pos xp ap) a1))

private theorem curve_deriv {a x : ℝ} (ap : 0<a) (xp : 0<x) :
    HasDerivAt (curve a) (Real.log x*(a/(x+a)^2)) x := by
  have a1 : 0<1+a := by positivity
  have xa : 0<x+a := add_pos xp ap
  have X := hasDerivAt_id x
  have Y := X.add_const a
  have L := ((Y.div_const (1+a)).log (div_ne_zero xa.ne' a1.ne'))
  have d := ((X.div Y xa.ne').mul (Real.hasDerivAt_log xp.ne')).sub L
  apply d.congr_deriv
  simp only [id_eq,Pi.div_apply]
  field_simp [xa.ne',a1.ne',xp.ne'] <;> ring

private theorem curve_limit {a : ℝ} (ap : 0<a) :
    Tendsto (curve a) atTop (𝓝 (Real.log (1+a))) := by
  have a1 : 0<1+a := by positivity
  have T := (Real.tendsto_pow_log_div_mul_add_atTop 1 a 1 one_ne_zero).const_mul a
  have A : Tendsto (fun x => a* (Real.log x/(x+a))) atTop (𝓝 0) := by
    simpa only [one_pow,pow_one,one_mul,mul_zero] using T
  have B : Tendsto (fun x : ℝ => 1+a/x) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using
      (tendsto_inv_atTop_zero.const_mul a).const_add 1
  have C : Tendsto (fun x : ℝ => Real.log (1+a/x)) atTop (𝓝 0) := by
    have L : Tendsto Real.log (𝓝 1) (𝓝 (Real.log 1)) := Real.continuousAt_log one_ne_zero
    have E : Tendsto (fun x : ℝ => Real.log (1+a/x)) atTop (𝓝 (Real.log 1)) := L.comp B
    rwa [Real.log_one] at E
  have D : Tendsto (fun x => Real.log (1+a)-a*(Real.log x/(x+a))-Real.log (1+a/x))
      atTop (𝓝 (Real.log (1+a))) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := Real.log (1+a))).sub A |>.sub C
  apply D.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
  have xa : 0<x+a := add_pos xp ap
  have d : 0<1+a/x := by positivity
  have eq : x+a=x*(1+a/x) := by field_simp [xp.ne']
  rw [curve,Real.log_div xa.ne' a1.ne']
  have lg : Real.log (x+a)=Real.log x+Real.log (1+a/x) := by
    rw [eq,Real.log_mul xp.ne' d.ne']
  rw [lg]
  field_simp [xa.ne']
  ring

private theorem mixture_analytic (s : Finset ℝ) (c : ℝ→ℝ) (sp : ∀ a∈s,0<a)
    {x : ℝ} (xp : 0<x) : AnalyticAt ℝ (mixture s c) x := by
  apply finite_analytic
  exact fun a ha => analyticAt_const.mul (curve_analytic (sp a ha) xp)

private theorem mixture_deriv (s : Finset ℝ) (c : ℝ→ℝ) (sp : ∀ a∈s,0<a)
    {x : ℝ} (xp : 0<x) : deriv (mixture s c) x=
      Real.log x*rational s (fun a => c a*a) 2 x := by
  have D : HasDerivAt (mixture s c) (∑ a∈s,c a*(Real.log x*(a/(x+a)^2))) x :=
    HasDerivAt.fun_sum (fun a ha => (curve_deriv (sp a ha) xp).const_mul (c a))
  rw [D.deriv,rational,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [div_eq_mul_inv]
  ring

private theorem mixture_limit (s : Finset ℝ) (c : ℝ→ℝ) (sp : ∀ a∈s,0<a) :
    Tendsto (mixture s c) atTop (𝓝 (terminalBudget s c)) :=
  tendsto_finsetSum s (fun a ha => (curve_limit (sp a ha)).const_mul (c a))

private theorem tail_rolle {f : ℝ→ℝ} {a y : ℝ} (ay : a<y) (fa : f a=0)
    (ne : f y≠0) (ct : ContinuousOn f (Ici a)) (lim : Tendsto f atTop (𝓝 0)) :
    ∃ z, a<z ∧ deriv f z=0 := by
  rcases lt_or_gt_of_ne ne with neg | pos
  · have ev := (lim.eventually (eventually_gt_nhds neg)).and (eventually_gt_atTop y)
    obtain ⟨b,fb,yb⟩ := ev.exists
    have hY : y∈Icc a b := ⟨ay.le,yb.le⟩
    obtain ⟨z,hz,W⟩ := isCompact_Icc.exists_isMinOn ⟨y,hY⟩ (ct.mono (fun i hi => hi.1))
    have V := W hY
    have za : a<z := lt_of_le_of_ne hz.1 (by intro e; rw [← e,fa] at V; exact (not_le_of_gt neg) V)
    have zb : z<b := lt_of_le_of_ne hz.2 (by intro e; rw [e] at V; exact (not_le_of_gt fb) V)
    exact ⟨z,za,(W.isLocalMin (Icc_mem_nhds za zb)).deriv_eq_zero⟩
  · have ev := (lim.eventually (eventually_lt_nhds pos)).and (eventually_gt_atTop y)
    obtain ⟨b,fb,yb⟩ := ev.exists
    have hY : y∈Icc a b := ⟨ay.le,yb.le⟩
    obtain ⟨z,hz,W⟩ := isCompact_Icc.exists_isMaxOn ⟨y,hY⟩ (ct.mono (fun i hi => hi.1))
    have V := W hY
    have za : a<z := lt_of_le_of_ne hz.1 (by intro e; rw [← e,fa] at V; exact (not_le_of_gt pos) V)
    have zb : z<b := lt_of_le_of_ne hz.2 (by intro e; rw [e] at V; exact (not_le_of_gt fb) V)
    exact ⟨z,za,(W.isLocalMax (Icc_mem_nhds za zb)).deriv_eq_zero⟩

private theorem curve_bound (s : Finset ℝ) (c : ℝ→ℝ) (sp : ∀ a∈s,0<a)
    (nc : ∃ a∈s,c a≠0) (lim : terminalBudget s c=0) :
    rootBound (mixture s c) 1 (s.card-2) := by
  classical
  let f := mixture s c
  let g := rational s (fun a => c a*a) 2
  have faa (x : ℝ) (xp : 0<x) : AnalyticAt ℝ f x := mixture_analytic s c sp xp
  have dord (x : ℝ) (xp : 1<x) : analyticOrderAt (deriv f) x=analyticOrderAt g x := by
    exact factor_order (analyticAt_log (zero_lt_one.trans xp))
      (rational_analytic _ _ _ sp (zero_lt_one.trans xp)) (Real.log_pos xp).ne' (by
        filter_upwards [Ioi_mem_nhds xp] with y hy
        exact mixture_deriv s c sp (zero_lt_one.trans hy))
  have hh : rootBound g 0 (s.card-1) := by
    obtain ⟨a,ha,ca⟩ := nc
    exact rational_bound _ _ _ (by decide) sp ⟨a,ha,mul_ne_zero ca (sp a ha).ne'⟩
  have findAfter (x : ℝ) (xp : 1<x) : ∃ y,x<y ∧ f y≠0 := by
    by_contra! z
    let y := x+1
    have xy : x<y := by dsimp [y]; linarith
    have ZE (t : ℝ) (tt : x<t) : deriv f t=0 := by
      have h : f =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
        filter_upwards [Ioi_mem_nhds tt] with q hq
        exact z q hq
      rw [h.deriv_eq,deriv_const]
    have dt : analyticOrderAt (deriv f) y=⊤ := analyticOrderAt_eq_top.2 (by
      filter_upwards [Ioi_mem_nhds xy] with t ht
      exact ZE t ht)
    have G : analyticOrderAt g y=⊤ := (dord y (xp.trans xy)).symm.trans dt
    have H : rootWeights g 0 {y} (fun _ => s.card) := by
      intro t ht
      have ty := Finset.mem_singleton.1 ht
      subst t
      exact ⟨zero_lt_one.trans (xp.trans xy),Finset.card_pos.mpr (by
        obtain ⟨p,hp,_⟩ := nc; exact ⟨p,hp⟩),G ▸ le_top⟩
    have I := hh {y} _ H
    simp only [Finset.sum_singleton] at I
    have P : 0<s.card := (H y (Finset.mem_singleton_self y)).2.1
    omega
  have ct (x y : ℝ) (xp : 0<x) : ContinuousOn f (Icc x y) :=
    fun t ht => (faa t (xp.trans_le ht.1)).continuousAt.continuousWithinAt
  have f1 : f 1=0 := by
    have Z (a : ℝ) (ha : a∈s) : curve a 1=0 := by
      have a1 : 1+a≠0 := (show 0<1+a from by linarith [sp a ha]).ne'
      simp [curve,div_self a1]
    exact Finset.sum_eq_zero (fun a ha => by simp [Z a ha])
  intro S k rk
  by_cases nz : S.Nonempty
  · let a := S.min' nz
    let b := S.max' nz
    have ha : a∈S := Finset.min'_mem _ _
    have hb : b∈S := Finset.max'_mem _ _
    have a1 : 1<a := (rk a ha).1
    have b1 : 1<b := (rk b hb).1
    have rz (x : ℝ) (hx : x∈S) : f x=0 := root_at f x
      (faa x (zero_lt_one.trans (rk x hx).1)) _ (rk x hx).2.1 (rk x hx).2.2
    obtain ⟨u,uh,uz⟩ := exists_deriv_eq_zero a1 (ct 1 a zero_lt_one) (f1.trans (rz a ha).symm)
    obtain ⟨y,by',ny⟩ := findAfter b b1
    obtain ⟨v,vh,vz⟩ := tail_rolle by' (rz b hb) ny
      (fun t ht => (faa t (zero_lt_one.trans (b1.trans_le ht))).continuousAt.continuousWithinAt)
      (lim ▸ mixture_limit s c sp)
    obtain ⟨T,w,tw,count⟩ := transfer f 1 (fun x h => faa x (zero_lt_one.trans h)) S k rk
    have inner (z : ℝ) (hz : z∈T) : a≤z ∧ z≤b := by
      obtain ⟨_,_,⟨q,hq,zq⟩,⟨p,hp,pz⟩⟩ := tw z hz
      exact ⟨(Finset.min'_le _ _ hp).trans pz,zq.trans (Finset.le_max' _ _ hq)⟩
    have nu : u∉T := fun h => (not_le_of_gt uh.2) (inner u h).1
    have nv : v∉insert u T := by
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · have ab : a≤b := Finset.min'_le _ _ hb
        linarith [uh.2]
      · exact (not_le_of_gt vh) (inner v h).2
    let ww := setWeight (setWeight w u 1) v 1
    have cert : ∀ z∈insert v (insert u T),0<z ∧ ((ww z : ℕ) : ℕ∞)≤analyticOrderAt g z := by
      intro z hz
      have simple (t : ℝ) (tp : 1<t) (zero : deriv f t=0) :
          (1:ℕ∞)≤analyticOrderAt g t :=
        dord t tp ▸ root_one (deriv f) t (faa t (zero_lt_one.trans tp)).deriv zero
      rcases Finset.mem_insert.1 hz with e | hz
      · subst z
        exact ⟨zero_lt_one.trans (b1.trans vh),by simpa [ww,setWeight] using simple v (b1.trans vh) vz⟩
      · have ne : z≠v := fun e => nv (e ▸ hz)
        rcases Finset.mem_insert.1 hz with e | hz
        · subst z
          exact ⟨zero_lt_one.trans uh.1,by simpa [ww,setWeight,ne] using simple u uh.1 uz⟩
        · have nu' : z≠u := fun e => nu (e ▸ hz)
          have tp : 1<z := (tw z hz).1
          exact ⟨zero_lt_one.trans tp,by simpa [ww,setWeight,ne,nu'] using dord z tp ▸ (tw z hz).2.1⟩
    have bound := restrict_count hh _ _ cert
    change (∑ z∈insert v (insert u T),setWeight (setWeight w u 1) v 1 z)≤_ at bound
    rw [weight_sum _ _ _ _ nv,weight_sum _ _ _ _ nu] at bound
    omega
  · have e : S=∅ := Finset.not_nonempty_iff_eq_empty.1 nz
    simp [e]

private def signedChoose (n i : ℕ) : ℝ := (-1)^i*(n.choose i:ℝ)

private theorem choose_prefix (n j : ℕ) :
    (∑ i∈Finset.range (j+1),signedChoose (n+1) i)=(-1:ℝ)^j*(n.choose j:ℝ) := by
  unfold signedChoose
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=j))

private theorem choose_index (n j : ℕ) :
    (∑ i∈Finset.range (j+1),(i:ℝ)*signedChoose (n+1) i)=
      -(n+1:ℝ)*(∑ i∈Finset.range j,signedChoose n i) := by
  conv_lhs => rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have H : (n+1:ℝ)*(n.choose i:ℝ)=((n+1).choose (i+1):ℝ)*(i+1:ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n i
  simp only [signedChoose,Nat.cast_add,Nat.cast_one,pow_succ]
  linear_combination (-1:ℝ)^i * H

private theorem weighted_prefix (n j : ℕ) :
    (∑ i∈Finset.range (j+1),signedChoose (n+2) i*(i+2:ℝ))=
      (-1:ℝ)^j*(2*((n+1).choose j:ℝ)+(n+2:ℝ)*(if j=0 then 0 else (n.choose (j-1):ℝ))) := by
  have e : (∑ i∈Finset.range (j+1),signedChoose (n+2) i*(i+2:ℝ))=
      (∑ i∈Finset.range (j+1),(i:ℝ)*signedChoose (n+2) i)+
      2*(∑ i∈Finset.range (j+1),signedChoose (n+2) i) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e,choose_index (n+1),choose_prefix (n+1)]
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Nat.succ_eq_add_one]
    rw [choose_prefix n j,pow_succ]
    push_cast
    ring

private theorem inv_pow_limit (k : ℕ) (hk : k≠0) :
    Tendsto (fun t : ℝ => (t^k)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)

private theorem normalized_scale {A X : ℕ} (ha : 0<A) (hx : 0<X) (ne : A≠X) :
    Tendsto (fun t : ℝ => curve (t^A-1) (t^X)/Real.log t) atTop
      (𝓝 (if A<X then (A:ℝ) else 0)) := by
  let H := max A X
  let q (e : ℕ) (t : ℝ) := if e=H then 1 else (t^(H-e))⁻¹
  let r (t : ℝ) := q X t+q A t-(t^H)⁻¹
  have hH : 0<H := ha.trans_le (le_max_left _ _)
  have qlim (e : ℕ) (he : e≤H) :
      Tendsto (q e) atTop (𝓝 (if e=H then (1:ℝ) else 0)) := by
    by_cases h : e=H
    · simpa [q,h] using (tendsto_const_nhds : Tendsto (fun _ : ℝ=>1) atTop (𝓝 (1:ℝ)))
    · simpa only [q,h,if_false] using inv_pow_limit (H-e) (by omega)
  have hX : (X=H) ↔ A<X := by
    dsimp [H]
    omega
  have hA : (A=H) ↔ ¬A<X := by
    dsimp [H]
    omega
  have TX := qlim X (le_max_right A X)
  have TA := qlim A (le_max_left A X)
  rw [if_congr hX rfl rfl] at TX
  rw [if_congr hA rfl rfl] at TA
  have R : Tendsto r atTop (𝓝 1) := by
    have T := (TX.add TA).sub (inv_pow_limit H hH.ne')
    by_cases t : A<X <;> simpa [r,t] using T
  have L : Tendsto (fun t : ℝ => Real.log (r t)) atTop (𝓝 0) := by
    have C : Tendsto Real.log (𝓝 1) (𝓝 (Real.log 1)) := Real.continuousAt_log one_ne_zero
    have E : Tendsto (fun t => Real.log (r t)) atTop (𝓝 (Real.log 1)) := C.comp R
    rwa [Real.log_one] at E
  have I : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have Q : Tendsto (fun t => q X t/r t) atTop (𝓝 (if A<X then (1:ℝ) else 0)) := by
    have E : Tendsto (fun t => q X t/r t) atTop (𝓝 ((if A<X then (1:ℝ) else 0)/1)) :=
      TX.div R one_ne_zero
    simpa only [div_one] using E
  have W : Tendsto (fun t => Real.log (r t)/Real.log t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using L.mul I
  have U : Tendsto (fun t => (X:ℝ)*(q X t/r t)-((H:ℝ)+Real.log (r t)/Real.log t)+(A:ℝ))
      atTop (𝓝 (if A<X then (A:ℝ) else 0)) := by
    have T := (((Q.const_mul (X:ℝ)).sub (W.const_add (H:ℝ))).add_const (A:ℝ))
    by_cases h : A<X
    · have e : H=X := max_eq_right h.le
      simpa [h,e] using T
    · have e : H=A := max_eq_left (le_of_not_gt h)
      simpa [h,e] using T
  apply U.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), R.eventually (eventually_gt_nhds (zero_lt_one:0<(1:ℝ)))] with t ht rp
  have tp := zero_lt_one.trans ht
  have tl := (Real.log_pos ht).ne'
  have pp (i : ℕ) : (t^i:ℝ)≠0 := pow_ne_zero i tp.ne'
  have scale (e : ℕ) (he : e≤H) : t^H*q e t=t^e := by
    by_cases eq : e=H
    · simp [q,eq]
    · simp only [q,eq,if_false]
      have E : t^H=t^e*t^(H-e) := by rw [← pow_add,Nat.add_sub_of_le he]
      rw [E,mul_assoc,mul_inv_cancel₀ (pp _),mul_one]
  have D : t^X+(t^A-1)=t^H*r t := by
    simp only [r,mul_sub,mul_add,scale X (le_max_right _ _),scale A (le_max_left _ _),
      mul_inv_cancel₀ (pp H)]
    ring
  have A' : 1+(t^A-1)=t^A := by ring
  have Ld : Real.log (t^H*r t)=H*Real.log t+Real.log (r t) := by
    rw [Real.log_mul (pp H) rp.ne',Real.log_pow]
  have Qx : t^X/(t^H*r t)=q X t/r t := by
    rw [← scale X (le_max_right _ _)]
    field_simp [pp H,rp.ne']
  rw [curve,D,A',Qx,Real.log_div (mul_ne_zero (pp H) rp.ne') (pp A),Ld]
  simp only [Real.log_pow]
  field_simp [tl,rp.ne']
  ring

private theorem alternating_sample (n j : ℕ) (hj : j<n+2) :
    ∀ᶠ t : ℝ in atTop,0<(-1:ℝ)^j*
      (∑ i∈Finset.range (n+3),signedChoose (n+2) i*curve (t^(2*(i+2))-1) (t^(2*j+5))/Real.log t) := by
  let C (i : ℕ) : ℝ := signedChoose (n+2) i
  let W (t : ℝ) := ∑ i∈Finset.range (n+3),C i*curve (t^(2*(i+2))-1) (t^(2*j+5))/Real.log t
  have T : Tendsto W atTop
      (𝓝 (∑ i∈Finset.range (n+3),C i*(if i<j+1 then ((2*(i+2):ℕ):ℝ) else 0))) := by
    apply tendsto_finsetSum
    intro i _
    have T := (normalized_scale (A:=2*(i+2)) (X:=2*j+5) (by omega) (by omega) (by omega)).const_mul (C i)
    have eq : (2*(i+2)<2*j+5) ↔ i<j+1 := by omega
    simpa only [eq,← mul_div_assoc] using T
  have E : (∑ i∈Finset.range (n+3),C i*(if i<j+1 then ((2*(i+2):ℕ):ℝ) else 0))=
      2*(∑ i∈Finset.range (j+1),signedChoose (n+2) i*(i+2:ℝ)) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i∈Finset.range (n+3), if i∈Finset.range (j+1) then
          2*(signedChoose (n+2) i*(i+2:ℝ)) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Finset.mem_range]
        by_cases hi : i<j+1 <;> simp [hi,C] <;> ring
      _ = _ := by
        rw [←Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter,Finset.mem_range]
        omega
  rw [E,weighted_prefix] at T
  have P : (-1:ℝ)^j*(-1)^j=1 := by rw [←mul_pow]; norm_num
  have B : (0:ℝ)< 2*((n+1).choose j:ℝ)+(n+2:ℝ)*(if j=0 then 0 else (n.choose (j-1):ℝ)) := by
    have d : (0:ℝ)<(n+1).choose j := by exact_mod_cast (Nat.choose_pos (by omega : j≤n+1))
    have q : (0:ℝ)≤(n+2:ℝ)*(if j=0 then 0 else (n.choose (j-1):ℝ)) := by split <;> positivity
    linarith
  have limpos : 0<(-1:ℝ)^j*(2*((-1:ℝ)^j*
      (2*((n+1).choose j:ℝ)+(n+2:ℝ)*(if j=0 then 0 else (n.choose (j-1):ℝ))))) := by
    rw [show ∀ z : ℝ, (-1:ℝ)^j*(2*((-1:ℝ)^j*z))=2*z from fun z => by
      rw [show (-1:ℝ)^j*(2*((-1:ℝ)^j*z))=2*((-1:ℝ)^j*(-1)^j)*z by ring,P,mul_one]]
    positivity
  exact (T.const_mul ((-1:ℝ)^j)).eventually (eventually_gt_nhds limpos)

private theorem between_root {f : ℝ→ℝ} {a b : ℝ} (ab : a<b)
    (ct : ContinuousOn f (Icc a b)) (cross : f a*f b<0) :
    ∃ x∈Ioo a b,f x=0 := by
  have a0 : f a≠0 := fun h => by simp [h] at cross
  have b0 : f b≠0 := fun h => by simp [h] at cross
  have e : (0:ℝ)∈f '' Icc a b := by
    rcases mul_neg_iff.1 cross with ⟨a',b'⟩ | ⟨a',b'⟩
    · exact intermediate_value_Icc' ab.le ct ⟨b'.le,a'.le⟩
    · exact intermediate_value_Icc ab.le ct ⟨a'.le,b'.le⟩
  obtain ⟨x,hx,z⟩ := e
  exact ⟨x,⟨lt_of_le_of_ne hx.1 (fun h => a0 (h ▸ z)),
    lt_of_le_of_ne hx.2 (fun h => b0 (h ▸ z))⟩,z⟩

private theorem normalize {s : Finset ℝ} {c : ℝ→ℝ} (cs : ∑ a∈s,c a=0)
    (cp : ∃ a∈s,0<c a) :
    ∃ u v : ℝ→ℝ,∃ d>0,probabilities s u ∧ probabilities s v ∧
      ∀ a,u a-v a=c a/d := by
  let p (a : ℝ) := max (c a) 0
  let q (a : ℝ) := max (-c a) 0
  let d := ∑ a∈s,p a
  have H (a : ℝ) : p a-q a=c a := by
    rcases le_total (c a) 0 with h | h
    · simp [p,q,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    · simp [p,q,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  have d' : ∑ a∈s,q a=d := by
    have E : d-(∑ a∈s,q a)=0 := by
      dsimp [d]
      rw [←Finset.sum_sub_distrib]
      simpa only [H] using cs
    linarith
  have dp : 0<d := by
    obtain ⟨a,ha,h⟩ := cp
    have P : 0<p a := h.trans_le (le_max_left _ _)
    exact P.trans_le (Finset.single_le_sum (fun b _ => le_max_right _ _) ha)
  refine ⟨fun a => p a/d,fun a => q a/d,d,dp,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact fun a _ => div_nonneg (le_max_right _ _) dp.le
  · simp only [←Finset.sum_div,d,div_self dp.ne']
  · exact fun a _ => div_nonneg (le_max_right _ _) dp.le
  · rw [←Finset.sum_div,d',div_self dp.ne']
  · intro a
    rw [←sub_div,H]

private theorem construct_roots (n : ℕ) :
    ∃ s : Finset ℝ,∃ u v : ℝ→ℝ,∃ R : Finset ℝ,
      s.card=n+3 ∧ (∀ a∈s,0<a) ∧ probabilities s u ∧ probabilities s v ∧
      (∃ a∈s,u a≠v a) ∧ terminalBudget s (fun a => u a-v a)=0 ∧
      R.card=n+1 ∧ rootWeights (mixture s (fun a => u a-v a)) 1 R (fun _ => 1) := by
  classical
  let C (i : ℕ) : ℝ := signedChoose (n+2) i
  let I := Finset.range (n+3)
  have all : ∀ᶠ t : ℝ in atTop,∀ j∈Finset.range (n+2),0<(-1:ℝ)^j*
      (∑ i∈I,C i*curve (t^(2*(i+2))-1) (t^(2*j+5))/Real.log t) :=
    (eventually_all_finset _).2 fun j hj => alternating_sample n j (Finset.mem_range.1 hj)
  obtain ⟨t,tp,good⟩ := ((eventually_gt_atTop (1:ℝ)).and all).exists
  let a (i : ℕ) : ℝ := t^(2*(i+2))-1
  let x (j : ℕ) : ℝ := t^(2*j+5)
  have aMono : StrictMono a := by
    intro i j ij
    exact sub_lt_sub_right (pow_lt_pow_right₀ tp (by omega : 2*(i+2)<2*(j+2))) 1
  have xMono : StrictMono x := by
    intro i j ij
    exact pow_lt_pow_right₀ tp (by omega : 2*i+5<2*j+5)
  have above (j : ℕ) : 1<x j := by
    simpa using (pow_lt_pow_right₀ tp (by omega : (0:ℕ)<2*j+5))
  let s := I.image a
  let c (z : ℝ) : ℝ := C (Function.invFun a z)
  have ca (i : ℕ) : c (a i)=C i := by
    exact congrArg C (Function.leftInverse_invFun aMono.injective i)
  have reindex (F : ℝ→ℝ) :
      (∑ z∈s,c z*F z)=(∑ i∈I,C i*F (a i)) := by
    unfold s
    rw [Finset.sum_image aMono.injective.injOn]
    simp only [ca]
  have sc : s.card=n+3 := by
    rw [Finset.card_image_of_injective _ aMono.injective,Finset.card_range]
  have sp (z : ℝ) (hz : z∈s) : 0<z := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hz
    have h : 1<t^(2*(i+2)) := by
      simpa using (pow_lt_pow_right₀ tp (by omega : (0:ℕ)<2*(i+2)))
    exact sub_pos.2 h
  have cs : ∑ z∈s,c z=0 := by
    have e := reindex (fun _ => 1)
    simp only [mul_one] at e
    rw [e]
    change (∑ i∈Finset.range (n+2+1),signedChoose (n+1+1) i)=0
    rw [choose_prefix,Nat.choose_eq_zero_of_lt (show n+1<n+2 by omega),Nat.cast_zero,mul_zero]
  have budget : terminalBudget s c=0 := by
    rw [terminalBudget,reindex]
    have eq (i : ℕ) : 1+a i=t^(2*(i+2)) := by dsimp [a]; ring
    simp only [eq,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
    have E : (∑ i∈I,C i*(2*((i:ℝ)+2)*Real.log t))=
        2*Real.log t*(∑ i∈I,C i*(i+2:ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [E]
    have M := weighted_prefix n (n+2)
    rw [Nat.choose_eq_zero_of_lt (show n+1<n+2 by omega)] at M
    have z : n.choose (n+2-1)=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [z] at M
    rw [show (∑ i∈I,C i*(i+2:ℝ))=0 from M,mul_zero]
  have s0 : a 0∈s := Finset.mem_image.2 ⟨0,Finset.mem_range.2 (by omega),rfl⟩
  have c0 : c (a 0)=1 := by simp [ca,C,signedChoose]
  obtain ⟨u,v,d,dp,pu,pv,uv⟩ := normalize cs ⟨a 0,s0,c0.symm ▸ zero_lt_one⟩
  let b (z : ℝ) := u z-v z
  have bd (F : ℝ→ℝ) :
      (∑ z∈s,b z*F z)=(∑ z∈s,c z*F z)/d := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    simp only [b,uv,div_eq_mul_inv]
    ring
  have endZero : terminalBudget s b=0 := by
    unfold terminalBudget at *
    rw [bd,budget,zero_div]
  have N : ∃ z∈s,u z≠v z := by
    refine ⟨a 0,s0,fun e => ?_⟩
    have h := uv (a 0)
    rw [e,sub_self,c0] at h
    exact (ne_of_gt (one_div_pos.2 dp)) h.symm
  let f := mixture s b
  have F (j : ℕ) (hj : j<n+2) : 0<(-1:ℝ)^j*f (x j) := by
    have W := good j (Finset.mem_range.2 hj)
    rw [←Finset.sum_div,←mul_div_assoc] at W
    have W' := (div_pos_iff_of_pos_right (Real.log_pos tp)).1 W
    dsimp [f]
    unfold mixture
    rw [bd,reindex,←mul_div_assoc]
    exact div_pos W' dp
  have R (i : ℕ) (hi : i<n+1) : ∃ z∈Ioo (x i) (x (i+1)),f z=0 := by
    have il : x i<x (i+1) := xMono (by omega)
    have Ct : ContinuousOn f (Icc (x i) (x (i+1))) := by
      intro y hy
      exact (mixture_analytic _ _ sp ((zero_lt_one.trans (above i)).trans_le hy.1)).continuousAt.continuousWithinAt
    have E : (-1:ℝ)^i*(-1)^i=1 := by rw [←mul_pow]; norm_num
    have V := mul_pos (F i (by omega)) (F (i+1) (by omega))
    rw [pow_succ,show (-1:ℝ)^i*f (x i)*((-1)^i*(-1)*f (x (i+1)))=
        -(((-1:ℝ)^i*(-1)^i)*(f (x i)*f (x (i+1)))) by ring,E,one_mul] at V
    exact between_root il Ct (by linarith)
  have RR (i : Fin (n+1)) : ∃ z∈Ioo (x i) (x ((i:ℕ)+1)),f z=0 := R i i.isLt
  choose rr hr hZ using RR
  have mono : StrictMono rr := by
    intro i j e
    exact (hr i).2.trans_le ((xMono.monotone (show (i:ℕ)+1≤(j:ℕ) from e)).trans (hr j).1.le)
  let roots := Finset.univ.image rr
  refine ⟨s,u,v,roots,sc,sp,pu,pv,N,endZero,?_,?_⟩
  · simp [roots,Finset.card_image_of_injective _ mono.injective]
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hz
    have zp : 1<rr i := (above i).trans (hr i).1
    exact ⟨zp,Nat.one_pos,root_one _ _ (mixture_analytic _ _ sp (zero_lt_one.trans zp)) (hZ i)⟩

private theorem exact_roots {s R : Finset ℝ} {c : ℝ→ℝ}
    (sp : ∀ a∈s,0<a) (B : rootBound (mixture s c) 1 (s.card-2)) (C : R.card=s.card-2)
    (W : rootWeights (mixture s c) 1 R (fun _ => 1)) :
    (∀ x,1<x → (mixture s c x=0 ↔ x∈R)) ∧
    (∀ x∈R,analyticOrderAt (mixture s c) x=1) := by
  classical
  let f := mixture s c
  have A {x : ℝ} (hx : 1<x) : AnalyticAt ℝ f x :=
    mixture_analytic _ _ sp (zero_lt_one.trans hx)
  constructor
  · intro z zp
    constructor
    · intro z0
      by_contra hn
      have W' : rootWeights f 1 (insert z R) (fun _ => 1) := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hi
        · exact ⟨zp,Nat.one_pos,root_one _ _ (A zp) z0⟩
        · exact W y hi
      have Z := B _ _ W'
      rw [Finset.sum_insert hn] at Z
      simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at Z
      omega
    · intro hz
      have h := W z hz
      exact root_at _ _ (A h.1) _ h.2.1 h.2.2
  · intro z hz
    have lo : (1:ℕ∞)≤analyticOrderAt f z := (W z hz).2.2
    refine le_antisymm ?_ lo
    by_contra! hi
    have two : (2:ℕ∞)≤analyticOrderAt f z := (ENat.add_one_le_iff (by simp : (1:ℕ∞)≠⊤)).2 hi
    let w := setWeight (fun _ => 1) z 2
    have W' : rootWeights f 1 R w := by
      intro y hy
      by_cases e : y=z
      · subst y
        exact ⟨(W z hz).1,by simp [w,setWeight],by simpa [w,setWeight] using two⟩
      · simpa [w,setWeight,e] using W y hy
    have Z := B _ _ W'
    have e : insert z (R.erase z)=R := Finset.insert_erase hz
    rw [←e] at Z
    change (∑ y∈insert z (R.erase z),setWeight (fun _ => 1) z 2 y)≤_ at Z
    rw [weight_sum _ _ _ _ (Finset.notMem_erase _ _)] at Z
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,Finset.card_erase_of_mem hz] at Z
    have hC := Finset.card_pos.2 ⟨z,hz⟩
    omega

end TiltComparison

open TiltComparison

theorem solution :
    (∀ (s : Finset ℝ) (u v : ℝ→ℝ),
      (∀ a∈s,0<a) → probabilities s u → probabilities s v →
      (∃ a∈s,u a≠v a) → terminalBudget s (fun a => u a-v a)=0 →
      rootBound (mixture s (fun a => u a-v a)) 1 (s.card-2)) ∧
    (∀ m : ℕ,3≤m → ∃ (s : Finset ℝ) (u v : ℝ→ℝ) (R : Finset ℝ),
      s.card=m ∧ (∀ a∈s,0<a) ∧ probabilities s u ∧ probabilities s v ∧
      (∃ a∈s,u a≠v a) ∧ terminalBudget s (fun a => u a-v a)=0 ∧
      R.card=m-2 ∧ (∀ x,1<x → (mixture s (fun a => u a-v a) x=0 ↔ x∈R)) ∧
      (∀ x∈R,1<x ∧ analyticOrderAt (mixture s (fun a => u a-v a)) x=1)) := by
  constructor
  · intro s u v sp _ _ ne lim
    exact curve_bound s _ sp (by
      obtain ⟨a,ha,h⟩ := ne
      exact ⟨a,ha,sub_ne_zero.2 h⟩) lim
  · intro m hm
    obtain ⟨n,rfl⟩ : ∃ n,m=n+3 := ⟨m-3,by omega⟩
    obtain ⟨s,u,v,R,sc,sp,pu,pv,ne,lim,rc,W⟩ := construct_roots n
    have B := curve_bound s (fun a => u a-v a) sp (by
      obtain ⟨a,ha,h⟩ := ne
      exact ⟨a,ha,sub_ne_zero.2 h⟩) lim
    obtain ⟨full,simple⟩ := exact_roots sp B (by omega) W
    exact ⟨s,u,v,R,sc,sp,pu,pv,ne,lim,by omega,full,fun x hx => ⟨(W x hx).1,simple x hx⟩⟩

