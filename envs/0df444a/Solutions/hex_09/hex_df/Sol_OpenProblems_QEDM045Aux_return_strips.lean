-- Prove2me | solution 1 for OpenProblems.QEDM045Aux.return_strips
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T16:56:19.140743+00:00
-- url     : https://prove2.me/submissions/09a9f85e-f9f2-4ca6-ad3c-d63fddfb0fec
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045
import Theorems.hex_74.hex_48.Thm_OpenProblems_QEDM045Aux_compact_crossings
set_option autoImplicit false
open OpenProblems.QEDM045

private lemma abc_lipschitz : LipschitzWith 2 abc := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro v w
  have hcoord : ∀ j : Fin 3, |v j - w j| ≤ dist v w := by
    intro j
    simpa [Real.dist_eq] using dist_le_pi_dist v w j
  change dist (abc v) (abc w) ≤ (2 : ℝ) * dist v w
  rw [dist_pi_le_iff (by positivity : 0 ≤ (2 : ℝ) * dist v w)]
  intro i
  fin_cases i <;> simp [abc, Real.dist_eq]
  · have h1 := Real.abs_sin_sub_sin_le (v 2) (w 2)
    have h2 := Real.abs_cos_sub_cos_le (v 1) (w 1)
    have h1' : |v 2 - w 2| ≤ dist v w := hcoord 2
    have h2' : |v 1 - w 1| ≤ dist v w := hcoord 1
    have hsum := abs_add_le (Real.sin (v 2) - Real.sin (w 2))
      (Real.cos (v 1) - Real.cos (w 1))
    have heq : Real.sin (v 2) + Real.cos (v 1) - (Real.sin (w 2) + Real.cos (w 1))
        = (Real.sin (v 2) - Real.sin (w 2)) + (Real.cos (v 1) - Real.cos (w 1)) := by ring
    rw [heq]
    linarith
  · have h1 := Real.abs_sin_sub_sin_le (v 0) (w 0)
    have h2 := Real.abs_cos_sub_cos_le (v 2) (w 2)
    have h1' : |v 0 - w 0| ≤ dist v w := hcoord 0
    have h2' : |v 2 - w 2| ≤ dist v w := hcoord 2
    have hsum := abs_add_le (Real.sin (v 0) - Real.sin (w 0))
      (Real.cos (v 2) - Real.cos (w 2))
    have heq : Real.sin (v 0) + Real.cos (v 2) - (Real.sin (w 0) + Real.cos (w 2))
        = (Real.sin (v 0) - Real.sin (w 0)) + (Real.cos (v 2) - Real.cos (w 2)) := by ring
    rw [heq]
    linarith
  · have h1 := Real.abs_sin_sub_sin_le (v 1) (w 1)
    have h2 := Real.abs_cos_sub_cos_le (v 0) (w 0)
    have h1' : |v 1 - w 1| ≤ dist v w := hcoord 1
    have h2' : |v 0 - w 0| ≤ dist v w := hcoord 0
    have hsum := abs_add_le (Real.sin (v 1) - Real.sin (w 1))
      (Real.cos (v 0) - Real.cos (w 0))
    have heq : Real.sin (v 1) + Real.cos (v 0) - (Real.sin (w 1) + Real.cos (w 0))
        = (Real.sin (v 1) - Real.sin (w 1)) + (Real.cos (v 0) - Real.cos (w 0)) := by ring
    rw [heq]
    linarith

private lemma flow_add (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) (t s : ℝ) (x : R3) :
    Φ (t + s) x = Φ s (Φ t x) := by
  let f : ℝ → R3 := fun u => Φ (t + u) x
  let g : ℝ → R3 := fun u => Φ u (Φ t x)
  have hf : ∀ u : ℝ, HasDerivAt f (abc (f u)) u ∧ f u ∈ (Set.univ : Set R3) := by
    intro u
    refine ⟨?_, trivial⟩
    have hder := (hΦ x).2 (t + u)
    have hcomp := hder.comp_const_add t u
    simpa [f] using hcomp
  have hg : ∀ u : ℝ, HasDerivAt g (abc (g u)) u ∧ g u ∈ (Set.univ : Set R3) := by
    intro u
    refine ⟨?_, trivial⟩
    simpa [g] using (hΦ (Φ t x)).2 u
  have hv : ∀ u : ℝ, LipschitzOnWith (2 : NNReal) (fun y => abc y) (Set.univ : Set R3) := by
    intro u
    exact abc_lipschitz.lipschitzOnWith
  have hfun : f = g :=
    ODE_solution_unique_univ (v := fun _ y => abc y) (s := fun _ => Set.univ)
      (K := 2) (f := f) (g := g) hv hf hg (t₀ := 0)
      (by simpa [f, g] using (hΦ (Φ t x)).1.symm)
  have := congrFun hfun s
  simpa [f, g] using this


private lemma bound (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ) (t : ℝ) (ht : 0 ≤ t) (x y : R3) :
    dist (Φ t x) (Φ t y) ≤ dist x y * Real.exp (2*t) := by
  have ct (z : R3) : Continuous (fun a => Φ a z) :=
    continuous_iff_continuousAt.mpr fun a => ((h z).2 a).continuousAt
  have H := dist_le_of_trajectories_ODE (v := fun _ => abc) (K := 2)
    (f := fun a => Φ a x) (g := fun a => Φ a y) (a := 0) (b := t) (δ := dist x y)
    (fun _ => abc_lipschitz) (ct x).continuousOn (fun a _ => ((h x).2 a).hasDerivWithinAt)
    (ct y).continuousOn (fun a _ => ((h y).2 a).hasDerivWithinAt)
    (by rw [(h x).1,(h y).1]) t ⟨ht,le_rfl⟩
  simpa using H

private noncomputable def shift (m : Fin 3 → ℤ) : R3 := fun k => (m k : ℝ)*(2*Real.pi)

private lemma shiftFlow (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ) (t : ℝ)
    (x : R3) (m : Fin 3 → ℤ) : Φ t (x + shift m) = Φ t x + shift m := by
  have periodic (v : R3) : abc (v + shift m) = abc v := by
    simp [abc,shift,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]
  have eq : (fun a => Φ a (x + shift m)) = fun a => Φ a x + shift m := by
    apply ODE_solution_unique_univ (v := fun _ => abc) (s := fun _ => Set.univ)
      (K := 2) (t₀ := 0) (fun _ => abc_lipschitz.lipschitzOnWith)
    · exact fun a => ⟨(h _).2 a,trivial⟩
    · intro a
      refine ⟨?_,trivial⟩
      rw [periodic]
      exact ((h x).2 a).add_const _
    · rw [(h _).1,(h x).1]
  exact congrFun eq t

private lemma circle (a b : ℝ) :
    circDist a b = ‖((a-b : ℝ) : AddCircle (2*Real.pi))‖ := by
  rw [AddCircle.norm_eq,circDist,div_eq_inv_mul,mul_comm (2*Real.pi) (↑(round _))]
private lemma circleShift (a b : ℝ) (i j : ℤ) :
    circDist (a+i*(2*Real.pi)) (b+j*(2*Real.pi)) = circDist a b := by
  rw [circle,circle]
  simp only [AddCircle.coe_sub,AddCircle.coe_add,← zsmul_eq_mul,
    AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,add_zero]

private lemma invariant (x y : R3) (i j : Fin 3 → ℤ) :
    torusDist (x + shift i) (y + shift j) = torusDist x y := by
  simp only [torusDist,Pi.add_apply,shift,circleShift]

private lemma sym (x y : R3) : torusDist x y = torusDist y x := by
  have eq (a b : ℝ) : circDist a b = circDist b a := by
    rw [circle,circle,← neg_sub b a,AddCircle.coe_neg,norm_neg]
  unfold torusDist
  rw [eq (x 0),eq (x 1),eq (x 2)]

private lemma small (x y : R3) : torusDist x y ≤ dist x y := by
  have coord (k : Fin 3) : circDist (x k) (y k) ≤ dist x y := by
    apply le_trans _ (dist_le_pi_dist x y k)
    rw [Real.dist_eq,circle,AddCircle.norm_eq' _ (by positivity)]
    have hb := round_le ((2*Real.pi)⁻¹*(x k-y k)) 0
    simp only [Int.cast_zero,sub_zero] at hb
    apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [abs_mul,abs_inv,abs_of_pos (by positivity : 0 < 2*Real.pi),
      ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  exact max_le (coord 0) (max_le (coord 1) (coord 2))

private lemma transport (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ) (t : ℝ) (ht : 0 ≤ t)
    (x y : R3) : torusDist (Φ t x) (Φ t y) ≤ torusDist x y * Real.exp (2*t) := by
  let m : Fin 3 → ℤ := fun k => round ((x k-y k)/(2*Real.pi))
  have hxy : dist x (y+shift m) ≤ torusDist x y := by
    rw [dist_pi_le_iff (by unfold torusDist circDist; positivity : 0 ≤ torusDist x y)]
    intro k
    rw [Real.dist_eq,Pi.add_apply,shift,← sub_sub,mul_comm (m k : ℝ)]
    change circDist (x k) (y k) ≤ _
    unfold torusDist
    fin_cases k
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  have H := (small _ _).trans ((bound Φ h t ht x (y+shift m)).trans
    (mul_le_mul_of_nonneg_right hxy (Real.exp_pos _).le))
  rw [shiftFlow Φ h] at H
  have hz : shift 0 = 0 := by ext; simp [shift]
  simpa only [hz,add_zero] using (invariant (Φ t x) (Φ t y) 0 m).symm.le.trans
    (by simpa only [hz,add_zero] using H : torusDist (Φ t x + shift 0) (Φ t y + shift m) ≤ _)

private abbrev Trip := R3 × R3 × ℝ

private lemma contGap (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ)
    (K : Set Trip) (pos : ∀ p ∈ K, 0 ≤ p.2.2) :
    ContinuousOn (fun p : Trip => torusDist (Φ p.2.2 p.1) p.2.1) K := by
  have cf : ContinuousOn (fun p : Trip => Φ p.2.2 p.1) K := by
    intro q hq
    rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
    let G : Trip → ℝ := fun p => dist p.1 q.1 * Real.exp (2*p.2.2) +
      dist (Φ p.2.2 q.1) (Φ q.2.2 q.1)
    have ht : Continuous (fun a => Φ a q.1) :=
      continuous_iff_continuousAt.mpr fun a => ((h _).2 a).continuousAt
    have cg : Continuous G := by
      unfold G
      exact (by fun_prop : Continuous (fun p : Trip => dist p.1 q.1 * Real.exp (2*p.2.2))).add
        ((ht.comp continuous_snd.snd).dist continuous_const)
    have g0 : G q = 0 := by simp [G]
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) _
      (g0 ▸ cg.continuousWithinAt (x := q) (s := K) : Filter.Tendsto G (nhdsWithin q K) (nhds 0))
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (dist_triangle _ (Φ p.2.2 q.1) _).trans (add_le_add (bound Φ h _ (pos p hp) p.1 q.1) le_rfl)
  have cc (k : Fin 3) : ContinuousOn (fun p : Trip =>
      circDist (Φ p.2.2 p.1 k) (p.2.1 k)) K := by
    simp_rw [circle]
    have h1 := (continuous_apply k).comp_continuousOn cf
    have h2 : Continuous (fun p : Trip => p.2.1 k) := by fun_prop
    exact ((AddCircle.continuous_mk' (2*Real.pi)).comp_continuousOn
      (h1.sub h2.continuousOn)).norm
  exact (cc 0).sup ((cc 1).sup (cc 2))

private lemma clearance (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ) (S : Bool → Set R3)
    (D δ : ℝ) (hd : 0 < δ) (hc : ∀ i, IsCompact (S i))
    (noRet : ∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, ∀ t ∈ Set.Icc (0 : ℝ) D,
      torusDist (Φ t x) y = 0 → i = j ∧ t = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, ∀ t ∈ Set.Icc (0 : ℝ) D,
      torusDist (Φ t x) y < η → i = j ∧ t ≤ δ := by
  have each (i j : Bool) : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ S i, ∀ y ∈ S j,
      ∀ t ∈ Set.Icc (0 : ℝ) D, torusDist (Φ t x) y < η → i = j ∧ t ≤ δ := by
    let a := if i = j then δ else 0
    have ha : 0 ≤ a := by unfold a; split <;> linarith
    let K : Set Trip := S i ×ˢ (S j ×ˢ Set.Icc a D)
    have ck : IsCompact K := (hc i).prod ((hc j).prod isCompact_Icc)
    obtain ⟨η,hη,lower⟩ := ck.exists_forall_le' (contGap Φ h K
      (fun p hp => ha.trans hp.2.2.1)) (a := (0 : ℝ)) (by
        rintro ⟨x,y,t⟩ ⟨hx,hy,ht,tu⟩
        change 0 < torusDist (Φ t x) y
        have hn : 0 ≤ torusDist (Φ t x) y := by unfold torusDist circDist; positivity
        refine lt_of_le_of_ne hn (fun eq => ?_)
        obtain ⟨same,t0⟩ := noRet i j x hx y hy t ⟨ha.trans ht,tu⟩ eq.symm
        change a ≤ t at ht
        simp [a,same,t0,hd.not_ge] at ht)
    refine ⟨η,hη,?_⟩
    intro x hx y hy t ht near
    have lt : t < a := by
      by_contra! hta
      exact (not_lt_of_ge (lower (x,y,t) ⟨hx,hy,hta,ht.2⟩)) near
    by_cases same : i = j
    · exact ⟨same,by simpa [a,same] using lt.le⟩
    · simp [a,same] at lt
      exact (not_lt_of_ge ht.1 lt).elim
  choose r hr run using each
  refine ⟨min (min (r false false) (r false true)) (min (r true false) (r true true)),
    by simp only [lt_min_iff,hr,and_self],?_⟩
  intro i j x hx y hy t ht near
  apply run i j x hx y hy t ht
  simp only [lt_min_iff] at near
  cases i <;> cases j <;> tauto
theorem solution (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) :
    ∃ (T : ℕ) (ε δ W : ℝ) (L : Bool → ℝ) (R : Bool → Set R3) (P : Set (Set R3)),
      1 ≤ T ∧ 0 < ε ∧ 0 < δ ∧ 0 ≤ W ∧
      (∀ i, 0 < L i ∧ L i + W ≤ (T : ℝ)) ∧
      (∃ A ∈ P, ∀ x ∈ A, InBox x) ∧
      (∀ A ∈ P, Set.Nonempty A) ∧
      (∀ A ∈ P, ∀ i, ∃ B ∈ P, ∀ y ∈ B, ∃ x ∈ A, x ∈ R i ∧
        ∃ t ∈ Set.Icc (L i) (L i + W), Φ t x = y) ∧
      (∀ i j, ∀ x ∈ R i, ∀ y ∈ R j, ∀ u ∈ Set.Icc (-1 : ℝ) 0, ∀ v : ℝ,
        |u - v| ≤ δ + W → torusDist (Φ u x) (Φ v y) ≤ ε →
        i = j ∧ |u - v| ≤ δ) := by
  obtain ⟨T,D,W,L,S,P,hT,hW,hD,hL,start,ne,cross,hc,nr⟩ :=
    OpenProblems.QEDM045Aux.compact_crossings Φ hΦ
  let δ := D-W
  have hd : 0 < δ := sub_pos.mpr hD
  obtain ⟨η,hη,sep⟩ := clearance Φ hΦ S D δ hd hc nr
  let ε := η / (2 * Real.exp (2*(1+D)))
  have he : 0 < ε := by unfold ε; positivity
  let R : Bool → Set R3 := fun i => {x | ∃ p ∈ S i, ∃ m : Fin 3 → ℤ,
    ∀ k, x k = p k + (m k : ℝ) * (2 * Real.pi)}
  refine ⟨T,ε,δ,W,L,R,P,hT,he,hd,hW,hL,start,ne,cross,?_⟩
  have near (i j : Bool) (x : R3) (hx : x ∈ R i) (y : R3) (hy : y ∈ R j)
      (u v : ℝ) (hv : -(1+D) ≤ v) (hv' : v ≤ 0) (hvu : v ≤ u) (dt : u-v ≤ D)
      (hxy : torusDist (Φ u x) (Φ v y) ≤ ε) : i = j ∧ u-v ≤ δ := by
    have push := transport Φ hΦ (-v) (by linarith) (Φ u x) (Φ v y)
    rw [← flow_add Φ hΦ,← flow_add Φ hΦ,add_neg_cancel,(hΦ y).1,← sub_eq_add_neg] at push
    have ht : torusDist (Φ (u-v) x) y < η := by
      refine lt_of_le_of_lt (push.trans (mul_le_mul_of_nonneg_right hxy
        (Real.exp_pos _).le)) ?_
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (show 2 * -v ≤ 2*(1+D) by linarith)) he.le)
      unfold ε
      have hpos := Real.exp_pos (2*(1+D))
      field_simp
      linarith
    obtain ⟨p,hp,m,hm⟩ := hx
    obtain ⟨q,hq,l,hl⟩ := hy
    have ex : x = p + shift m := funext hm
    have ey : y = q + shift l := funext hl
    rw [ex,ey,shiftFlow Φ hΦ,invariant] at ht
    exact sep i j p hp q hq _ ⟨by linarith,dt⟩ ht
  intro i j x hx y hy u hu v dt obs
  rw [show δ+W=D by unfold δ; ring,abs_le] at dt
  obtain ⟨lo,hi⟩ := hu
  rcases le_total v u with vu|uv
  · rw [abs_of_nonneg (sub_nonneg.mpr vu)]
    exact near i j x hx y hy u v (by linarith) (by linarith) vu dt.2 obs
  · rw [sym] at obs
    obtain ⟨same,late⟩ := near j i y hy x hx v u (by linarith) hi uv (by linarith) obs
    rw [abs_of_nonpos (sub_nonpos.mpr uv)]
    exact ⟨same.symm,by linarith⟩
