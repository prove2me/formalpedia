-- Prove2me | solution 1 for SuspensionContract.ControlBand.lemma_EC_13
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:48.9272+00:00
-- url     : https://prove2.me/submissions/b46b5982-d36f-4a70-a0bf-652832ef35e2

import Mathlib
import Definitions.hex_44.hex_bc.Def_SuspensionContract_ControlBand_Thresholds
import Definitions.hex_2d.hex_62.Def_SuspensionContract_ControlBand_Construction

open SuspensionContract.ControlBand Set Filter Topology
noncomputable section
namespace EC13

variable {P : Params} {T M x y z : ℝ}

private lemma mu (h : P.Standing) : 0 < P.μ := h.1.1.trans_lt h.1.2
private lemma rpos (h : P.Standing) : 0 < P.r := h.2.2.2.1.1
private lemma rho (h : P.Standing) : 0 < P.ρ := (rpos h).trans_le h.2.2.2.1.2
private lemma beta (h : P.Standing) : 0 < P.β := div_pos h.2.1.1 (sub_pos.mpr h.1.2)
private lemma bal (h : P.Standing) : P.ρ * P.wbar = P.μ * P.β := by
  unfold Params.wbar
  have := rho h
  field_simp

private def d (P : Params) := 1 - P.r / P.ρ
private lemma d0 (h : P.Standing) : 0 ≤ d P :=
  sub_nonneg.mpr ((div_le_one (rho h)).mpr h.2.2.2.1.2)
private lemma db (h : P.Standing) : P.ρ * d P = P.ρ - P.r := by
  unfold d
  have := rho h
  field_simp

private lemma join {f : ℝ → ℝ} {a : ℝ} (hl : HasDerivWithinAt f a (Iic x) x)
    (hr : HasDerivWithinAt f a (Ici x) x) : HasDerivAt f a x :=
  (hl.union hr).hasDerivAt (by simp)

private lemma dropRight {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivWithinAt f a (Ici x) x)
    (ha : a < 0) : ∀ᶠ t in 𝓝[>] x, f t < f x := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp hf
  rw [show Ici x \ {x} = Ioi x by ext; simp] at ht
  filter_upwards [ht.eventually (gt_mem_nhds ha), self_mem_nhdsWithin] with t ht h
  rw [slope_def_field] at ht
  exact sub_neg.mp (by simpa using (div_lt_iff₀ (sub_pos.mpr (show x < t from h))).mp ht)

private lemma last {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hne : ∃ t ∈ Icc a b, 0 ≤ f t) :
    ∃ z ∈ Icc a b, 0 ≤ f z ∧ ∀ t, z < t → t ≤ b → f t < 0 := by
  have hk := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := 0)))
    inter_subset_left
  obtain ⟨t,ht,ht'⟩ := hne
  obtain ⟨z,⟨hz,hz'⟩,hm⟩ := hk.exists_isGreatest ⟨t,ht,ht'⟩
  exact ⟨z,hz,hz',fun u hu hb => lt_of_not_ge fun hn =>
    hu.not_ge (hm (show u ∈ _ from ⟨⟨hz.1.trans hu.le,hb⟩,hn⟩))⟩

private lemma back (h : P.Standing) (M : ℝ) (A : ℝ → Prop)
    (hb : ∀ x, M ≤ x → A x)
    (hs : ∀ x, 0 ≤ x → x < M → (∀ y, x + P.β ≤ y → A y) → A x) :
    ∀ x, 0 ≤ x → A x := by
  have aux (n : ℕ) : ∀ x, 0 ≤ x → M ≤ x + n * P.β → A x := by
    induction n with
    | zero => simpa using fun x (_ : 0 ≤ x) => hb x
    | succ n ih =>
      intro x hx hn
      by_cases hm : M ≤ x
      · exact hb x hm
      apply hs x hx (not_le.mp hm)
      intro y hy
      push_cast at hn
      exact ih y (by linarith [beta h]) (by linarith)
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (M / P.β)
  exact aux n x hx (by linarith [(div_lt_iff₀ (beta h)).mp hn])

-- A continuous family on any compact range of stopping points below wbar.
private def rate (P : Params) (f : ℝ → ℝ) (x : ℝ) :=
  (P.μ * f (x + P.β) - (P.μ + P.r) * f x + (P.μ * P.R - P.c) - (P.ρ - P.r) * x) /
    (P.ρ * (P.wbar - x))

private def tailSol (P : Params) (T a : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, T ≤ x → f x = P.VbarFn T) ∧
  ∀ x ∈ Icc a T, HasDerivWithinAt f (rate P f x) (Icc a T) x

private lemma boundary (h : P.Standing) {f : ℝ → ℝ}
    (hf : ∀ x, T ≤ x → f x = P.VbarFn T) : rate P f T = 0 := by
  have hr := rpos h
  unfold rate
  rw [hf T le_rfl, hf _ (by linarith [beta h])]
  unfold Params.VbarFn
  apply div_eq_zero_iff.mpr
  left
  field_simp
  ring

private lemma linearUnique (h : P.Standing) (ht : T < P.wbar) (hx : x ≤ T)
    {f g : ℝ → ℝ} {c : ℝ} (hc : ContinuousOn f (Icc x T))
    (hg : ContinuousOn g (Icc x T))
    (hd : ∀ y ∈ Ioo x T, HasDerivAt (fun t => f t - g t)
      (-(c * (f y - g y)) / (P.ρ * (P.wbar - y))) y) : f T = g T ↔ f x = g x := by
  let k := -(c / P.ρ)
  let F := fun t => (P.wbar - t) ^ k * (f t - g t)
  have hF : ContinuousOn F (Icc x T) :=
    (continuousOn_const.sub continuousOn_id |>.rpow_const
      (fun t ht' => Or.inl (sub_pos.mpr (ht'.2.trans_lt ht)).ne')).mul (hc.sub hg)
  rcases hx.eq_or_lt with rfl | hx
  · rfl
  have hder : ∀ y ∈ Ioo x T, HasDerivAt F 0 y := by
    intro y hy
    have hy' := sub_pos.mpr (hy.2.trans ht)
    have hr := rho h
    have dh := (((hasDerivAt_id' y).const_sub P.wbar).rpow_const
      (p := k) (Or.inl hy'.ne')).mul (hd y hy)
    refine dh.congr_deriv ?_
    rw [Real.rpow_sub_one hy'.ne']
    unfold k
    field_simp
    ring
  obtain ⟨u,_,hu⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hx hF hder
  have hz := (div_eq_zero_iff.mp hu.symm).resolve_right (sub_pos.mpr hx).ne'
  have hu' := sub_eq_zero.mp hz
  have hp (t : ℝ) (ht : t < P.wbar) : F t = 0 ↔ f t = g t := by
    simp [F,(Real.rpow_pos_of_pos (sub_pos.mpr ht) k).ne',sub_eq_zero]
  rw [← hp T ht, ← hp x (hx.trans ht),hu']

private lemma uniq (h : P.Standing) (ht : T < P.wbar) {f g : ℝ → ℝ}
    (hf : tailSol P T 0 f) (hg : tailSol P T 0 g) :
    ∀ x, 0 ≤ x → f x = g x := by
  apply back h T
  · exact fun t ht' => (hf.1 t ht').trans (hg.1 t ht').symm
  intro x hx hxt ih
  refine (linearUnique h ht hxt.le (c := P.μ + P.r) ?_ ?_ ?_).mp
    ((hf.1 _ le_rfl).trans (hg.1 _ le_rfl).symm)
  · exact (show ContinuousOn f (Icc 0 T) from fun t ht' =>
      (hf.2 t ht').continuousWithinAt).mono (Icc_subset_Icc hx le_rfl)
  · exact (show ContinuousOn g (Icc 0 T) from fun t ht' =>
      (hg.2 t ht').continuousWithinAt).mono (Icc_subset_Icc hx le_rfl)
  intro t ht'
  have hi := hx.trans_lt ht'.1
  have hm := Icc_mem_nhds hi ht'.2
  have ht0 : t ∈ Icc 0 T := ⟨hi.le,ht'.2.le⟩
  refine (((hf.2 t ht0).hasDerivAt hm).sub ((hg.2 t ht0).hasDerivAt hm)).congr_deriv ?_
  unfold rate
  rw [ih _ (by linarith [ht'.1])]
  ring

private def step (P : Params) (M : ℝ) (f : ℝ → ℝ → ℝ) (T y : ℝ) :=
  let k := (P.μ + P.r) / P.ρ
  (P.μ * (f T (y + P.β) - P.VbarFn T) + (P.ρ - P.r) * (T - y)) /
    (P.ρ * (P.wbar - min y M) * (P.wbar - min y M) ^ k)

private def liftF (P : Params) (M : ℝ) (f : ℝ → ℝ → ℝ) (T x : ℝ) :=
  P.VbarFn T + (P.wbar - min x T) ^ ((P.μ + P.r) / P.ρ) *
    ((∫ y in (0 : ℝ)..min x T, step P M f T y) - ∫ y in (0 : ℝ)..T, step P M f T y)

private lemma stepCont (h : P.Standing) (hm : M < P.wbar) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous (Function.uncurry (step P M f)) := by
  have hc : Continuous (fun t : ℝ × ℝ => f t.1 (t.2 + P.β)) :=
    hf.comp (show Continuous (fun t : ℝ × ℝ => (t.1,t.2+P.β)) by fun_prop)
  have hp (x : ℝ) := sub_pos.mpr ((min_le_right x M).trans_lt hm)
  have hr := rho h
  unfold Function.uncurry step Params.VbarFn
  dsimp
  apply Continuous.div
  · fun_prop
  · exact (continuous_const.mul (continuous_const.sub (continuous_snd.min continuous_const))).mul
      ((continuous_const.sub (continuous_snd.min continuous_const)).rpow continuous_const
        fun t => Or.inl (hp t.2).ne')
  exact fun t => (mul_pos (mul_pos hr (hp _)) (Real.rpow_pos_of_pos (hp _) _)).ne'

private lemma liftCont (h : P.Standing) (hm : M < P.wbar) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous (Function.uncurry (liftF P M f)) := by
  have hc := stepCont h hm hf
  have hi : Continuous (fun t : ℝ × ℝ => ∫ y in (0 : ℝ)..t.2, step P M f t.1 y) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hc
  have hk := div_pos (add_pos (mu h) (rpos h)) (rho h)
  have hj := hi.comp (show Continuous (fun t : ℝ × ℝ => (t.1,min t.2 t.1)) by fun_prop)
  have hj' := hi.comp (show Continuous (fun t : ℝ × ℝ => (t.1,t.1)) by fun_prop)
  unfold Function.uncurry liftF Params.VbarFn
  exact Continuous.add (by fun_prop) (((continuous_const.sub
    (continuous_snd.min continuous_fst)).rpow continuous_const (fun _ => Or.inr hk)).mul (hj.sub hj'))

private lemma liftEnd {f : ℝ → ℝ → ℝ} (ht : T ≤ x) : liftF P M f T x = P.VbarFn T := by
  simp [liftF,min_eq_right ht]

private lemma liftDer (h : P.Standing) (hm : M < P.wbar) (ht : T ≤ M)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (hx : x ≤ T) :
    HasDerivWithinAt (liftF P M f T)
      ((P.μ * f T (x + P.β) - (P.μ + P.r) * liftF P M f T x + (P.μ * P.R - P.c)
        - (P.ρ - P.r) * x) / (P.ρ * (P.wbar-x))) (Iic T) x := by
  have hc := (stepCont h hm hf).uncurry_left T
  have hr := rho h
  have hrr := rpos h
  have hp := sub_pos.mpr (hx.trans_lt (ht.trans_lt hm))
  let k := (P.μ + P.r) / P.ρ
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 x) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd := ((((hasDerivAt_id' x).const_sub P.wbar).rpow_const (p := k) (Or.inl hp.ne')).mul
    (hi.sub_const (∫ y in (0 : ℝ)..T, step P M f T y))).const_add (P.VbarFn T)
  refine (hd.hasDerivWithinAt.congr (f₁ := liftF P M f T) (s := Iic T)
    (fun t ht' => by simp only [liftF,min_eq_left (show t ≤ T from ht'), k, Pi.mul_apply])
    (by simp only [liftF,min_eq_left hx,k, Pi.mul_apply])).congr_deriv ?_
  rw [Real.rpow_sub_one hp.ne']
  have hpow := Real.rpow_pos_of_pos hp k
  simp only [liftF,min_eq_left hx,step,min_eq_left (hx.trans ht),Params.VbarFn,k] at *
  field_simp
  ring

private lemma family (h : P.Standing) (hm : M < P.wbar) :
    ∃ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) ∧
      ∀ T ≤ M, tailSol P T 0 (f T) := by
  refine back h M (fun a => ∃ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) ∧
    ∀ T ≤ M, tailSol P T a (f T)) ?_ ?_ 0 le_rfl
  · intro a ha
    refine ⟨fun t _ => P.VbarFn t, by unfold Function.uncurry Params.VbarFn; fun_prop,
      fun T ht => ⟨fun _ _ => rfl, ?_⟩⟩
    intro x hx
    have : x = T := le_antisymm hx.2 (ht.trans (ha.trans hx.1))
    subst x
    rw [boundary h (fun _ _ => rfl)]
    exact (hasDerivAt_const _ _).hasDerivWithinAt
  intro a _ _ ih
  obtain ⟨f,hf,hs⟩ := ih (a + P.β) le_rfl
  refine ⟨liftF P M f, liftCont h hm hf, fun T ht => ⟨fun _ hx => liftEnd hx,?_⟩⟩
  have he (y : ℝ) (hy : a + P.β ≤ y) : liftF P M f T y = f T y := by
    by_cases hy' : T ≤ y
    · exact (liftEnd hy').trans ((hs T ht).1 y hy').symm
    have hyT := (not_le.mp hy').le
    refine (linearUnique h (ht.trans_lt hm) hyT (c := P.μ + P.r)
      ((liftCont h hm hf).uncurry_left T).continuousOn (hf.uncurry_left T).continuousOn ?_).mp
      ((liftEnd le_rfl).trans ((hs T ht).1 _ le_rfl).symm)
    intro t ht'
    have ht0 := hy.trans_lt ht'.1
    have hd := ((hs T ht).2 t ⟨ht0.le,ht'.2.le⟩).hasDerivAt (Icc_mem_nhds ht0 ht'.2)
    refine (((liftDer h hm ht hf ht'.2.le).hasDerivAt (Iic_mem_nhds ht'.2)).sub hd).congr_deriv ?_
    unfold rate
    ring
  intro t ht'
  refine ((liftDer h hm ht hf ht'.2).mono (fun _ hu => hu.2)).congr_deriv ?_
  unfold rate
  rw [he _ (add_le_add_left ht'.1 _)]

private lemma clipped {f : ℝ → ℝ} (hf : ∀ x, T ≤ x → f x = P.VbarFn T) (x : ℝ) :
    f (min x T) = f x := by
  rcases le_total x T with hx|hx
  · rw [min_eq_left hx]
  rw [min_eq_right hx,hf _ le_rfl,hf _ hx]

private lemma solIff (h : P.Standing) (ht : 0 < T) (ht' : T < P.wbar) {f : ℝ → ℝ} :
    P.SolvesDDE T f ↔ tailSol P T 0 f := by
  have hb (x : ℝ) (hx : x ∈ Icc 0 T) := mul_pos (rho h) (sub_pos.mpr (hx.2.trans_lt ht'))
  constructor
  · rintro ⟨hc,he,hf⟩
    refine ⟨hf,fun x hx => ((hc.differentiableOn one_ne_zero x hx).hasDerivWithinAt).congr_deriv ?_⟩
    have he' := he x hx
    rw [clipped hf] at he'
    unfold rate
    apply (eq_div_iff (hb x hx).ne').mpr
    linarith
  intro hf
  have he (x : ℝ) (hx : x ∈ Icc 0 T) := (hf.2 x hx).derivWithin (uniqueDiffOn_Icc ht x hx)
  refine ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc ht)).mpr
    ⟨fun x hx => (hf.2 x hx).differentiableWithinAt,?_⟩,?_,hf.1⟩
  · have hc : ContinuousOn f (Icc 0 T) := fun x hx => (hf.2 x hx).continuousWithinAt
    have hn : ContinuousOn (fun x => f (x + P.β)) (Icc 0 T) := by
      refine (hc.comp (f := fun x => min (x + P.β) T) (by fun_prop)
        (fun x hx => ⟨le_min (by linarith [hx.1,beta h]) ht.le,min_le_right _ _⟩)).congr ?_
      exact fun x _ => (clipped hf.1 _).symm
    refine ContinuousOn.congr (f := rate P f) ?_ he
    unfold rate
    exact ContinuousOn.div ((((continuousOn_const.mul hn).sub (continuousOn_const.mul hc)).add
      continuousOn_const).sub (continuousOn_const.mul continuousOn_id)) (by fun_prop)
      (fun x hx => (hb x hx).ne')
  intro x hx
  rw [clipped hf.1,he x hx]
  unfold rate
  rw [mul_div_cancel₀ _ (hb x hx).ne']
  ring

private lemma raw (h : P.Standing) (ht : 0 < T) (ht' : T < P.wbar) :
    tailSol P T 0 (P.Vt T) := by
  obtain ⟨f,_,hs⟩ := family h ht'
  have hex : ∃ f, P.SolvesDDE T f := ⟨_,(solIff h ht ht').mpr (hs T le_rfl)⟩
  unfold Params.Vt
  rw [dif_pos hex]
  exact (solIff h ht ht').mp (Classical.choose_spec hex)

private def p (P : Params) (T x : ℝ) := d1 (P.Vt T) x - 1
private def D (P : Params) (T x : ℝ) :=
  (P.ρ - P.r - P.μ) * p P T x + P.μ * p P T (x + P.β)
private def den (P : Params) (x : ℝ) := P.ρ * (P.wbar - x)
private structure Band (P : Params) (T : ℝ) : Prop where
  h : P.Standing
  lo : 0 < T
  hi : T < P.wbar

namespace Band
variable (b : Band P T)
include b

private lemma sol : tailSol P T 0 (P.Vt T) := raw b.h b.lo b.hi
private lemma pos (hx : x ≤ T) : 0 < den P x :=
  mul_pos (rho b.h) (sub_pos.mpr (hx.trans_lt b.hi))

private lemma endD (hx : T ≤ x) : HasDerivAt (P.Vt T) 0 x := by
  rcases hx.eq_or_lt with rfl|hx
  · have hd := b.sol.2 T ⟨b.lo.le,le_rfl⟩
    rw [boundary b.h b.sol.1] at hd
    exact join (hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE b.lo))
      ((hasDerivAt_const _ (P.VbarFn T)).hasDerivWithinAt.congr b.sol.1 (b.sol.1 _ le_rfl))
  exact (hasDerivAt_const _ (P.VbarFn T)).congr_of_eventuallyEq
    (eventually_of_mem (Ici_mem_nhds hx) b.sol.1)

private lemma derR (hx : x ∈ Icc 0 T) :
    HasDerivWithinAt (P.Vt T) (rate P (P.Vt T) x) (Ici 0) x := by
  rcases hx.2.eq_or_lt with he|he
  · subst x
    rw [boundary b.h b.sol.1]
    exact (b.endD le_rfl).hasDerivWithinAt
  exact (b.sol.2 _ hx).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (Iic_mem_nhds he))

private lemma pr (hx : x ∈ Icc 0 T) : p P T x = rate P (P.Vt T) x - 1 := by
  unfold p d1
  rw [(b.derR hx).derivWithin (uniqueDiffOn_Ici _ _ hx.1)]

private lemma pd (hx : T ≤ x) : p P T x = -1 := by
  unfold p d1
  rw [(b.endD hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ (b.lo.le.trans hx)),zero_sub]

private lemma derV (hx : 0 ≤ x) : HasDerivWithinAt (P.Vt T) (p P T x + 1) (Ici 0) x := by
  rcases le_total x T with hx'|hx'
  · rw [b.pr ⟨hx,hx'⟩,sub_add_cancel]
    exact b.derR ⟨hx,hx'⟩
  rw [b.pd hx',neg_add_cancel]
  exact (b.endD hx').hasDerivWithinAt

private lemma v (hx : 0 < x) : HasDerivAt (P.Vt T) (p P T x + 1) x :=
  (b.derV hx.le).hasDerivAt (Ici_mem_nhds hx)

private lemma eqn (hx : x ∈ Icc 0 T) :
    den P x * (p P T x + 1) =
    P.μ * P.Vt T (x+P.β) - (P.μ + P.r) * P.Vt T x + (P.μ * P.R - P.c) - (P.ρ - P.r)*x := by
  rw [b.pr hx,sub_add_cancel]
  exact mul_div_cancel₀ _ (b.pos hx.2).ne'

private lemma derP (hx : 0 ≤ x) (hx' : x < T) :
    HasDerivWithinAt (p P T) (D P T x / den P x) (Ici 0) x := by
  have hn := (b.v (show 0 < x + P.β by linarith [beta b.h])).comp x
    ((hasDerivAt_id' x).add_const P.β)
  have hd := (((((hn.hasDerivWithinAt.const_mul P.μ).sub
    ((b.derV hx).const_mul (P.μ+P.r))).add_const (P.μ*P.R-P.c)).sub
    ((hasDerivAt_id' x).hasDerivWithinAt.const_mul (P.ρ-P.r))).div
    (((hasDerivAt_id' x).const_sub P.wbar).hasDerivWithinAt.const_mul P.ρ)
    (b.pos hx'.le).ne').sub_const 1
  refine (hd.congr_of_eventuallyEq (f₁ := p P T) ?_ (b.pr ⟨hx,hx'.le⟩)).congr_deriv ?_
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hx')]
      with t ht ht' using b.pr ⟨ht,ht'⟩
  have he := b.eqn ⟨hx,hx'.le⟩
  simp only [Function.comp_apply, Pi.sub_apply]
  rw [← he]
  have hp := b.pos hx'.le
  unfold D den at *
  field_simp
  ring

private lemma dp (hx : 0 < x) (hx' : x < T) :
    HasDerivAt (p P T) (D P T x / den P x) x :=
  (b.derP hx.le hx').hasDerivAt (Ici_mem_nhds hx)

private lemma d2eq (hx : 0 ≤ x) (hx' : x < T) :
    d2 (P.Vt T) x = D P T x / den P x := by
  have hd := (b.derP hx hx').add_const 1
  simp only [p,sub_add_cancel] at hd
  exact hd.derivWithin (uniqueDiffOn_Ici _ _ hx)

private lemma cp : ContinuousOn (p P T) (Ici 0) := by
  have hc := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc b.lo)).mp
    ((solIff b.h b.lo b.hi).mpr b.sol).1).2
  have hc' : ContinuousOn (p P T) (Icc 0 T) := by
    refine (hc.sub (continuousOn_const (c := (1 : ℝ)))).congr ?_
    intro t ht
    rw [Pi.sub_apply,b.pr ht,(b.sol.2 t ht).derivWithin (uniqueDiffOn_Icc b.lo _ ht)]
  rw [show Ici (0 : ℝ) = Icc 0 T ∪ Ici T by ext; simp; grind [b.lo]]
  exact hc'.union_of_isClosed (continuousOn_const.congr (fun _ ht => b.pd ht))
    isClosed_Icc isClosed_Ici

private lemma cD : ContinuousOn (D P T) (Ici 0) :=
  (continuousOn_const.mul b.cp).add (continuousOn_const.mul
    (b.cp.comp (f := fun x => x+P.β) (by fun_prop)
      (fun _ hx => add_nonneg hx (beta b.h).le)))

private lemma flat (hr : P.r = P.ρ) (hx : 0 ≤ x) : p P T x = -1 := by
  let f := fun _ : ℝ => P.VbarFn T
  have hf : tailSol P T 0 f := by
    refine ⟨fun _ _ => rfl, fun t _ => (hasDerivAt_const _ _).hasDerivWithinAt.congr_deriv ?_⟩
    have he := boundary b.h (T := T) (f := f) (fun _ _ => rfl)
    unfold rate f Params.VbarFn
    symm
    apply div_eq_zero_iff.mpr
    left
    rw [← hr]
    have := rpos b.h
    field_simp
    ring
  have he := uniq b.h b.hi b.sol hf
  unfold p d1
  rw [derivWithin_congr (show EqOn (P.Vt T) f (Ici 0) from he) (he _ hx),
      (hasDerivAt_const x (P.VbarFn T)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ hx)]
  ring

private lemma tailNeg (hr : P.r < P.ρ) (hx : x ∈ Icc 0 T) (hn : T ≤ x+P.β) :
    D P T x ≠ 0 := by
  have he : D P T T ≠ 0 := by
    unfold D
    rw [b.pd le_rfl,b.pd (by linarith [beta b.h])]
    linarith
  have hu := linearUnique b.h b.hi hx.2 (c := -(P.ρ-P.r-P.μ))
    (b.cD.mono (show Icc x T ⊆ Ici 0 from fun _ hu => hx.1.trans hu.1))
    (continuousOn_const (c := (0 : ℝ)))
  apply mt (hu ?_).mpr he
  intro t ht
  have hh : HasDerivAt (fun y => p P T (y+P.β)) 0 t :=
    (hasDerivAt_const _ (-1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds ht.1) (fun u hu => b.pd (by
        change x < u at hu; linarith)))
  refine ((((b.dp (hx.1.trans_lt ht.1) ht.2).const_mul (P.ρ-P.r-P.μ)).add
    (hh.const_mul P.μ)).sub_const 0).congr_deriv ?_
  unfold den
  ring

private lemma peakPos (hz : z ∈ Icc 0 T) (hp : 0 < p P T z)
    (ha : StrictAntiOn (p P T) (Icc z T)) (hx : x ∈ Icc 0 z) : 0 < p P T x := by
  by_contra! h
  have hb := beta b.h
  have hu := mu b.h
  have hr := rpos b.h
  have hc := b.cp.mono (show Icc 0 z ⊆ Ici 0 from fun _ hu => hu.1)
  obtain ⟨t,ht,htp,hm⟩ := last hc.neg ⟨x,hx,by simpa⟩
  change 0 ≤ -p P T t at htp
  have htz : t < z := lt_of_le_of_ne ht.2 (by rintro rfl; linarith)
  have hpz (u : ℝ) (hu : t < u) (hu' : u ≤ z) : 0 < p P T u := neg_neg_iff_pos.mp (hm u hu hu')
  have ev : ∀ᶠ u in 𝓝[>] t, 0 < p P T u := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htz)]
      with u hu hu' using hpz u hu hu'
  have ht0 : p P T t = 0 := by
    have hh := (b.cp t ht.1).mono_of_mem_nhdsWithin
      (show Ici (0:ℝ) ∈ 𝓝[>] t from mem_of_superset self_mem_nhdsWithin
        fun u hu => ht.1.trans (le_of_lt hu))
    exact le_antisymm (by linarith) (ge_of_tendsto hh (ev.mono fun _ hu => hu.le))
  have htn : 0 ≤ p P T (t+P.β) := by
    by_contra! hn
    have hd : D P T t < 0 := by
      simpa [D,ht0] using mul_neg_of_pos_of_neg hu hn
    have df := (b.derP ht.1 (htz.trans_le hz.2)).mono (Ici_subset_Ici.mpr ht.1)
    obtain ⟨u,hu,hu'⟩ := (ev.and (dropRight df (div_neg_of_neg_of_pos hd
      (b.pos (ht.2.trans hz.2))))).exists
    linarith
  have hnT : t+P.β < T := lt_of_not_ge fun hn => by rw [b.pd hn] at htn; linarith
  let W := fun u => P.Vt T u - u
  have dw (u : ℝ) (hu : 0 < u) : HasDerivAt W (p P T u) u := by
    exact ((b.v hu).sub (hasDerivAt_id' u)).congr_deriv (by ring)
  have cw : ContinuousOn W (Ici 0) := fun u hu =>
    ((b.derV hu).sub (hasDerivAt_id' u).hasDerivWithinAt).continuousWithinAt
  have hW : W t < W (t+P.β) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc t (t+P.β))
      (cw.mono (fun u hu => ht.1.trans hu.1)) ?_ (left_mem_Icc.mpr (by linarith))
      (right_mem_Icc.mpr (by linarith)) (by linarith)
    rw [interior_Icc]
    intro u hu
    rw [(dw u (ht.1.trans_lt hu.1)).deriv]
    rcases le_total u z with he|he
    · exact hpz u hu.1 he
    exact htn.trans_lt (ha ⟨he,hu.2.le.trans hnT.le⟩ ⟨he.trans hu.2.le,hnT.le⟩ hu.2)
  obtain ⟨u,hu0,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show t ≤ T+P.β by linarith)) (cw.mono (fun _ hu => ht.1.trans hu.1))
  have htu := hW.trans_le (hmax (show t+P.β ∈ Icc t (T+P.β) by constructor <;> linarith))
  have htu' : t < u := lt_of_le_of_ne hu0.1 (by rintro rfl; exact lt_irrefl _ htu)
  have hut : u ≤ T := by
    by_contra! he
    have hh : W T ≤ W u := hmax ⟨by linarith,by linarith⟩
    unfold W at hh
    rw [b.sol.1 _ le_rfl,b.sol.1 _ he.le] at hh
    linarith
  have hpu := (hmax.isLocalMax (Icc_mem_nhds htu' (by linarith))).hasDerivAt_eq_zero
    (dw u (ht.1.trans_lt htu'))
  have hh : W (u+P.β) ≤ W u := hmax ⟨by linarith,by linarith⟩
  have e1 := b.eqn ⟨ht.1,ht.2.trans hz.2⟩
  have e2 := b.eqn ⟨ht.1.trans htu'.le,hut⟩
  rw [ht0] at e1
  rw [hpu] at e2
  unfold den at e1 e2
  unfold W at hW hh htu
  linarith [mul_le_mul_of_nonneg_left hh hu.le,mul_lt_mul_of_pos_left hW hu,
    mul_lt_mul_of_pos_left htu hr]

private lemma before (hz : z ∈ Icc 0 T) (hze : D P T z = 0) (hn : z+P.β < T)
    (hneg : ∀ t, z < t → t ≤ T → D P T t < 0)
    (hx : 0 ≤ x) (hxz : x < z) : 0 < D P T x ∧ 0 < p P T x := by
  have hb := beta b.h
  have hm := mu b.h
  have hr := rho b.h
  have ht : z < T := by linarith
  have ha : StrictAntiOn (p P T) (Icc z T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (b.cp.mono fun _ hu => hz.1.trans hu.1)
    rw [interior_Icc]
    intro u hu
    rw [(b.dp (hz.1.trans_lt hu.1) hu.2).deriv]
    exact div_neg_of_neg_of_pos (hneg _ hu.1 hu.2.le) (b.pos hu.2.le)
  have hμ : P.ρ < P.μ := by
    have hβ := show P.β < P.wbar by linarith [hz.1,b.hi]
    apply lt_of_mul_lt_mul_right _ hb.le
    rw [← bal b.h]
    exact mul_lt_mul_of_pos_left hβ hr
  have hp : 0 < p P T z := by
    have he := ha (left_mem_Icc.mpr ht.le) ⟨by linarith,hn.le⟩ (by linarith)
    unfold D at hze
    by_contra! h
    linarith [mul_lt_mul_of_pos_left he hm,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b.h.2.2.2.1.2) h]
  refine ⟨?_,b.peakPos hz hp ha ⟨hx,hxz.le⟩⟩
  have hd := ((b.dp (hx.trans_lt hxz) ht).const_mul (P.ρ-P.r-P.μ)).add
    (((b.dp (by linarith [hz.1]) hn).comp z ((hasDerivAt_id' z).add_const P.β)).const_mul P.μ)
  rw [hze,zero_div,mul_zero,zero_add,mul_one] at hd
  have hdn := mul_neg_of_pos_of_neg hm (div_neg_of_neg_of_pos
    (hneg _ (show z < z+P.β by linarith) hn.le) (b.pos hn.le))
  have hev : ∀ᶠ u in 𝓝[<] z, 0 < D P T u := by
    have eh := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE z)
    filter_upwards [eh.eventually (gt_mem_nhds hdn),self_mem_nhdsWithin] with t he h
    change slope (D P T) z t < 0 at he
    rw [slope_def_field,hze,sub_zero] at he
    simpa using (div_lt_iff_of_neg (sub_neg.mpr (show t < z from h))).mp he
  obtain ⟨v,hv,hv'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
  let a := max v x
  have ha0 : a < z := max_lt hv hxz
  have ha1 : x ≤ a := le_max_right _ _
  by_contra! hdx
  obtain ⟨t,ht',hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hxz.le))
    (b.cp.mono (fun _ hu => hx.trans hu.1))
  have htz : t < z := by
    refine lt_of_le_of_ne ht'.2 ?_
    intro heq
    have he : p P T z ≤ p P T a := heq ▸ hmin (show a ∈ Icc x z from ⟨ha1,ha0.le⟩)
    exact he.not_gt (by
      apply strictMonoOn_of_deriv_pos (convex_Icc a z) (b.cp.mono fun _ hu =>
        (hx.trans ha1).trans hu.1) ?_
        (left_mem_Icc.mpr ha0.le) (right_mem_Icc.mpr ha0.le) ha0
      rw [interior_Icc]
      intro u hu
      rw [(b.dp ((hx.trans ha1).trans_lt hu.1) (hu.2.trans ht)).deriv]
      exact div_pos (hv' ⟨(le_max_left v x).trans_lt hu.1,hu.2⟩) (b.pos (hu.2.le.trans hz.2)))
  have hdt : D P T t ≤ 0 := by
    rcases ht'.1.eq_or_lt with rfl|htx
    · exact hdx
    have he := (hmin.isLocalMin (Icc_mem_nhds htx htz)).hasDerivAt_eq_zero
      (b.dp (hx.trans_lt htx) (htz.trans ht))
    exact ((div_eq_zero_iff.mp he).resolve_right (b.pos (htz.le.trans hz.2)).ne').le
  have hpt := b.peakPos hz hp ha ⟨hx.trans ht'.1,ht'.2⟩
  have hpt' : p P T t ≤ p P T z := hmin (right_mem_Icc.mpr hxz.le)
  unfold D at hdt hze
  rcases le_total (t+P.β) z with he|he
  · have hs : p P T t ≤ p P T (t+P.β) := hmin ⟨by linarith [ht'.1],he⟩
    have hdpos : P.r < P.ρ := lt_of_le_of_ne b.h.2.2.2.1.2 fun h => by
      rw [b.flat h hz.1] at hp; linarith
    linarith [mul_le_mul_of_nonneg_left hs hm.le,mul_pos (sub_pos.mpr hdpos) hpt]
  have hh := ha (show t+P.β ∈ Icc z T from ⟨he,by linarith⟩)
    ⟨by linarith,hn.le⟩ (by linarith)
  linarith [mul_lt_mul_of_pos_left hh hm,
    mul_le_mul_of_nonneg_left hpt' (show 0 ≤ P.μ+P.r-P.ρ by linarith [rpos b.h])]

private lemma shape :
    0 ≤ P.wcheck T ∧ P.wcheck T < T ∧
    (0 < P.wcheck T → D P T (P.wcheck T) = 0) ∧
    (∀ x, 0 ≤ x → x < P.wcheck T → 0 < D P T x ∧ 0 < p P T x) ∧
    (∀ x, P.wcheck T ≤ x → x ≤ T → D P T x ≤ 0) := by
  suffices ∃ z, 0 ≤ z ∧ z < T ∧ (0 < z → D P T z = 0) ∧
      (∀ x, 0 ≤ x → x < z → 0 < D P T x ∧ 0 < p P T x) ∧
      (∀ x, z ≤ x → x ≤ T → D P T x ≤ 0) by
    obtain ⟨z,hz,ht,he,ha,hb⟩ := this
    have hw : P.wcheck T = z := by
      apply IsGreatest.csSup_eq
      refine ⟨⟨hz,ht.le,fun y hy hy' => ?_⟩,?_⟩
      · rw [b.d2eq hy (hy'.trans ht)]
        exact div_pos (ha _ hy hy').1 (b.pos (hy'.trans ht).le)
      rintro y ⟨_,_,hy⟩
      by_contra! hn
      have hd := hy z hz hn
      rw [b.d2eq hz ht] at hd
      exact hd.not_ge (div_nonpos_of_nonpos_of_nonneg (hb _ le_rfl ht.le) (b.pos ht.le).le)
    rw [hw]
    exact ⟨hz,ht,he,ha,hb⟩
  rcases b.h.2.2.2.1.2.eq_or_lt with hr|hr
  · refine ⟨0,le_rfl,b.lo,by simp,fun _ h h' => False.elim (h'.not_ge h),fun t ht _ => ?_⟩
    unfold D
    rw [b.flat hr ht,b.flat hr (by linarith [beta b.h]),hr]
    linarith
  by_cases hn : ∃ t ∈ Icc 0 T, 0 ≤ D P T t
  · obtain ⟨z,hz,hd,hneg⟩ := last (b.cD.mono fun _ hu => hu.1) hn
    have hzT : z < T := lt_of_le_of_ne hz.2 (by
      intro he; rw [he] at hd; unfold D at hd
      rw [b.pd le_rfl,b.pd (by linarith [beta b.h])] at hd; linarith)
    have he : D P T z = 0 := by
      refine le_antisymm (le_of_not_gt fun he => ?_) hd
      have ev := (b.cD _ hz.1).eventually (lt_mem_nhds he)
      obtain ⟨u,hu,hu',hu''⟩ := ((ev.filter_mono (nhdsWithin_mono z
        (show Ioi z ⊆ Ici 0 from fun _ h => hz.1.trans (le_of_lt h)))).and
        ((show ∀ᶠ u in 𝓝[>] z, z < u from self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hzT)))).exists
      exact (hneg u hu' hu'').not_ge (le_of_lt hu)
    have hn' : z+P.β < T := lt_of_not_ge fun hu => b.tailNeg hr hz hu he
    refine ⟨z,hz.1,hzT,fun _ => he,fun _ => b.before hz he hn' hneg,?_⟩
    intro u hu hu'
    rcases hu.eq_or_lt with rfl|hh
    · exact he.le
    exact (hneg u hh hu').le
  exact ⟨0,le_rfl,b.lo,by simp,fun _ h h' => False.elim (h'.not_ge h),
    fun t ht ht' => le_of_not_ge fun he => hn ⟨t,⟨ht,ht'⟩,he⟩⟩

private lemma anti : AntitoneOn (p P T) (Icc (P.wcheck T) T) := by
  obtain ⟨hz,_,_,_,hn⟩ := b.shape
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (b.cp.mono fun _ hu => hz.trans hu.1)
  · rw [interior_Icc]
    exact fun u hu => (b.dp (hz.trans_lt hu.1) hu.2).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro u hu
  rw [(b.dp (hz.trans_lt hu.1) hu.2).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (hn u hu.1.le hu.2.le) (b.pos hu.2.le).le

private lemma above (hx : P.wcheck T ≤ x) : -1 ≤ p P T x := by
  rcases le_total x T with he|he
  · rw [← b.pd (le_refl T)]
    exact b.anti ⟨hx,he⟩ ⟨b.shape.2.1.le,le_rfl⟩ he
  exact (b.pd he).ge

private lemma pa (hx : P.wcheck T ≤ x) (hxy : x ≤ y) : p P T y ≤ p P T x := by
  rcases le_total y T with he|he
  · exact b.anti ⟨hx,hxy.trans he⟩ ⟨hx.trans hxy,he⟩ hxy
  rw [b.pd he]
  exact b.above hx

private def s (P : Params) (T x : ℝ) := p P T (max (P.wcheck T) x)
private def e (P : Params) (T x : ℝ) :=
  if x < P.wcheck T then 0 else D P T x / den P x

omit b in
private lemma se (_b : Band P T) (hx : P.wcheck T ≤ x) : s P T x = p P T x := by
  simp [s,max_eq_right hx]
private lemma sa (hxy : x ≤ y) : s P T y ≤ s P T x :=
  b.pa (le_max_left _ _) (max_le_max_left _ hxy)

private lemma ce (hx : P.wcheck T ≤ x) : P.calV T x = P.Vt T x := by
  rw [Params.calV,if_neg hx.not_gt,clipped b.sol.1]

private lemma line (hx : x ≤ P.wcheck T) :
    P.calV T x = P.Vt T (P.wcheck T) + (p P T (P.wcheck T)+1)*(x-P.wcheck T) := by
  rcases hx.eq_or_lt with rfl|hx
  · rw [b.ce le_rfl]; ring
  simp [Params.calV,hx,p]

private lemma cv (hx : 0 < x) : HasDerivAt (P.calV T) (s P T x+1) x := by
  have hl := (((hasDerivAt_id' x).sub_const (P.wcheck T)).const_mul
    (p P T (P.wcheck T)+1)).const_add (P.Vt T (P.wcheck T))
  rw [mul_one] at hl
  rcases lt_trichotomy x (P.wcheck T) with he|he|he
  · rw [s,max_eq_left he.le]
    exact hl.congr_of_eventuallyEq (eventually_of_mem (Iic_mem_nhds he) fun _ hu => b.line hu)
  · subst x
    rw [b.se le_rfl]
    exact join (hl.hasDerivWithinAt.congr (fun _ hu => b.line hu) (b.line le_rfl))
      ((b.v hx).hasDerivWithinAt.congr (fun _ hu => b.ce hu) (b.ce le_rfl))
  rw [b.se he.le]
  exact (b.v hx).congr_of_eventuallyEq (eventually_of_mem (Ici_mem_nhds he) fun _ hu => b.ce hu)

private lemma ds (hx : 0 < x) (ht : x < T) : HasDerivAt (s P T) (e P T x) x := by
  have hl := hasDerivAt_const x (p P T (P.wcheck T))
  unfold e
  rcases lt_trichotomy x (P.wcheck T) with he|he|he
  · rw [if_pos he]
    exact hl.congr_of_eventuallyEq (eventually_of_mem (Iic_mem_nhds he)
      fun _ hu => by rw [s,max_eq_left hu])
  · subst x
    rw [if_neg (lt_irrefl _)]
    apply join _ ((b.dp hx ht).hasDerivWithinAt.congr (fun _ hu => b.se hu) (b.se le_rfl))
    rw [b.shape.2.2.1 hx,zero_div]
    exact hl.hasDerivWithinAt.congr (fun u hu => by rw [s,max_eq_left hu]) (b.se le_rfl)
  rw [if_neg he.not_gt]
  exact (b.dp hx ht).congr_of_eventuallyEq
    (eventually_of_mem (Ici_mem_nhds he) fun _ hu => b.se hu)

private lemma cs : Continuous (s P T) :=
  b.cp.comp_continuous (continuous_const.max continuous_id) (fun _ => b.shape.1.trans (le_max_left _ _))

private lemma en (hx : x < T) : e P T x ≤ 0 := by
  unfold e
  split
  · exact le_rfl
  next hn =>
    exact div_nonpos_of_nonpos_of_nonneg
      (b.shape.2.2.2.2 _ (not_lt.mp hn) hx.le) (b.pos hx.le).le

private lemma sEnd (hx : T ≤ x) : s P T x = -1 := by
  rw [b.se (b.shape.2.1.le.trans hx),b.pd hx]

private lemma dcv (hx : 0 < x) : d1 (P.calV T) x = s P T x + 1 :=
  (b.cv hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ hx.le)

end Band
open Band

private def k (P : Params) (x : ℝ) := 1 - d P * P.β / x
private def H (P : Params) (x : ℝ) := (x+P.β) ^ d P / x ^ d P * k P x
private def q (P : Params) (T x : ℝ) := x ^ d P * s P T x
private def j (P : Params) (T x : ℝ) := d P * s P T x + x * e P T x

private lemma pwr (a : ℝ) (hx : 0 < x) : HasDerivAt (fun u : ℝ => u ^ a) (a * (x ^ a / x)) x := by
  simpa only [one_mul,Real.rpow_sub_one hx.ne'] using
    (hasDerivAt_id' x).rpow_const (p := a) (Or.inl hx.ne')

private lemma hlt (h : P.Standing) (hd : 0 < d P) (hx : 0 < x) : H P x < 1 := by
  have hb := beta h
  have hy : 0 < x+P.β := by linarith
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ (-d P))
    (fun u => -d P * (u ^ (-d P) / u)) (show x < x+P.β by linarith)
    (fun u hu => (pwr _ (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => pwr _ (hx.trans hu.1))
  have ht' := hx.trans ht.1
  have hh : t ^ (-d P) / t < x ^ (-d P) / x := by
    rw [Real.rpow_neg ht'.le,Real.rpow_neg hx.le]
    exact (div_le_div_of_nonneg_right
      (inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le ht.1.le hd.le)) ht'.le).trans_lt
      (div_lt_div_of_pos_left (by positivity) hx ht.1)
  have hh' := mul_lt_mul_of_neg_left hh (neg_neg_of_pos hd)
  rw [he,add_sub_cancel_left,lt_div_iff₀ hb,Real.rpow_neg hx.le,Real.rpow_neg hy.le] at hh'
  have hxp := Real.rpow_pos_of_pos hx (d P)
  have hyp := Real.rpow_pos_of_pos hy (d P)
  unfold H k
  field_simp at hh' ⊢
  linarith

private lemma hm (h : P.Standing) (hx : 0 < x) (hxy : x ≤ y) : H P x ≤ H P y := by
  have hb := beta h
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (H P) (((t+P.β)^d P / t^d P) *
        (d P * (1+d P) * P.β^2 / (t^2*(t+P.β)))) t := by
    have hp : 0 < t+P.β := by linarith
    have hpow := Real.rpow_pos_of_pos ht (d P)
    refine ((((pwr (d P) hp).comp t ((hasDerivAt_id' t).add_const P.β)).div
      (pwr (d P) ht) hpow.ne').mul
      ((((hasDerivAt_const t (d P*P.β)).div (hasDerivAt_id' t) ht.ne')).const_sub 1)).congr_deriv ?_
    simp only [Function.comp_apply,Pi.div_apply]
    field_simp
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
    (show ContinuousOn (H P) (Ioi 0) from fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    ?_ hx (hx.trans_le hxy) hxy
  intro t ht
  have ht' : 0 < t := interior_subset ht
  rw [(hd t ht').deriv]
  have := d0 h
  positivity

namespace Band
variable (b : Band P T)
include b

private lemma dq (hx : 0 < x) (ht : x < T) :
    HasDerivAt (q P T) (x ^ d P / x * j P T x) x := by
  refine ((pwr _ hx).mul (b.ds hx ht)).congr_deriv ?_
  unfold j
  field_simp

private lemma cq : ContinuousOn (q P T) (Ioi 0) :=
  fun _ hu => ((pwr (d P) hu).continuousAt.mul (b.cs.continuousAt)).continuousWithinAt

private lemma jde (hx : 0 < x) (hz : P.wcheck T ≤ x) (ht : x < T) :
    den P x * j P T x = P.μ * x * (s P T (x+P.β) - k P x * s P T x) := by
  have hp := b.pos ht.le
  rw [j,e,if_neg hz.not_gt,b.se hz,b.se (hz.trans (le_add_of_nonneg_right (beta b.h).le))]
  unfold k D
  field_simp
  unfold den
  have hb := bal b.h
  have hd := db b.h
  linear_combination
    d P * p P T x * hb - x * p P T x * hd

private lemma promote (hd : 0 < d P) (hx : 0 < x) (hxy : x < y) (ht : y < T)
    (hjx : j P T x ≤ 0) (hjy : 0 < j P T y) :
    ∃ a u, y < a ∧ a < u ∧ x+P.β < u ∧ u < T ∧ j P T a ≤ 0 ∧ 0 < j P T u := by
  have hy := hx.trans hxy
  have hb := beta b.h
  have hsy : 0 < s P T y := by
    unfold j at hjy
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hd.le hn,
      mul_nonpos_of_nonneg_of_nonpos hy.le (b.en ht)]
  obtain ⟨t,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy.le)
    (b.cq.mono (fun _ hu => hx.trans_le hu.1))
  have ht0 := hx.trans_le hu.1
  have hty : t < y := by
    refine lt_of_le_of_ne hu.2 ?_
    intro he
    have hh := hasDerivAt_iff_tendsto_slope.mp (b.dq hy ht)
    have hh' := (hh.mono_left (nhdsLT_le_nhdsNE y)).eventually
      (lt_mem_nhds (mul_pos (div_pos (Real.rpow_pos_of_pos hy _) hy) hjy))
    obtain ⟨u,hu1,hu2,hu3⟩ := (hh'.and ((show ∀ᶠ u in 𝓝[<] y, u < y from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hxy)))).exists
    rw [slope_def_field] at hu1
    have he' : q P T y ≤ q P T u := he ▸ hmin (show u ∈ Icc x y from ⟨le_of_lt hu3,hu2.le⟩)
    exact hu1.not_ge (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he') (sub_nonpos.mpr hu2.le))
  have hjt : j P T t ≤ 0 := by
    rcases hu.1.eq_or_lt with rfl|hh
    · exact hjx
    have he := (hmin.isLocalMin (Icc_mem_nhds hh hty)).hasDerivAt_eq_zero
      (b.dq ht0 (hty.trans ht))
    exact ((mul_eq_zero.mp he).resolve_left (div_pos (Real.rpow_pos_of_pos ht0 _) ht0).ne').le
  have hst := hsy.trans_le (b.sa hu.2)
  have hz : P.wcheck T ≤ t := by
    by_contra! hn
    rw [j,e,if_pos hn,mul_zero,add_zero] at hjt
    exact hjt.not_gt (mul_pos hd hst)
  have h1 : s P T (t+P.β) ≤ k P t * s P T t := by
    have hh := mul_nonpos_of_nonneg_of_nonpos (b.pos (hty.trans ht).le).le hjt
    rw [b.jde ht0 hz (hty.trans ht)] at hh
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (mul_pos (mu b.h) ht0))
  have h2 : k P y * s P T y < s P T (y+P.β) := by
    have hh := mul_pos (b.pos ht.le) hjy
    rw [b.jde hy (hz.trans hu.2) ht] at hh
    exact sub_pos.mp (pos_of_mul_pos_right hh (mul_pos (mu b.h) hy).le)
  have hkt : 0 < k P t := by
    by_contra! hn
    have hk : k P t ≤ k P y := sub_le_sub_left (div_le_div_of_nonneg_left
      (mul_pos hd hb).le ht0 hu.2) _
    have hs := b.sa (add_le_add_left hu.2 P.β)
    linarith [mul_le_mul_of_nonpos_left (b.sa hu.2) hn,mul_le_mul_of_nonneg_right hk hsy.le]
  have hqt : q P T (t+P.β) ≤ H P t * q P T t := by
    have hpow := Real.rpow_pos_of_pos ht0 (d P)
    unfold q H
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (add_pos ht0 hb) (d P)).le
      _ = _ := by field_simp
  have hqy : H P y * q P T y < q P T (y+P.β) := by
    have hpow := Real.rpow_pos_of_pos hy (d P)
    unfold q H
    calc
      _ = (y+P.β)^d P * (k P y * s P T y) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left h2 (Real.rpow_pos_of_pos (add_pos hy hb) (d P))
  have hpq : 0 < q P T t := mul_pos (Real.rpow_pos_of_pos ht0 _) hst
  have hh := hqt.trans_lt (mul_lt_of_lt_one_left hpq (hlt b.h hd ht0))
  have hyt : y < t+P.β := lt_of_not_ge fun he =>
    hh.not_ge (hmin ⟨by linarith [hu.1],he⟩)
  have hq : q P T (t+P.β) < q P T (y+P.β) := by
    exact hqt.trans_lt ((mul_le_mul (hm b.h ht0 hu.2)
      (show q P T t ≤ q P T y from hmin (right_mem_Icc.mpr hxy.le)) hpq.le
      (show 0 ≤ H P y from (show 0 ≤ H P t by unfold H; positivity).trans
        (hm b.h ht0 hu.2))).trans_lt hqy)
  have hyt' : y+P.β < T := by
    by_contra! hn
    have hhk := hm b.h ht0 hu.2
    have he : 0 < H P y := (show 0 < H P t by unfold H; positivity).trans_le hhk
    simp only [q,b.sEnd hn] at hqy
    exact (mul_pos he (show 0 < q P T y from mul_pos (Real.rpow_pos_of_pos hy _) hsy)).not_ge
      (hqy.le.trans (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos (add_pos hy hb) _).le
        (by norm_num)))
  have hty' : t+P.β < y+P.β := by linarith
  obtain ⟨a,ha,ha'⟩ := exists_hasDerivAt_eq_slope _ _ hyt
    (b.cq.mono fun _ hu => hy.trans_le hu.1)
    (fun _ hu => b.dq (hy.trans hu.1) (hu.2.trans (hty'.trans hyt')))
  obtain ⟨u,hu',hu''⟩ := exists_hasDerivAt_eq_slope _ _ hty'
    (b.cq.mono fun _ hu => (add_pos ht0 hb).trans_le hu.1)
    (fun _ hu => b.dq ((add_pos ht0 hb).trans hu.1) (hu.2.trans hyt'))
  have ha0 := hy.trans ha.1
  have hu0 := (add_pos ht0 hb).trans hu'.1
  refine ⟨a,u,ha.1,ha.2.trans hu'.1,by linarith [hu.1,hu'.1],hu'.2.trans hyt',?_,?_⟩
  · apply nonpos_of_mul_nonpos_right _ (div_pos (Real.rpow_pos_of_pos ha0 (d P)) ha0)
    rw [ha']
    exact (div_neg_of_neg_of_pos (sub_neg.mpr (hh.trans_le
      (hmin (right_mem_Icc.mpr hxy.le)))) (sub_pos.mpr hyt)).le
  apply pos_of_mul_pos_right _ (div_pos (Real.rpow_pos_of_pos hu0 (d P)) hu0).le
  rw [hu'']
  exact div_pos (sub_pos.mpr hq) (sub_pos.mpr hty')

private lemma noRise (hd : 0 < d P) (hx : 0 < x) (hxy : x < y) (ht : y < T)
    (hjx : j P T x ≤ 0) : j P T y ≤ 0 := by
  suffices ∀ u, 0 ≤ u → ∀ a, 0 < a → a < u → u < T → j P T a ≤ 0 → j P T u ≤ 0 from
    this y (hx.trans hxy).le x hx hxy ht hjx
  apply back b.h T
  · exact fun _ hu _ _ _ ht => False.elim (ht.not_ge hu)
  intro u _ ht ih a ha hau _ hj
  by_contra! hh
  obtain ⟨c,v,hc,hcv,_,hv,hjc,hjv⟩ := b.promote hd ha hau ht hj hh
  obtain ⟨g,w,hg,hgw,hw,hw',hjg,hjw⟩ := b.promote hd (ha.trans (hau.trans hc)) hcv hv hjc hjv
  exact hjw.not_ge (ih w (by linarith) g (by linarith) hgw hw' hjg)

end Band

-- The matching equation, minimized over the possible tangency points.
private def F (P : Params) (T x : ℝ) :=
  P.r * (P.calV T x - P.vlow - x) - P.ρ * x * s P T x
private def J (P : Params) (T x y : ℝ) :=
  P.r * (P.Vt T y + (p P T y + 1)*(x-y) - P.vlow - x) - P.ρ * x * p P T y

private lemma antiSeg {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ u ∈ Ioo a b, ∃ r ≤ (0 : ℝ), HasDerivAt f r u) (hab : a ≤ b) :
    f b ≤ f a := by
  have ha : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
    · rw [interior_Icc]
      intro u hu
      obtain ⟨_,_,hh⟩ := hd u hu
      exact hh.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro u hu
    obtain ⟨_,he,hh⟩ := hd u hu
    rw [hh.deriv]
    exact he
  exact ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private lemma monoSeg {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ u ∈ Ioo a b, ∃ r ≥ (0 : ℝ), HasDerivAt f r u) (hab : a ≤ b) :
    f a ≤ f b := by
  refine neg_le_neg_iff.mp (antiSeg (f := -f) hc.neg ?_ hab)
  intro u hu
  obtain ⟨r,hr,hh⟩ := hd u hu
  exact ⟨-r,neg_nonpos.mpr hr,hh.neg⟩

namespace Band
variable (b : Band P T)
include b

private lemma df (hx : 0 < x) (ht : x < T) :
    HasDerivAt (F P T) (-P.ρ * j P T x) x := by
  refine (((((b.cv hx).sub_const P.vlow).sub (hasDerivAt_id' x)).const_mul P.r).sub
    (((hasDerivAt_id' x).const_mul P.ρ).mul (b.ds hx ht))).congr_deriv ?_
  unfold j
  linear_combination s P T x * (db b.h)

private lemma cf : ContinuousOn (F P T) (Ioi 0) := by
  have hc : ContinuousOn (P.calV T) (Ioi 0) :=
    fun u hu => (b.cv hu).continuousAt.continuousWithinAt
  have hs := b.cs
  unfold F
  fun_prop

private lemma sublevel (hd : 0 < d P) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (ht : z ≤ T) (hl : F P T x ≤ 0) (hr : F P T z ≤ 0) : F P T y ≤ 0 := by
  by_contra! hn
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope (F P T) (fun x => -P.ρ*j P T x)
    hxy (b.cf.mono fun _ hu => hx.trans_le hu.1)
    (fun _ hu => b.df (hx.trans hu.1) (hu.2.trans (hyz.trans_le ht)))
  have hj : j P T a ≤ 0 := le_of_not_gt fun h =>
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (rho b.h)) h).not_ge
      (he.ge.trans' (div_pos (sub_pos.mpr (hl.trans_lt hn)) (sub_pos.mpr hxy)).le)
  apply hn.not_ge
  apply le_trans _ hr
  refine monoSeg (b.cf.mono fun _ hu => (hx.trans hxy).trans_le hu.1) ?_ hyz.le
  intro u hu
  exact ⟨_,mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (rho b.h).le)
    (b.noRise hd (hx.trans ha.1) (ha.2.trans hu.1) (hu.2.trans_le ht) hj),
    b.df ((hx.trans hxy).trans hu.1) (hu.2.trans_le ht)⟩

private lemma fj : F P T x = J P T x (max (P.wcheck T) x) := by
  unfold F J s
  rcases le_total x (P.wcheck T) with he|he
  · rw [max_eq_left he,b.line he]
  rw [max_eq_right he,b.ce he]
  ring

private lemma dj (hy : 0 < y) (ht : y < T) :
    HasDerivAt (J P T x) ((P.r * (x-y) - P.ρ*x) * (D P T y / den P y)) y := by
  have hp := b.dp hy ht
  refine ((((((b.v hy).add ((hp.add_const 1).mul ((hasDerivAt_id' y).const_sub x))).sub_const
    P.vlow).sub_const x).const_mul P.r).sub (hp.const_mul (P.ρ*x))).congr_deriv ?_
  ring

private lemma best (hx : 0 < x) (hxy : x ≤ y) (ht : y ≤ T) : F P T x ≤ J P T x y := by
  let a := max (P.wcheck T) x
  have hc : ContinuousOn (J P T x) (Ioi 0) := by
    have hv : ContinuousOn (P.Vt T) (Ioi 0) :=
      fun u hu => (b.v hu).continuousAt.continuousWithinAt
    have hp := b.cp.mono (show Ioi 0 ⊆ Ici 0 from Ioi_subset_Ici_self)
    unfold J
    fun_prop
  have hn (u : ℝ) (hu : x ≤ u) : P.r * (x-u) - P.ρ*x ≤ 0 :=
    sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (rpos b.h).le
      (sub_nonpos.mpr hu)).trans (mul_pos (rho b.h) hx).le)
  rw [b.fj]
  rcases le_total a y with he|he
  · refine monoSeg (hc.mono fun _ hu => hx.trans_le ((le_max_right _ _).trans hu.1)) ?_ he
    intro u hu
    have hz := (le_max_left _ _).trans hu.1.le
    have hx' := (le_max_right _ _).trans hu.1.le
    exact ⟨_,mul_nonneg_of_nonpos_of_nonpos (hn u hx')
      (div_nonpos_of_nonpos_of_nonneg (b.shape.2.2.2.2 u hz (hu.2.le.trans ht))
        (b.pos (hu.2.le.trans ht)).le), b.dj (hx.trans_le hx') (hu.2.trans_le ht)⟩
  refine antiSeg (hc.mono fun _ hu => (hx.trans_le hxy).trans_le hu.1) ?_ he
  intro u hu
  have hx' := hxy.trans hu.1.le
  have hz := (lt_max_iff.mp hu.2).resolve_right hx'.not_gt
  have ht' := hz.trans b.shape.2.1
  exact ⟨_,mul_nonpos_of_nonpos_of_nonneg (hn u hx')
    (div_pos (b.shape.2.2.2.1 u (hx.le.trans hx') hz).1 (b.pos ht'.le)).le,
    b.dj (hx.trans_le hx') ht'⟩

private lemma pn (hx : 0 ≤ x) : -1 ≤ p P T x := by
  rcases lt_or_ge x (P.wcheck T) with he|he
  · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (b.shape.2.2.2.1 x hx he).2.le
  exact b.above he

private lemma vm (hx : 0 < x) (he : x ≤ y) : P.Vt T x ≤ P.Vt T y := by
  apply monoSeg _ _ he
  · exact fun _ hu => (b.v (hx.trans_le hu.1)).continuousAt.continuousWithinAt
  exact fun _ hu => ⟨_,by linarith [b.pn (hx.le.trans hu.1.le)],b.v (hx.trans hu.1)⟩

private lemma order (c : Band P M) (hr : P.r < P.ρ) (ht : T < M)
    (hx : 0 < x) (hx' : x ≤ T) : P.Vt M x ≤ P.Vt T x ∧ p P T x ≤ p P M x := by
  have he : P.Vt M T < P.Vt T T := by
    apply lt_of_le_of_lt (c.vm b.lo ht.le)
    rw [b.sol.1 _ le_rfl,c.sol.1 _ le_rfl,Params.VbarFn,Params.VbarFn]
    exact div_lt_div_of_pos_right (sub_lt_sub_left
      (mul_lt_mul_of_pos_left ht (sub_pos.mpr hr)) _) (rpos b.h)
  let G := fun u => P.Vt M u - P.Vt T u
  have hi (t : ℝ) (htu : 0 < t) (htt : t ≤ T)
      (hp : ∀ u, t < u → u ≤ T → p P T u ≤ p P M u) :
      P.Vt M t ≤ P.Vt T t ∧ p P T t < p P M t := by
    have hg (u : ℝ) (hu : t ≤ u) (hu' : u ≤ T) : G t ≤ G u := by
      refine monoSeg (fun v hv => ((c.v (htu.trans_le hv.1)).sub
        (b.v (htu.trans_le hv.1))).continuousAt.continuousWithinAt) ?_ hu
      exact fun v hv => ⟨_,sub_nonneg.mpr (add_le_add_left (hp v hv.1 (hv.2.le.trans hu')) _),
        (c.v (htu.trans hv.1)).sub (b.v (htu.trans hv.1))⟩
    have h1 : G t ≤ G T := hg T htt le_rfl
    have h2 : G t ≤ G (t+P.β) := by
      rcases le_total (t+P.β) T with hu|hu
      · exact hg _ (le_add_of_nonneg_right (beta b.h).le) hu
      apply h1.trans
      unfold G
      rw [b.sol.1 _ hu,b.sol.1 _ le_rfl]
      exact sub_le_sub (c.vm b.lo hu) le_rfl
    unfold G at h1 h2
    have hn : P.Vt M t < P.Vt T t := by linarith
    refine ⟨hn.le,lt_of_mul_lt_mul_left ?_ (b.pos htt).le⟩
    linarith [c.eqn ⟨htu.le,htt.trans ht.le⟩, b.eqn ⟨htu.le,htt⟩,
      mul_le_mul_of_nonneg_left h2 (mu b.h).le,mul_lt_mul_of_pos_left hn (rpos b.h)]
  have hpos : ∀ u ∈ Icc x T, p P T u < p P M u := by
    by_contra! hn
    have hs : Icc x T ⊆ Ici 0 := fun _ hu => hx.le.trans hu.1
    obtain ⟨u,hu,he',hm⟩ := last ((b.cp.mono hs).sub (c.cp.mono hs))
      (by obtain ⟨v,hv,hv'⟩ := hn; exact ⟨v,hv,sub_nonneg.mpr hv'⟩)
    exact (hi u (hx.trans_le hu.1) hu.2
      (fun v hv hv' => (sub_neg.mp (hm v hv hv')).le)).2.not_ge (sub_nonneg.mp he')
  exact ⟨(hi _ hx hx' fun u hu hu' => (hpos _ ⟨hu.le,hu'⟩).le).1,
    (hpos _ (left_mem_Icc.mpr hx')).le⟩

private lemma fOrder (c : Band P M) (hr : P.r < P.ρ) (ht : T ≤ M)
    (hx : 0 < x) (hx' : x ≤ T) : F P M x ≤ F P T x := by
  rcases ht.eq_or_lt with rfl|ht
  · exact le_rfl
  let t := max (P.wcheck T) x
  have hl : x ≤ t := le_max_right _ _
  have hu : t ≤ T := max_le b.shape.2.1.le hx'
  rw [b.fj]
  apply (c.best hx hl (hu.trans ht.le)).trans
  obtain ⟨hv,hp⟩ := b.order c hr ht (hx.trans_le hl) hu
  unfold J
  exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub
    (sub_le_sub (add_le_add hv (mul_le_mul_of_nonpos_right (add_le_add_left hp _)
      (sub_nonpos.mpr hl))) le_rfl) le_rfl) (rpos b.h).le)
      (mul_le_mul_of_nonneg_left hp (mul_pos (rho b.h) hx).le)

private lemma fEnd : 0 < F P T T := by
  rw [F,b.ce b.shape.2.1.le,b.sEnd le_rfl,b.sol.1 _ le_rfl]
  have hr := rpos b.h
  have he : P.r * P.VbarFn T = P.R * P.μ - P.c - (P.ρ-P.r)*T :=
    mul_div_cancel₀ _ hr.ne'
  have he' : P.r * P.vlow = P.μlow * P.R := mul_div_cancel₀ _ hr.ne'
  linarith [b.h.2.2.2.2]

private lemma gap (hx : 0 < x) (ht : x < T) (he : F P T x = 0) : P.r < P.ρ := by
  refine lt_of_le_of_ne b.h.2.2.2.1.2 ?_
  intro hr
  have hh : ∀ u ∈ Ioo x T, ∃ r ≤ (0 : ℝ), HasDerivAt (F P T) r u := by
    intro u hu
    have hh := hx.trans hu.1
    have hs : e P T u = 0 := by
      unfold e
      split
      · rfl
      unfold D
      rw [b.flat hr hh.le,b.flat hr (by linarith [beta b.h]),hr]
      ring
    have hd : d P = 0 := by rw [d,hr,div_self (rho b.h).ne',sub_self]
    refine ⟨_,?_,b.df hh hu.2⟩
    simp [j,hd,hs]
  exact b.fEnd.not_ge ((antiSeg (b.cf.mono (fun _ hu => hx.trans_le hu.1)) hh ht.le).trans he.le)

end Band

private lemma contF (h : P.Standing) (hm : M < P.wbar) (hx : 0 < x) :
    ContinuousOn (fun T => F P T x) (Icc x M) := by
  obtain ⟨f,hf,hs⟩ := family h hm
  let g := fun u : ℝ × ℝ => min (min u.2 u.1) M
  have cg : Continuous g := by unfold g; fun_prop
  have gp (u) : 0 < P.ρ * (P.wbar - g u) :=
    mul_pos (rho h) (sub_pos.mpr ((min_le_right _ M).trans_lt hm))
  let l := fun u : ℝ × ℝ => rate P (f u.1) (g u) - 1
  have cf (a : ℝ → ℝ) (ha : Continuous a) :
      Continuous (fun u : ℝ × ℝ => f u.1 (a (g u))) :=
    hf.comp (continuous_fst.prodMk (ha.comp cg))
  have c1 : Continuous (fun u : ℝ × ℝ => f u.1 (g u)) := cf id continuous_id
  have c2 := cf (fun t => t+P.β) (by fun_prop)
  have cl : Continuous l := by
    unfold l rate
    exact (Continuous.div ((((continuous_const.mul c2).sub (continuous_const.mul c1)).add
      continuous_const).sub (continuous_const.mul cg)) (by fun_prop)
        (fun u => (gp u).ne')).sub continuous_const
  let φ := fun T y : ℝ =>
    P.r * (f T (g (T,y)) + (l (T,y)+1)*(x-g (T,y)) - P.vlow - x) - P.ρ*x*l (T,y)
  have cφ : Continuous (Function.uncurry φ) := by
    change Continuous (fun u : ℝ × ℝ =>
      P.r * (f u.1 (g u) + (l u+1)*(x-g u) - P.vlow - x) - P.ρ*x*l u)
    exact continuous_const.mul (((c1.add ((cl.add continuous_const).mul
      (continuous_const.sub cg))).sub continuous_const).sub continuous_const) |>.sub
      (continuous_const.mul cl)
  refine ((isCompact_Icc (a := x) (b := M)).continuous_sInf (f := φ) cφ).continuousOn.congr ?_
  intro T ht
  have b : Band P T := ⟨h,hx.trans_le ht.1,ht.2.trans_lt hm⟩
  have hf' := uniq h b.hi b.sol (hs T ht.2)
  have he (y : ℝ) (hy : x ≤ y) : φ T y = J P T x (min y T) := by
    have h0 := hx.le.trans (le_min hy ht.1)
    have ht' := min_le_right y T
    have hg : g (T,y) = min y T := min_eq_left (ht'.trans ht.2)
    unfold φ l J
    rw [hg,b.pr ⟨h0,ht'⟩]
    unfold rate
    rw [hf' _ h0,hf' _ (add_nonneg h0 (beta h).le)]
  have hp : max (P.wcheck T) x ≤ T := max_le b.shape.2.1.le ht.1
  have hi : IsLeast (φ T '' Icc x M) (F P T x) := by
    refine ⟨⟨max (P.wcheck T) x,⟨le_max_right _ _,hp.trans ht.2⟩,?_⟩,?_⟩
    · rw [he _ (le_max_right _ _),min_eq_left hp,b.fj]
    rintro _ ⟨y,hy,rfl⟩
    rw [he _ hy.1]
    exact b.best hx (le_min hy.1 ht.1) (min_le_right _ _)
  exact hi.csInf_eq.symm

private lemma vcDer (P : Params) (c : ℝ) (hx : 0 < x) :
    HasDerivAt (P.Vc c) (1 + c * (P.r/P.ρ) * x ^ (P.r/P.ρ-1)) x := by
  refine (((hasDerivAt_id' x).const_add P.vlow).add
    (((hasDerivAt_id' x).rpow_const (p := P.r/P.ρ) (Or.inl hx.ne')).const_mul c)).congr_deriv ?_
  ring

private lemma vcEq (h : P.Standing) (c : ℝ) (hx : 0 < x) :
    P.r * (P.Vc c x - P.vlow - x) = P.ρ*x*(c*(P.r/P.ρ)*x^(P.r/P.ρ-1)) := by
  rw [Params.Vc,Real.rpow_sub_one hx.ne']
  have := rho h
  field_simp
  ring

private lemma matchF (h : P.Standing) (hx : 0 < x) :
    (∃ u, P.MatchPair x u) ↔ ∃ T ∈ Ioo x P.wbar, F P T x = 0 := by
  constructor
  · rintro ⟨⟨T,c⟩,ht,he,hp⟩
    change T ∈ Ioo x P.wbar at ht
    have b : Band P T := ⟨h,hx.trans ht.1,ht.2⟩
    dsimp at he hp
    rw [b.dcv hx,(vcDer P c hx).deriv] at hp
    refine ⟨T,ht,?_⟩
    rw [F,he,vcEq h c hx]
    linear_combination -(P.ρ*x)*hp
  rintro ⟨T,ht,he⟩
  have b : Band P T := ⟨h,hx.trans ht.1,ht.2⟩
  let c := (P.calV T x-P.vlow-x)/x^(P.r/P.ρ)
  have hv : P.calV T x = P.Vc c x := by
    rw [Params.Vc,show c * x^(P.r/P.ρ) = _ from div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne']
    ring
  refine ⟨(T,c),ht,hv,?_⟩
  dsimp
  rw [b.dcv hx,(vcDer P c hx).deriv]
  rw [F,hv,vcEq h c hx,sub_eq_zero] at he
  rw [← mul_left_cancel₀ (mul_pos (rho h) hx).ne' he,add_comm]

private lemma stopping (h : P.Standing) (hx : 0 < x) {a : ℝ} (ha : a < x)
    (hu : x < sInf {t | t ∈ Ioo a P.wbar ∧ ∃ r, HasDerivAt P.wtil r t ∧ 0 ≤ r}) :
    P.MatchPair x (P.wtil x,P.Cof x) := by
  let S := {t | t ∈ Ioo a P.wbar ∧ ∃ r, HasDerivAt P.wtil r t ∧ 0 ≤ r}
  change x < sInf S at hu
  have hn : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he => by
    rw [he,Real.sInf_empty] at hu
    exact hx.not_ge hu.le
  have hb : BddBelow S := ⟨a,fun _ ht => ht.1.1.le⟩
  have hw : sInf S < P.wbar := by
    obtain ⟨t,ht⟩ := hn
    exact (csInf_le hb ht).trans_lt ht.1.2
  have dense (u v : ℝ) (hu : max 0 a ≤ u) (hv : v ≤ sInf S) (huv : u < v) :
      ∃ y ∈ Ioo u v, ∃ T ∈ Ioo y P.wbar, F P T y = 0 := by
    by_contra! hno
    obtain ⟨t,ht,ht'⟩ := exists_between huv
    have he : P.wtil =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds ht ht'] with y hy
      have hn' : ¬ ∃ p, P.MatchPair y p := by
        intro he
        obtain ⟨T,hT,hF⟩ := (matchF h (((le_max_left _ _).trans hu).trans_lt hy.1)).mp he
        exact hno y hy T hT hF
      simp [Params.wtil,Params.matchPair,hn']
    have htS : t ∈ S := ⟨⟨((le_max_right _ _).trans hu).trans_lt ht,
      (ht'.trans_le hv).trans hw⟩,0,(hasDerivAt_const _ _).congr_of_eventuallyEq he,le_rfl⟩
    exact (ht'.trans_le hv).not_ge (csInf_le hb htS)
  obtain ⟨y,hy,U,hU,heU⟩ := dense _ x le_rfl hu.le (max_lt hx ha)
  obtain ⟨z,hz,V,hV,heV⟩ := dense x _ (max_lt hx ha).le le_rfl hu
  have hy0 := (le_max_left _ _).trans_lt hy.1
  have hz0 := hx.trans hz.1
  have bU : Band P U := ⟨h,hy0.trans hU.1,hU.2⟩
  have bV : Band P V := ⟨h,hz0.trans hV.1,hV.2⟩
  let M := max U V
  have huM : U ≤ M := le_max_left _ _
  have hvM : V ≤ M := le_max_right _ _
  have hzM := hV.1.trans_le hvM
  have hxM := hz.1.trans hzM
  have b : Band P M := ⟨h,hx.trans hxM,max_lt hU.2 hV.2⟩
  have hr := bU.gap hy0 hU.1 heU
  have hd : 0 < d P := sub_pos.mpr ((div_lt_one (rho h)).mpr hr)
  have hf := b.sublevel hd hy0 hy.2 hz.1 hzM.le
    ((bU.fOrder b hr huM hy0 hU.1.le).trans heU.le)
    ((bV.fOrder b hr hvM hz0 hV.1.le).trans heV.le)
  have bx : Band P x := ⟨h,hx,hxM.trans b.hi⟩
  obtain ⟨T,hT,he⟩ := intermediate_value_Icc' hxM.le (contF h b.hi hx)
    (show (0:ℝ) ∈ Icc _ _ from ⟨hf,bx.fEnd.le⟩)
  have hex := (matchF h hx).mpr ⟨T,⟨lt_of_le_of_ne hT.1 (fun he' => by
    subst T; exact bx.fEnd.ne' he),hT.2.trans_lt b.hi⟩,he⟩
  unfold Params.wtil Params.Cof Params.matchPair
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private def A (P : Params) (c : ℝ) := c * (P.r / P.ρ)
private def l (P : Params) (c x : ℝ) := A P c / x ^ d P
private lemma lEq (P : Params) (c : ℝ) (hx : 0 < x) :
    c * (P.r/P.ρ) * x^(P.r/P.ρ-1) = l P c x := by
  rw [show P.r/P.ρ-1 = -d P by unfold d; ring,Real.rpow_neg hx.le]
  exact (div_eq_mul_inv _ _).symm

private lemma vc (P : Params) (c : ℝ) (hx : 0 < x) :
    HasDerivAt (P.Vc c) (l P c x + 1) x := by
  rw [add_comm,← lEq P c hx]
  exact vcDer P c hx

private lemma dl (P : Params) (c : ℝ) (hx : 0 < x) :
    HasDerivAt (l P c) (-(d P / x) * l P c x) x := by
  have hp := Real.rpow_pos_of_pos hx (d P)
  refine ((hasDerivAt_const x (A P c)).div (pwr _ hx) hp.ne').congr_deriv ?_
  unfold l
  field_simp
  ring

private def op (P : Params) (f : ℝ → ℝ) (x v s : ℝ) :=
  (P.μ+P.r)*v - P.μ*f (x+P.β) + den P x * (s+1) - (P.μ*P.R-P.c) + (P.ρ-P.r)*x

namespace Band
variable (b : Band P T)
include b

private lemma res (hx : 0 < x) (ht : x < T) :
    0 ≤ op P (P.calV T) x (P.calV T x) (s P T x) := by
  have hb := beta b.h
  let z := P.wcheck T
  let R := fun u => op P (P.calV T) u (P.calV T u) (s P T u)
  have hz : z < T := b.shape.2.1
  have he (t : ℝ) (hu : z ≤ t) (ht : t < T) : R t = 0 := by
    unfold R op
    rw [b.ce hu,b.ce (hu.trans (le_add_of_nonneg_right hb.le)),b.se hu,
      b.eqn ⟨b.shape.1.trans hu,ht.le⟩]
    ring
  rcases le_total z x with h|h
  · exact (he x h ht).ge
  have hc : ContinuousOn R (Icc x z) := by
    have h1 : ContinuousOn (P.calV T) (Icc x z) := fun _ hu =>
      (b.cv (hx.trans_le hu.1)).continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun u => P.calV T (u+P.β)) (Icc x z) := by
      have h0 : ContinuousOn (P.calV T) (Ioi 0) := fun _ hu =>
        (b.cv hu).continuousAt.continuousWithinAt
      exact h0.comp (f := fun t => t+P.β) (by fun_prop)
        (fun t hu => add_pos (hx.trans_le hu.1) hb)
    have h3 := b.cs
    unfold R op den
    exact (((((continuousOn_const.mul h1).sub (continuousOn_const.mul h2)).add
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul
        (h3.continuousOn.add continuousOn_const))).sub continuousOn_const).add
        (continuousOn_const.mul continuousOn_id))
  refine (he z le_rfl hz).ge.trans (antiSeg hc ?_ h)
  intro t hu
  have ht0 := hx.trans hu.1
  have hn := (b.cv (add_pos ht0 hb)).comp t ((hasDerivAt_id' t).add_const P.β)
  have hdr := ((((((b.cv ht0).const_mul (P.μ+P.r)).sub (hn.const_mul P.μ)).add
    ((((hasDerivAt_id' t).const_sub P.wbar).const_mul P.ρ).mul
      ((b.ds ht0 (hu.2.trans hz)).add_const 1))).sub_const (P.μ*P.R-P.c)).add
      ((hasDerivAt_id' t).const_mul (P.ρ-P.r)))
  refine ⟨_,?_,hdr⟩
  have heq := b.shape.2.2.1 (hx.trans_le h)
  have hs := b.sa (add_le_add_left hu.2.le P.β)
  rw [b.se (show P.wcheck T ≤ z+P.β by unfold z; linarith)] at hs
  have hh : s P T t = p P T z := by rw [s,max_eq_left hu.2.le]
  rw [e,if_pos hu.2,hh]
  unfold D at heq
  unfold z at *
  linarith [mul_le_mul_of_nonneg_left hs (mu b.h).le]

private lemma next (hx : 0 < x) (ht : x < T) (hs : 0 < s P T x) (hj : 0 ≤ j P T x) :
    k P x * s P T x ≤ s P T (x+P.β) := by
  rcases le_total (P.wcheck T) x with hz|hz
  · have hh := mul_nonneg (b.pos ht.le).le hj
    rw [b.jde hx hz ht] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (mul_pos (mu b.h) hx))
  have hw := b.shape.2.1
  have hp : 0 < s P T (P.wcheck T) := by
    simpa only [s,max_self,max_eq_left hz] using hs
  have hz0 := hx.trans_le hz
  have hj' : 0 ≤ j P T (P.wcheck T) := by
    rw [j,e,if_neg (lt_irrefl _),b.shape.2.2.1 hz0,zero_div,mul_zero,add_zero]
    exact mul_nonneg (d0 b.h) hp.le
  have hh := mul_nonneg (b.pos hw.le).le hj'
  rw [b.jde hz0 le_rfl hw] at hh
  have hn := sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (mul_pos (mu b.h) hz0))
  refine le_trans ?_ (hn.trans (b.sa (add_le_add_left hz P.β)))
  have hk : k P x ≤ k P (P.wcheck T) := sub_le_sub_left
    (div_le_div_of_nonneg_left (mul_nonneg (d0 b.h) (beta b.h).le) hx hz) _
  simpa only [s,max_eq_left hz,max_self] using mul_le_mul_of_nonneg_right hk hs.le

private lemma qmin (hd : 0 < d P) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (ht : z < T) : min (q P T x) (q P T z) ≤ q P T y := by
  by_contra! hn
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hn
  have hxy' : x < y := lt_of_le_of_ne hxy (fun he => by subst x; exact lt_irrefl _ h1)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (q P T) (fun x => x ^ d P / x * j P T x)
    hxy' (b.cq.mono fun _ hv => hx.trans_le hv.1)
    (fun _ hv => b.dq (hx.trans hv.1) (hv.2.trans (hyz.trans_lt ht)))
  have hu0 := hx.trans hu.1
  have hj : j P T u ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (div_pos (Real.rpow_pos_of_pos hu0 (d P)) hu0)
    rw [he]
    exact (div_neg_of_neg_of_pos (sub_neg.mpr h1) (sub_pos.mpr hxy')).le
  apply h2.not_ge
  refine antiSeg (b.cq.mono fun _ hv => (hx.trans_le hxy).trans_le hv.1) ?_ hyz
  intro v hv
  have hv0 := (hx.trans_le hxy).trans hv.1
  exact ⟨_,mul_nonpos_of_nonneg_of_nonpos (div_pos (Real.rpow_pos_of_pos hv0 _) hv0).le
    (b.noRise hd hu0 (hu.2.trans hv.1) (hv.2.trans ht) hj),b.dq hv0 (hv.2.trans ht)⟩

private lemma bound {c t : ℝ} (hd : 0 < d P) (ht : 0 < t) (ha : 0 < A P c)
    (hs : s P T t = l P c t) (hnext : k P t * s P T t ≤ s P T (t+P.β))
    (hx : 0 < x) (hxt : x ≤ t) (hx' : t ≤ x+P.β) :
    k P x * l P c x ≤ s P T (x+P.β) := by
  have hb := beta b.h
  have hk : k P x ≤ k P t :=
    sub_le_sub_left (div_le_div_of_nonneg_left (mul_pos hd hb).le hx hxt) _
  have ht' := Real.rpow_pos_of_pos ht (d P)
  have hl : 0 < l P c t := div_pos ha ht'
  rw [hs] at hnext
  rcases le_or_gt (k P x) 0 with hn|hn
  · have hle : l P c t ≤ l P c x :=
      div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hxt hd.le)
    exact (mul_le_mul_of_nonpos_left hle hn).trans
      ((mul_le_mul_of_nonneg_right hk hl.le).trans
        (hnext.trans (b.sa (add_le_add_left hxt P.β))))
  have htT : t+P.β < T := by
    by_contra! he
    rw [b.sEnd he] at hnext
    linarith [mul_pos (hn.trans_le hk) hl]
  have heq (u : ℝ) (hu : 0 < u) : (u+P.β)^d P * (k P u * l P c u) = H P u * A P c := by
    unfold H l
    ring
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (add_pos hx hb) (d P))
  rw [heq x hx]
  apply le_trans _ (b.qmin hd ht hx' (add_le_add_left hxt P.β) htT)
  apply le_min
  · rw [q,hs,l,mul_div_cancel₀ _ ht'.ne']
    exact (mul_lt_of_lt_one_left ha (hlt b.h hd hx)).le
  apply (mul_le_mul_of_nonneg_right (hm b.h hx hxt) ha.le).trans
  rw [← heq t ht]
  exact mul_le_mul_of_nonneg_left hnext (Real.rpow_pos_of_pos (add_pos ht hb) _).le

end Band

private lemma sep (h : P.Standing) {t : ℝ} (ht : 0 < t)
    (b : Band P (P.wtil t)) (hv : P.calV (P.wtil t) t = P.Vc (P.Cof t) t)
    (hψ : P.psi t = P.K) :
    ∀ᶠ u in 𝓝[>] t, l P (P.Cof t) u < s P (P.wtil t) u := by
  let S := {u | t < u ∧ d1 (P.calV (P.wtil t)) u ≤
    1 + P.Cof t * (P.r/P.ρ) * u ^ (P.r/P.ρ-1)}
  have he : sInf S ≠ t := by
    intro he
    change P.thetaBar t = t at he
    unfold Params.psi at hψ
    rw [he,hv,Params.Vc,sub_self] at hψ
    exact h.2.2.1.ne hψ
  have hn : ∀ᶠ u in 𝓝[>] t, u ∉ S := by
    by_cases hh : S.Nonempty
    · have hl : t ∈ lowerBounds S := fun _ hu => hu.1.le
      have hu := lt_of_le_of_ne (le_csInf hh hl) (Ne.symm he)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with u h
      exact fun hm => (csInf_le ⟨t,hl⟩ hm).not_gt h
    exact Eventually.of_forall (fun _ hu => hh ⟨_,hu⟩)
  filter_upwards [hn,self_mem_nhdsWithin] with u hu hu'
  have hu0 := ht.trans (show t < u from hu')
  by_contra! hle
  apply hu
  refine ⟨hu',?_⟩
  rw [b.dcv hu0,lEq P _ hu0,add_comm (s _ _ _)]
  exact add_le_add_right hle _

private def pay (P : Params) (c T t u : ℝ) := if u < t then l P c u else s P T u

private lemma stitched {c t : ℝ} (b : Band P T) (ht : 0 < t)
    (hv : P.calV T t = P.Vc c t) (hs : s P T t = l P c t)
    (hx : 0 < x) : HasDerivAt (P.VI46 c T t) (pay P c T t x + 1) x := by
  have he (u : ℝ) (hu : u ≤ t) : P.VI46 c T t u = P.Vc c u := by
    rcases hu.eq_or_lt with rfl|hh
    · simpa [Params.VI46] using hv
    simp [Params.VI46,hh]
  have he' (u : ℝ) (hu : t ≤ u) : P.VI46 c T t u = P.calV T u := by
    simp [Params.VI46,hu.not_gt]
  unfold pay
  rcases lt_trichotomy x t with hh|hh|hh
  · rw [if_pos hh]
    exact (vc P c hx).congr_of_eventuallyEq (eventually_of_mem (Iic_mem_nhds hh) he)
  · subst x
    rw [if_neg (lt_irrefl _)]
    apply join _ ((b.cv ht).hasDerivWithinAt.congr he' (he' _ le_rfl))
    rw [hs]
    exact (vc P c ht).hasDerivWithinAt.congr he (he _ le_rfl)
  rw [if_neg hh.not_gt]
  exact (b.cv hx).congr_of_eventuallyEq (eventually_of_mem (Ici_mem_nhds hh) he')

private def G (P : Params) (c T t u : ℝ) :=
  op P (P.VI46 c T t) u (P.Vc c u) (l P c u)

private lemma GD {c t : ℝ} (b : Band P T) (ht : 0 < t)
    (hv : P.calV T t = P.Vc c t) (hs : s P T t = l P c t)
    (hx : 0 < x) : HasDerivAt (G P c T t)
      (P.μ * (k P x * l P c x - pay P c T t (x+P.β))) x := by
  have hn := (stitched b ht hv hs (add_pos hx (beta b.h))).comp x
    ((hasDerivAt_id' x).add_const P.β)
  have hd := ((((((vc P c hx).const_mul (P.μ+P.r)).sub (hn.const_mul P.μ)).add
    ((((hasDerivAt_id' x).const_sub P.wbar).const_mul P.ρ).mul
      ((dl P c hx).add_const 1))).sub_const (P.μ*P.R-P.c)).add
      ((hasDerivAt_id' x).const_mul (P.ρ-P.r)))
  refine hd.congr_deriv ?_
  unfold k
  field_simp
  linear_combination -d P * l P c x * (bal b.h) + x*l P c x * (db b.h)

private lemma result {c t w : ℝ} (b : Band P T) (ht : 0 < t) (htT : t < T)
    (hv : P.calV T t = P.Vc c t) (hs : s P T t = l P c t)
    (hev : ∀ᶠ u in 𝓝[>] t, l P c u < s P T u)
    (hw : w ∈ Ioo 0 t) : 0 ≤ P.AI (P.VI46 c T t) w := by
  have h := b.h
  have hb := beta h
  have htp := Real.rpow_pos_of_pos ht (d P)
  have ha : 0 < A P c := by
    by_contra! hn
    obtain ⟨u,hu,hu'⟩ := (hev.and (show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin)).exists
    have hh := b.sa hu'.le
    rw [hs] at hh
    apply (hu.trans_le hh).not_ge
    have hle := div_le_div_of_nonneg_left (neg_nonneg.mpr hn) htp
      (Real.rpow_le_rpow ht.le hu'.le (d0 h))
    rw [neg_div,neg_div,neg_le_neg_iff] at hle
    exact hle
  have heF : F P T t = 0 := by
    rw [F,hv,vcEq h c ht,lEq P c ht,hs,sub_self]
  have hd : 0 < d P := sub_pos.mpr ((div_lt_one (rho h)).mpr (b.gap ht htT heF))
  have hj : 0 ≤ j P T t := by
    by_contra! hn
    have hev' := dropRight (b.dq ht htT).hasDerivWithinAt
      (mul_neg_of_pos_of_neg (div_pos htp ht) hn)
    obtain ⟨u,hu,hu',hhu⟩ := (hev.and (hev'.and
      (show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin))).exists
    rw [q,q,hs,l,mul_div_cancel₀ _ htp.ne'] at hu'
    exact hu'.not_ge ((div_lt_iff₀ (Real.rpow_pos_of_pos (ht.trans hhu) _)).mp hu
      |>.trans_eq (mul_comm _ _)).le
  have hn := b.next ht htT (hs.symm ▸ (show 0 < l P c t from div_pos ha htp)) hj
  have hg : 0 ≤ G P c T t t := by
    have he : P.VI46 c T t (t+P.β) = P.calV T (t+P.β) :=
      if_neg (not_lt.mpr (le_add_of_nonneg_right hb.le))
    have hres := b.res ht htT
    unfold G op
    rw [he,← hv,← hs]
    exact hres
  have hle : G P c T t t ≤ G P c T t w := by
    refine antiSeg (fun u hu => (GD b ht hv hs (hw.1.trans_le hu.1)).continuousAt.continuousWithinAt)
      ?_ hw.2.le
    intro x hx
    have hx0 := hw.1.trans hx.1
    refine ⟨_,mul_nonpos_of_nonneg_of_nonpos (mu h).le (sub_nonpos.mpr ?_),GD b ht hv hs hx0⟩
    rw [pay]
    split
    · have hhp := Real.rpow_pos_of_pos (add_pos hx0 hb) (d P)
      apply le_of_mul_le_mul_left _ hhp
      have he : (x+P.β)^d P * (k P x * l P c x) = H P x * A P c := by
        unfold H l
        ring
      rw [he,l,mul_div_cancel₀ _ hhp.ne']
      exact (mul_lt_of_lt_one_left ha (hlt h hd hx0)).le
    next he => exact b.bound hd ht ha hs hn hx0 hx.2.le (not_lt.mp he)
  have hdw := (stitched b ht hv hs hw.1).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Iic w w (mem_Iic.mpr le_rfl))
  rw [pay,if_pos hw.2] at hdw
  have he : P.VI46 c T t w = P.Vc c w := if_pos hw.2
  rw [Params.AI,hdw,he]
  exact hg.trans hle

end EC13

open EC13

theorem solution (P : Params) (hP : P.Standing) (th : ℝ)
    (hcase : (P.Condition1 ∧ P.K < P.Kbar1 ∧ th ∈ Set.Ioo 0 P.theta0) ∨
      (P.Condition2 ∧ P.K < P.Klow ∧ th ∈ Set.Ioo P.thetaBreve P.theta0C2))
    (hψ : P.psi th = P.K) :
    ∀ w ∈ Set.Ioo 0 th, 0 ≤ P.AI (P.VI46 (P.Cof th) (P.wtil th) th) w := by
  intro w hw
  have ht := hw.1.trans hw.2
  have hm : P.MatchPair th (P.wtil th,P.Cof th) := by
    rcases hcase with h|h
    · exact stopping hP ht h.2.2.1 h.2.2.2
    exact stopping hP ht h.2.2.1 h.2.2.2
  obtain ⟨hT,hv,hs⟩ := hm
  dsimp at hT hv hs
  have b : Band P (P.wtil th) := ⟨hP,ht.trans hT.1,hT.2⟩
  rw [b.dcv ht,(vc P _ ht).deriv] at hs
  exact result b ht hT.1 hv (add_right_cancel hs) (sep hP ht b hv hψ) hw
