-- Prove2me | solution 1 for FasterRandDD.proposition_S1
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-14T04:53:33.04552+00:00
-- url     : https://prove2.me/submissions/f9a1b011-1985-43be-94be-7424eceeec08

import Mathlib
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution

open MeasureTheory
open FasterRandDD
open Set NormedSpace
open scoped NNReal
namespace RIAProof
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "A" => H →L[ℂ] H
variable {T : ℝ}
def Lip (T : ℝ) (f : ℝ → A) := ∃ k, LipschitzOnWith k f (Icc 0 T)

lemma Lip.prod {f g : ℝ → A} (hf : Lip T f) (hg : Lip T g) :
    Lip T (fun x => f x * g x) := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨l,j⟩ := hg
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn j.continuousOn
  refine ⟨(b * l + k * c).toNNReal, lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hb x hx)
    (lipschitzOnWith_iff_norm_sub_le.mp j hx hy) (norm_nonneg _) ((norm_nonneg _).trans (hb x hx))))
    ((norm_mul_le _ _).trans (mul_le_mul (lipschitzOnWith_iff_norm_sub_le.mp h hx hy)
      (hc y hy) (norm_nonneg _) (by positivity)))) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  exact le_of_eq (by ring)

omit [CompleteSpace H] in
lemma prim {f : ℝ → A} (ht : 0 ≤ T) (hi : IntervalIntegrable f volume 0 T)
    (b : ℝ) (hb : ∀ x ∈ Icc 0 T, ‖f x‖ ≤ b) : Lip T (ria f) := by
  refine ⟨b.toNNReal,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [← uIcc_of_le ht] at hx hy hb
  have e := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
    (hi.mono_set (uIcc_subset_uIcc hy hx))
  unfold ria
  rw [← e,add_sub_cancel_left,Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun z hz => (hb z (uIcc_subset_uIcc hy hx (uIoc_subset_uIcc hz))).trans (Real.le_coe_toNNReal _))

omit [CompleteSpace H] in
lemma endpoint {f : ℝ → A} {C : ℝ} (ht : 0 ≤ T) (hc : 0 ≤ C) (hf : Lip T f)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → ∃ d, HasDerivAt f d x ∧ ‖d‖ ≤ C) :
    ‖f T - f 0‖ ≤ C * T := by
  by_cases hz : ‖f T - f 0‖ = 0
  · rw [hz]; positivity
  obtain ⟨L,hL,e⟩ := exists_dual_vector ℝ _ hz
  obtain ⟨k,hk⟩ := hf
  rw [← uIcc_of_le ht] at hk hd
  have ac := (L.lipschitz.comp_lipschitzOnWith hk).absolutelyContinuousOnInterval
  have eq := ac.integral_deriv_eq_sub
  simp only [Function.comp_apply, ← map_sub,e, RCLike.ofReal_real_eq_id, id_eq] at eq
  have bound : ‖∫ x in (0:ℝ)..T, deriv (L ∘ f) x‖ ≤ C * |T-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [hd] with x hx
    intro m
    obtain ⟨d,h,b⟩ := hx (uIoc_subset_uIcc m)
    rw [(L.hasFDerivAt.comp_hasDerivAt x h).deriv]
    simpa [hL] using (L.le_of_opNorm_le (le_of_eq hL) d).trans (by simpa using b : 1 * ‖d‖ ≤ C)
  simpa [eq,abs_of_nonneg ht] using bound

lemma isom {U : ℝ → A} {B : ℝ → A} (hU : Lip T U) (hu : U 0 = 1)
    (hs : ∀ x ∈ Icc 0 T, IsSelfAdjoint (B x))
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt U (-(Complex.I • (B x * U x))) x) :
    ∀ t ∈ Icc 0 T, ‖U t‖ ≤ 1 := by
  intro t h
  have hstar : Lip T (fun x => star (U x)) := by
    obtain ⟨k,hk⟩ := hU
    refine ⟨k,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
    intro x hx y hy
    rw [← star_sub,norm_star]
    exact lipschitzOnWith_iff_norm_sub_le.mp hk hx hy
  obtain ⟨k,hk⟩ := hstar.prod hU
  have ac := (hk.mono (show uIcc 0 t ⊆ Icc 0 T by
    rw [uIcc_of_le h.1]; exact Icc_subset_Icc le_rfl h.2)).absolutelyContinuousOnInterval
  have hz : ∀ᵐ x : ℝ, x ∈ uIcc 0 t → HasDerivAt (fun u => star (U u) * U u) 0 x := by
    filter_upwards [hd] with x hx
    rw [uIcc_of_le h.1]
    intro m
    have m' : x ∈ Icc 0 T := ⟨m.1,m.2.trans h.2⟩
    have d := hx m'
    have a := d.star.mul d
    simpa only [Pi.mul_def, star_neg, star_smul,star_mul,(hs x m').star_eq,
      Complex.star_def,Complex.conj_I,neg_smul,neg_neg,smul_mul_assoc,mul_neg,
      mul_smul_comm,mul_assoc,add_neg_cancel] using a
  obtain ⟨c,hc⟩ := ac.const_of_ae_hasDerivAt_zero hz
  have e := (hc t right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm
  simp only [hu,star_one,one_mul] at e
  have b : ‖star (U t) * U t‖ ≤ 1 := e ▸ ContinuousLinearMap.norm_id_le
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

lemma backwards (P : A) (hp : IsSelfAdjoint P) (T : ℝ) :
    let W := fun x => freeEvol P (T-x)
    (∀ x : ℝ, ‖W x‖ ≤ 1) ∧ Lip T W ∧
    ∀ x : ℝ, HasDerivAt W (Complex.I • (W x * P)) x := by
  intro W
  have b (x : ℝ) : ‖W x‖ ≤ 1 := by
    have m : (-(Complex.I * ((T-x : ℝ) : ℂ))) ∈ skewAdjoint ℂ := by
      change star _ = -_
      simp [mul_comm]
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have e : star (W x) * W x = 1 := (exp_mem_unitary_of_mem_skewAdjoint
      (hp.smul_mem_skewAdjoint m)).1
    have h : ‖star (W x) * W x‖ ≤ 1 := by rw [e]; exact ContinuousLinearMap.norm_id_le
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  have d (x : ℝ) : HasDerivAt W (Complex.I • (W x * P)) x := by
    have e : W = fun u => exp ((T-u) • ((-Complex.I) • P)) := by
      funext u
      simp only [W,freeEvol,← Complex.coe_smul,smul_smul,mul_neg,mul_comm]
    rw [e]
    simpa [Function.comp_def,neg_smul,mul_smul_comm] using
      (hasDerivAt_exp_smul_const ((-Complex.I) • P) (T-x)).scomp x
        ((hasDerivAt_id' x).const_sub T)
  refine ⟨b,⟨‖P‖₊,(convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (d x).hasDerivWithinAt) ?_⟩,d⟩
  intro x _
  change ‖Complex.I • (W x * P)‖ ≤ ‖P‖
  simpa [norm_smul] using (norm_mul_le (W x) P).trans
    (mul_le_mul_of_nonneg_right (b x) (norm_nonneg P))

lemma combine {f g : ℝ → A} (hf : Lip T f) (hg : Lip T g) :
    Lip T (fun x => f x + Complex.I • g x) := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨l,j⟩ := hg
  refine ⟨k+l,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [add_sub_add_comm,← smul_sub,NNReal.coe_add,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  exact add_le_add (lipschitzOnWith_iff_norm_sub_le.mp h hx hy)
    (lipschitzOnWith_iff_norm_sub_le.mp j hx hy)

lemma forward (P : A) (hp : IsSelfAdjoint P) (T : ℝ) :
    let W := fun x => freeEvol P x
    (∀ x : ℝ, ‖W x‖ ≤ 1) ∧ Lip T W ∧
    ∀ x : ℝ, HasDerivAt W (-(Complex.I • (P * W x))) x := by
  intro W
  have b (x : ℝ) : ‖W x‖ ≤ 1 := by
    have m : (-(Complex.I * ((x : ℝ) : ℂ))) ∈ skewAdjoint ℂ := by
      change star _ = -_
      simp [mul_comm]
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have e : star (W x) * W x = 1 := (exp_mem_unitary_of_mem_skewAdjoint
      (hp.smul_mem_skewAdjoint m)).1
    have h : ‖star (W x) * W x‖ ≤ 1 := by rw [e]; exact ContinuousLinearMap.norm_id_le
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  have d (x : ℝ) : HasDerivAt W (-(Complex.I • (P * W x))) x := by
    have e : W = fun u => exp (u • ((-Complex.I) • P)) := by
      funext u
      simp only [W,freeEvol,← Complex.coe_smul,smul_smul,mul_neg,mul_comm]
    rw [e]
    simpa [smul_mul_assoc] using hasDerivAt_exp_smul_const' ((-Complex.I) • P) x
  refine ⟨b,⟨‖P‖₊,(convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (d x).hasDerivWithinAt) ?_⟩,d⟩
  intro x _
  change ‖-(Complex.I • (P * W x))‖ ≤ ‖P‖
  simpa [norm_smul] using (norm_mul_le P (W x)).trans
    (mul_le_mul_of_nonneg_left (b x) (norm_nonneg P))

omit [CompleteSpace H] in
lemma affine {f : ℝ → A} {C D : ℝ} (ht : 0 ≤ T) (hc : 0 ≤ C) (hd0 : 0 ≤ D) (hf : Lip T f)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → ∃ d, HasDerivAt f d x ∧ ‖d‖ ≤ C + D*x) :
    ‖f T - f 0‖ ≤ C * T + D * (T^2 / 2) := by
  by_cases hz : ‖f T - f 0‖ = 0
  · rw [hz]; positivity
  obtain ⟨L,hL,e⟩ := exists_dual_vector ℝ _ hz
  obtain ⟨k,hk⟩ := hf
  rw [← uIcc_of_le ht] at hk
  have ac := (L.lipschitz.comp_lipschitzOnWith hk).absolutelyContinuousOnInterval
  have eq := ac.integral_deriv_eq_sub
  simp only [Function.comp_apply, ← map_sub,e, RCLike.ofReal_real_eq_id, id_eq] at eq
  have hi : IntervalIntegrable (fun x => D*x) volume 0 T := by
    exact (continuous_const.mul continuous_id').intervalIntegrable _ _
  have bound := intervalIntegral.integral_mono_ae_restrict ht ac.intervalIntegrable_deriv
    (intervalIntegrable_const (c := C) |>.add hi) (by
      filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem measurableSet_Icc] with x hx m
      · obtain ⟨d,h,b⟩ := hx m
        rw [(L.hasFDerivAt.comp_hasDerivAt x h).deriv]
        exact (le_abs_self _).trans ((L.le_of_opNorm_le (le_of_eq hL) d).trans
          (by simpa using b : 1 * ‖d‖ ≤ C + D*x)))
  rw [eq, intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id] at bound
  simpa [smul_eq_mul,mul_comm] using bound

noncomputable def D (p : A) : A →L[ℝ] A :=
  Complex.I • ((ContinuousLinearMap.mul ℝ A).flip p - ContinuousLinearMap.mul ℝ A p)

lemma D_eq (p x : A) : D p x = Complex.I • (x*p - p*x) := rfl

lemma D_bound (p x : A) (k : ℕ) : ‖(D p)^[k] x‖ ≤ (2*‖p‖)^k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',D_eq,norm_smul,Complex.norm_I,one_mul]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (norm_nonneg p)]

lemma iter_reg (V : ℝ → A) (ht : 0 ≤ T) (hi : IntervalIntegrable V volume 0 T)
    (J : ℝ) (hj : ∀ x ∈ Icc 0 T, ‖V x‖ ≤ J) (k : ℕ) :
    Lip T (iterInt V (k+1)) ∧
    ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt (iterInt V (k+1)) (iterInt V k x) x := by
  have h : IntervalIntegrable (iterInt V k) volume 0 T ∧
      ∃ b, ∀ x ∈ Icc 0 T, ‖iterInt V k x‖ ≤ b := by
    induction k with
    | zero => exact ⟨hi,J,hj⟩
    | succ k ih =>
      obtain ⟨i,b,hb⟩ := ih
      obtain ⟨l,hl⟩ := prim ht i b hb
      exact ⟨ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hl.continuousOn),
        isCompact_Icc.exists_bound_of_continuousOn hl.continuousOn⟩
  obtain ⟨i,b,hb⟩ := h
  refine ⟨prim ht i b hb,?_⟩
  filter_upwards [i.ae_hasDerivAt_integral] with x hx
  intro m
  exact hx (by rwa [uIcc_of_le ht]) 0 left_mem_uIcc

-- Add one endpoint-vanishing correction to trade an integral for a commutator.
lemma step_path (p : A) (hp : IsSelfAdjoint p) (V : ℝ → A)
    (ht : 0 ≤ T) (hi : IntervalIntegrable V volume 0 T)
    (J : ℝ) (hj : ∀ x ∈ Icc 0 T, ‖V x‖ ≤ J)
    (K : ℕ) (hc : IntegralCondition V T K) (R : ℝ → A) (a b : A) :
    let W := fun x => freeEvol p (T-x)
    let E := freeEvol p
    let Good := fun k : ℕ => ∃ F : ℝ → A, Lip T F ∧ F 0 = a ∧ F T = b ∧
      ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt F
        (R x - Complex.I • (W x * ((D p)^[k] (iterInt V k x) * E x))) x
    ∀ k < K, Good k → Good (k+1) := by
  intro W E Good k hk g
  obtain ⟨F,fl,f0,ft,fd⟩ := g
  obtain ⟨_,wl,wd⟩ := backwards p hp T
  obtain ⟨_,el,ed⟩ := forward p hp T
  obtain ⟨il,idv⟩ := iter_reg V ht hi J hj k
  let L := (D p)^k
  let X := fun t => L (iterInt V (k+1) t)
  have xl : Lip T X := by
    obtain ⟨l,h⟩ := il
    exact ⟨_,L.lipschitz.comp_lipschitzOnWith h⟩
  have x0 : X 0 = 0 := by simp [X,iterInt]
  have xt : X T = 0 := by simp [X,hc (k+1) (by omega) hk]
  refine ⟨fun t => F t + Complex.I • (W t * (X t * E t)),
    combine fl (wl.prod (xl.prod el)),by simp [x0,f0],by simp [xt,ft],?_⟩
  filter_upwards [fd,idv] with x df di
  intro m
  have dx : HasDerivAt X (L (iterInt V k x)) x := L.hasFDerivAt.comp_hasDerivAt x (di m)
  have d := (df m).add (((wd x).mul (dx.mul (ed x))).const_smul Complex.I)
  have eq (z : A) : (D p)^[k] z = L z := by
    simp [L]
  rw [Function.iterate_succ_apply',eq]
  rw [eq] at d
  convert d using 1 <;> try rfl
  simp only [W,E,X,D_eq,Pi.mul_apply,mul_add,mul_sub,sub_mul,
    mul_neg,smul_add,smul_sub,smul_neg,mul_smul_comm,smul_mul_assoc,
    smul_smul,Complex.I_mul_I,neg_smul,one_smul,mul_assoc]
  abel

lemma symS (V : ℝ → A) (hs : ∀ x ∈ Icc 0 T, IsSelfAdjoint (V x))
    (t : ℝ) (ht : t ∈ Icc 0 T) : star (ria V t) = ria V t := by
  let L : A →ₗᵢ[ℝ] A := (starₗᵢ ℝ).toLinearIsometry
  change L (∫ x in (0:ℝ)..t, V x) = _
  rw [← L.intervalIntegral_comp_comm]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun x hx => (hs x ⟨hx.1,hx.2.trans ht.2⟩).star_eq

lemma sandwich (w a u : A) {C : ℝ} (hw : ‖w‖ ≤ 1) (ha : ‖a‖ ≤ C) (hu : ‖u‖ ≤ 1) :
    ‖w * (a * u)‖ ≤ C := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
  rw [one_mul]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans
    (by simpa using ha))

omit [CompleteSpace H] in
lemma splitD (w p v s u e : A) :
    (Complex.I • (w*p)) * (u + Complex.I • (s * (u-e))) +
    w * (-(Complex.I • ((p+v)*u)) + Complex.I •
      (v * (u-e) + s * (-(Complex.I • ((p+v)*u)) - -(Complex.I • (p*e))))) =
    w * ((s*(p+v)-p*s)*(u-e)) + w * ((s*v)*e) - Complex.I • (w*(v*e)) := by
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_neg,smul_add,smul_sub,smul_neg,
    mul_smul_comm,smul_mul_assoc,smul_smul,Complex.I_mul_I,neg_smul,one_smul,mul_assoc]
  abel

omit [CompleteSpace H] in
lemma diffD (w p v u : A) :
    (Complex.I • (w*p))*u + w * (-(Complex.I • ((p+v)*u))) =
    -(Complex.I • (w*(v*u))) := by
  simp only [mul_add,add_mul,mul_neg,smul_add,mul_smul_comm,smul_mul_assoc,mul_assoc]
  abel
end RIAProof
open RIAProof

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (H0 : H →L[ℂ] H) (hH0 : IsSelfAdjoint H0)
    (V : ℝ → H →L[ℂ] H) (T : ℝ) (hT : 0 ≤ T)
    (hVint : IntervalIntegrable V volume 0 T)
    (hVsa : ∀ t ∈ Set.Icc (0 : ℝ) T, IsSelfAdjoint (V t))
    (K : ℕ) (hK : 1 ≤ K) (hcond : IntegralCondition V T K)
    (hVS : ∫ t in (0 : ℝ)..T, V t * ria V t = 0)
    (J ι μ σ : ℝ)
    (hJ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖V t‖ ≤ J)
    (hι : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖iterInt V K t‖ ≤ ι)
    (hμ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖∫ s in (0 : ℝ)..t, V s * ria V s‖ ≤ μ)
    (hσ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖ria V t‖ ≤ σ)
    (U : ℝ → H →L[ℂ] H) (hU : IsEvolution H0 V T U) :
    ‖U T - freeEvol H0 T‖ ≤
      T * (2 * ‖H0‖) ^ K * ι + T * (2 * ‖H0‖ + J) * μ +
        T ^ 2 / 2 * J * (2 * ‖H0‖ + J) * σ := by
  let B := fun t => H0 + V t
  let G := fun t => B t * U t
  have u0 : U 0 = 1 := by simpa using hU.2 0 ⟨le_rfl,hT⟩
  have jc := (norm_nonneg _).trans (hJ 0 ⟨le_rfl,hT⟩)
  have sc := (norm_nonneg _).trans (hσ 0 ⟨le_rfl,hT⟩)
  have hb (t) (ht : t ∈ Icc 0 T) : ‖B t‖ ≤ ‖H0‖ + J :=
    (norm_add_le _ _).trans (add_le_add le_rfl (hJ t ht))
  have gi : IntervalIntegrable G volume 0 T := by
    have bi : IntervalIntegrable B volume 0 T := intervalIntegrable_const.add hVint
    exact bi.mul_continuousOn (by rw [uIcc_of_le hT]; exact hU.1)
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hU.1
  have gl := prim hT gi ((‖H0‖+J)*M) (fun t ht =>
    (norm_mul_le _ _).trans (mul_le_mul (hb t ht) (hm t ht) (norm_nonneg _) (by positivity)))
  have ul : Lip T U := by
    obtain ⟨k,hk⟩ := gl
    refine ⟨k,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
    intro x hx y hy
    rw [hU.2 x hx,hU.2 y hy,sub_sub_sub_cancel_left,← smul_sub,norm_smul,
      Complex.norm_I,one_mul,norm_sub_rev]
    exact lipschitzOnWith_iff_norm_sub_le.mp hk hx hy
  have ud : ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt U (-(Complex.I • G x)) x := by
    filter_upwards [gi.ae_hasDerivAt_integral,volume.ae_ne 0,volume.ae_ne T] with x hx a b
    intro m
    have h := hx (by rwa [uIcc_of_le hT]) 0 left_mem_uIcc
    apply ((h.const_smul Complex.I).const_sub 1).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (lt_of_le_of_ne m.1 (Ne.symm a)) (lt_of_le_of_ne m.2 b)] with y hy
    exact hU.2 y hy
  have ub := isom (B := B) ul u0 (fun t ht => hH0.add (hVsa t ht)) ud
  obtain ⟨wb,wl,wd⟩ := backwards H0 hH0 T
  let W := fun x => freeEvol H0 (T-x)
  let S := ria V
  let E := freeEvol H0
  have ez : E 0 = 1 := by simp [E,freeEvol]
  obtain ⟨eb,el,ed⟩ := forward H0 hH0 T
  have err (t : ℝ) (m : t ∈ Icc 0 T) : ‖U t - E t‖ ≤ J*t := by
    obtain ⟨bw,lw,dw⟩ := backwards H0 hH0 t
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl m.2
    have ltU : Lip t U := by
      obtain ⟨k,h⟩ := ul
      exact ⟨k,h.mono sub⟩
    have b := endpoint m.1 jc (lw.prod ltU) (by
      filter_upwards [ud] with x dx
      intro hx
      refine ⟨-(Complex.I • (freeEvol H0 (t-x) * (V x * U x))), ?_, ?_⟩
      · rw [← diffD _ H0]
        exact (dw x).mul (dx (sub hx))
      · rw [norm_neg,norm_smul,Complex.norm_I,one_mul]
        exact sandwich _ _ _ (bw x) (hJ x (sub hx)) (ub x (sub hx)))
    simpa only [sub_self,sub_zero,u0,mul_one,show freeEvol H0 0 = 1 from ez,one_mul] using b
  -- Separate the nonlinear remainder from the term propagated by free evolution.
  let R := fun x => W x * ((S x * B x - H0 * S x) * (U x - E x)) +
    W x * ((S x * V x) * E x)
  -- Q is the adjoint of the primitive in the hypothesis, so Q' = S V.
  let Y := fun t => V t * S t
  let Q := fun t => star (ria Y t)
  have yi : IntervalIntegrable Y volume 0 T := by
    obtain ⟨_,hs⟩ := prim hT hVint J hJ
    exact hVint.mul_continuousOn (by rw [uIcc_of_le hT]; exact hs.continuousOn)
  have ql : Lip T Q := by
    obtain ⟨k,h⟩ := prim hT yi (J*σ) (fun t m => (norm_mul_le _ _).trans
      (mul_le_mul (hJ t m) (hσ t m) (norm_nonneg _) jc))
    refine ⟨k,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
    intro x hx y hy
    unfold Q
    rw [← star_sub,norm_star]
    exact lipschitzOnWith_iff_norm_sub_le.mp h hx hy
  have qt : Q T = 0 := by
    have z : ria Y T = 0 := hVS
    simp [Q,z]
  have q0 : Q 0 = 0 := by simp [Q,ria]
  have mc := (norm_nonneg _).trans (hμ 0 ⟨le_rfl,hT⟩)
  let R' := fun x => W x * ((S x * B x - H0 * S x) * (U x - E x)) +
    W x * (D H0 (Q x) * E x)
  have rb (x : ℝ) (m : x ∈ Icc 0 T) :
      ‖R' x‖ ≤ J * (2 * ‖H0‖ + J) * σ * x + (2 * ‖H0‖ + J) * μ := by
    have sv : ‖D H0 (Q x)‖ ≤ (2 * ‖H0‖ + J) * μ := by
      have q : ‖Q x‖ ≤ μ := by unfold Q; rw [norm_star]; exact hμ x m
      have h : ‖D H0 (Q x)‖ ≤ 2 * ‖H0‖ * ‖Q x‖ := by
        simpa using D_bound H0 (Q x) 1
      exact h.trans (mul_le_mul (le_add_of_nonneg_right jc) q (norm_nonneg _) (by positivity))
    have c : ‖S x * B x - H0 * S x‖ ≤ (2 * ‖H0‖ + J) * σ := by
      apply (norm_sub_le _ _).trans
      apply (add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hσ x m) (hb x m) (norm_nonneg _) sc))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hσ x m) (norm_nonneg _)))).trans
      exact le_of_eq (by ring)
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ (sandwich _ _ _ (wb x) sv (eb x))
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul_of_nonneg_right (wb x) (norm_nonneg _)).trans
    rw [one_mul]
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul c (err x m) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  let Good := fun k : ℕ => ∃ F : ℝ → H →L[ℂ] H, Lip T F ∧ F 0 = E T ∧ F T = U T ∧
      ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt F
        (R x - Complex.I • (W x * ((D H0)^[k] (iterInt V k x) * E x))) x
  have base : Good 0 := by
    have sl := prim hT hVint J hJ
    have dl : Lip T (fun t => U t - E t) := by
      obtain ⟨k,h⟩ := ul
      obtain ⟨l,g⟩ := el
      exact ⟨_,h.sub g⟩
    have st : S T = 0 := hcond 1 le_rfl hK
    refine ⟨fun x => W x * (U x + Complex.I • (S x * (U x - E x))),
      wl.prod (combine ul (sl.prod dl)),?_,?_,?_⟩
    · simp [W,u0,ez,E,freeEvol]
    · simp [W,st,show freeEvol H0 0 = 1 from ez]
    filter_upwards [ud,hVint.ae_hasDerivAt_integral] with x dx ds
    intro m
    have du := dx m
    have dv : HasDerivAt S (V x) x := ds (by rwa [uIcc_of_le hT]) 0 left_mem_uIcc
    change HasDerivAt _ (R x - Complex.I • (W x * (V x * E x))) x
    unfold R B
    rw [← splitD]
    exact (wd x).mul (du.add ((dv.mul (du.sub (ed x))).const_smul Complex.I))
  have all (k : ℕ) (hk : k ≤ K) : Good k := by
    induction k with
    | zero => exact base
    | succ k ih =>
      exact step_path H0 hH0 V hT hVint J hJ K hcond R (E T) (U T) k hk (ih (by omega))
  obtain ⟨F,fl,f0,ft,fd⟩ := all K le_rfl
  have ic := (norm_nonneg _).trans (hι 0 ⟨le_rfl,hT⟩)
  let P := fun x => F x - W x * (Q x * E x)
  have pl : Lip T P := by
    obtain ⟨_,l⟩ := fl
    obtain ⟨_,r⟩ := wl.prod (ql.prod el)
    exact ⟨_,l.sub r⟩
  have pd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt P
      (R' x - Complex.I • (W x * ((D H0)^[K] (iterInt V K x) * E x))) x := by
    filter_upwards [fd,yi.ae_hasDerivAt_integral] with x dx dy
    intro m
    have dq : HasDerivAt Q (S x * V x) x := by
      have d : HasDerivAt (ria Y) (Y x) x := dy (by rwa [uIcc_of_le hT]) 0 left_mem_uIcc
      have eq : star (Y x) = S x * V x := by
        unfold Y
        rw [star_mul,(hVsa x m).star_eq,show star (S x) = S x from symS V hVsa x m]
      rw [← eq]
      exact d.star
    have d := (dx m).sub ((wd x).mul (dq.mul (ed x)))
    convert d using 1 <;> try rfl
    simp only [R',R,W,E,Pi.mul_apply,D_eq,mul_add,mul_sub,sub_mul,mul_neg,smul_sub,
      mul_smul_comm,smul_mul_assoc,mul_assoc]
    abel
  have final := affine (C := (2 * ‖H0‖)^K * ι + (2 * ‖H0‖ + J) * μ) (D := J * (2 * ‖H0‖ + J) * σ)
    hT (by positivity) (by positivity) pl (by
      filter_upwards [pd] with x dx
      intro m
      refine ⟨_,dx m, (norm_sub_le _ _).trans ?_⟩
      rw [norm_smul,Complex.norm_I,one_mul]
      have h := (D_bound H0 (iterInt V K x) K).trans
        (mul_le_mul_of_nonneg_left (hι x m) (by positivity))
      apply (add_le_add (rb x m) (sandwich _ _ _ (wb x) h (eb x))).trans
      exact le_of_eq (by ring))
  simp only [P,ft,f0,qt,q0,zero_mul,mul_zero,sub_zero] at final
  exact final.trans (le_of_eq (by ring))
