-- Prove2me | Definitions.hex_33.hex_2a.Def_EulerChunk3641_019a
-- name    : EulerChunk3641_019a
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:17:08.186668+00:00
-- url     : https://prove2.me/theorems/332a4617-ffff-55ff-ad4a-e7f728df947a
-- title:
--   EulerChunk3641_019a
-- statement:
--   EulerChunk3641_019a is the next chunk of the Euler equation development (POST-SEQUENCE row118, order idx134, pred 018g row117), importing only the published server module Def_EulerChunk3641_018g (sole L1 SERVER; PUBLISHED run507 2nd poll, job ba930826, tid 9c5e189d-c947-5d1b-bc52-3950546b57e0, server sha fb8a3a62 == posted) with complete sole-L1 header per keeper metadata (EXIT0 genuine Built, no repair needed). It carries the EulerChunkUnit sections verbatim from the canonical chunk_019a modulo imports (104 canonical imports stripped, body byte-identical from first section; metadata FULL64==disk recomputed fresh gate507). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_018g exactly as in 018g submit metadata run505; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate507 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_019a (4.9s) WALL 6.15s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted; scoped sandbox-clear), FULL64 recomputed fresh == keeper metadata handoffs/euler/019a-successor/metadata.json (14d27a66). Gate order ...018fb->018g->019a, one step per run.

import Definitions.hex_9c.hex_5e.Def_EulerChunk3641_018g

section EulerChunkUnit

/-! Source-scale Gevrey bounds for the actual globally constructed Picard
flow.  Only bounds on the given velocity jets and the small product BRT
are hypotheses; smoothness and all time-jet identities of the flow come
from its construction. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff BoundedContinuousFunction Interval

namespace EulerSmoothFlowGevrey

open EulerSmoothBanachFlow EulerGevreyFlowFinite EulerGevreyGeneratingDerivatives
  EulerVolterraConvolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] E) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] E) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] E)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] E)) := inferInstance

def velocityExtension (t : ℝ) (x : E) : E := A.field (projIcc 0 T hT t) x

omit [FiniteDimensional ℝ E] in
@[simp] theorem velocityExtension_apply (t : Icc (0 : ℝ) T) (x : E) :
    velocityExtension T hT A t x = A.field t x := by
  simp only [velocityExtension, projIcc_of_mem hT t.property]

omit [FiniteDimensional ℝ E] in
theorem velocityExtension_contDiff (t : ℝ) :
    ContDiff ℝ ∞ (velocityExtension T hT A t) := A.smooth _

omit [FiniteDimensional ℝ E] in
theorem velocityExtension_jet_bound (B R : ℝ)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (n : ℕ) (t : ℝ) (x : E) :
    ‖iteratedFDeriv ℝ n (velocityExtension T hT A t) x‖ ≤ B*R^n*(n.factorial : ℝ)^2 := by
  change ‖iteratedFDeriv ℝ n (A.field (projIcc 0 T hT t) : E → E) x‖ ≤ _
  rw [← A.jet_eq]
  exact ((A.jet n (projIcc 0 T hT t)).norm_coe_le_norm x).trans
    (((A.jet n).norm_coe_le_norm _).trans (hb n))

theorem composition_jet_hasDerivWithinAt (n : ℕ) (x : E) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => iteratedFDeriv ℝ n (displacement T hT A s) x)
      (iteratedFDeriv ℝ n (velocityExtension T hT A t ∘ (id+displacement T hT A t)) x)
      (Icc 0 T) t := by
  have he : velocityExtension T hT A t ∘ (id+displacement T hT A t) =
      fun y => A.field ⟨t,ht⟩ (y+displacement T hT A t y) := by
    funext y
    exact velocityExtension_apply T hT A ⟨t,ht⟩ _
  rw [he]
  exact displacement_jet_hasDerivWithinAt T hT A n x ⟨t,ht⟩

theorem composition_jet_continuous (n : ℕ) (x : E) :
    ContinuousOn (fun t => iteratedFDeriv ℝ n
      (velocityExtension T hT A t ∘ (id+displacement T hT A t)) x) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : Icc (0 : ℝ) T => iteratedFDeriv ℝ n
    (velocityExtension T hT A t ∘ (id+displacement T hT A t)) x)
  have he : (fun t : Icc (0 : ℝ) T => iteratedFDeriv ℝ n
      (velocityExtension T hT A t ∘ (id+displacement T hT A t)) x) =
      fun t : Icc (0 : ℝ) T => iteratedFDeriv ℝ n
        (fun y => A.field t (y+displacement T hT A t y)) x := by
    funext t
    congr 1
    funext y
    exact velocityExtension_apply T hT A t _
  rw [he]
  exact velocity_jet_continuous T hT A n x

/-- A finite generating sum for the actual constructed flow, with a
cutoff-independent radius and coefficient. -/
theorem constructed_generating_sum_bound (B R : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (N : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) :
    derivativeSum (displacement T hT A t) N ((4*R)⁻¹) x ≤ B*t := by
  apply flow_generating_sum_bound_of_jet_derivative
    (displacement T hT A) (velocityExtension T hT A) N T B R hT hB hR hsmall
    (fun s _ => (displacement_contDiff T hT A s).of_le ENat.LEInfty.out)
    (fun s _ => (velocityExtension_contDiff T hT A s).of_le ENat.LEInfty.out)
    (displacement_zero T hT A) _ _ _ t ht x
  · exact fun s _ y n _ => velocityExtension_jet_bound T hT A B R hb n s y
  · exact fun n _ s hs y => composition_jet_hasDerivWithinAt T hT A n y s hs
  · exact fun n _ y => composition_jet_continuous T hT A n y

theorem displacement_positive_bound (B R : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) :
    ‖iteratedFDeriv ℝ n (displacement T hT A t) x‖ ≤
      B*t*(4*R)^n*(n.factorial : ℝ)^2 := by
  exact derivative_bound_of_generating_sum (displacement T hT A t) n n R (B*t) x hR
    (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
    (constructed_generating_sum_bound T hT A B R hB hR hsmall hb n t ht x)

/-- Order zero uses direct integration of the actual velocity. -/
theorem displacement_zero_bound (B R : ℝ)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) :
    ‖iteratedFDeriv ℝ 0 (displacement T hT A t) x‖ ≤ B*t := by
  let v := fun s => velocityExtension T hT A s ∘ (id+displacement T hT A s)
  have he := jet_integral_of_hasDerivWithinAt (displacement T hT A) v 0 T
    (displacement_zero T hT A)
    (fun s hs y => composition_jet_hasDerivWithinAt T hT A 0 y s hs)
    (composition_jet_continuous T hT A 0) t ht x
  rw [he]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  have hc := ((composition_jet_continuous T hT A 0 x).mono
    (Icc_subset_Icc_right ht.2)).norm
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (hc.intervalIntegrable_of_Icc ht.1) intervalIntegrable_const
    (g := fun _ : ℝ => B) (fun s _ => by
      change ‖iteratedFDeriv ℝ 0 (v s) x‖ ≤ B
      rw [norm_iteratedFDeriv_zero]
      change ‖velocityExtension T hT A s (x+displacement T hT A s x)‖ ≤ B
      have hz := velocityExtension_jet_bound T hT A B R hb 0 s
        (x+displacement T hT A s x)
      simpa only [norm_iteratedFDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
        one_pow, mul_one] using hz)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hi

/-- Source-only all-order spatial estimate for the actual Picard flow
displacement.  It includes order zero and is linear in B*t. -/
theorem displacement_bound (B R : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) :
    ‖iteratedFDeriv ℝ n (displacement T hT A t) x‖ ≤
      B*t*(4*R)^n*(n.factorial : ℝ)^2 := by
  by_cases hn : n = 0
  · subst n
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using
      displacement_zero_bound T hT A B R hb t ht x
  · exact displacement_positive_bound T hT A B R hB hR hsmall hb n (Nat.pos_of_ne_zero hn) t ht x

end EulerSmoothFlowGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! Polynomial-radius bounds for the velocity and material acceleration
of the constructed flow.  The second expression is literally
`(A₁ + D A · A) ∘ Φ`; identifying A₁ as the time derivative is a separate
qualitative chain rule, not an assumption about its size. -/

noncomputable section

open Set
open scoped ContDiff BoundedContinuousFunction

namespace EulerSmoothFlowGevrey

open EulerSmoothBanachFlow EulerGevreyGeneratingDerivatives
  EulerGevreyComposition EulerGevrey EulerOperatorGevreyCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] E) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] E) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] E)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] E)) := inferInstance

def flowRadius (B R T S : ℝ) : ℝ := (4*R+1)*((1+B*T)*S+2)

omit [FiniteDimensional ℝ E] in
theorem field_jet_bound (B R : ℝ)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (n : ℕ) (t : Icc (0 : ℝ) T) (x : E) :
    ‖iteratedFDeriv ℝ n (A.field t : E → E) x‖ ≤ B*R^n*(n.factorial : ℝ)^2 := by
  rw [← A.jet_eq]
  exact ((A.jet n t).norm_coe_le_norm x).trans
    (((A.jet n).norm_coe_le_norm t).trans (hb n))

theorem forward_positive_bound (B R : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (n : ℕ) (hn : 0 < n) (t : Icc (0 : ℝ) T) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => (flowData T hT A).forward t y) x‖ ≤
      (1+B*T)*(4*R+1)^n*(n.factorial : ℝ)^2 := by
  have he : (fun y => (flowData T hT A).forward t y) = id+displacement T hT A t := by
    funext y
    change (flowData T hT A).forward t y = y+displacement T hT A t y
    rw [displacement_eq]
    abel
  rw [he, iteratedFDeriv_add_apply contDiffAt_id
    ((displacement_contDiff T hT A t).contDiffAt.of_le ENat.LEInfty.out)]
  have hi : ‖iteratedFDeriv ℝ n (id : E → E) x‖ ≤ 1 := by
    have h := norm_iteratedFDeriv_id_le n hn x
    split_ifs at h <;> linarith
  let W := (4*R+1)^n*(n.factorial : ℝ)^2
  have hfact : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  have hW : 1 ≤ W := by
    have hp : (1 : ℝ) ≤ (4*R+1)^n := one_le_pow₀ (by linarith)
    have hf : (1 : ℝ) ≤ (n.factorial : ℝ)^2 := by nlinarith
    calc
      (1 : ℝ) = 1*1 := by ring
      _ ≤ W := mul_le_mul hp hf (by norm_num) (by positivity)
  have hdisp : ‖iteratedFDeriv ℝ n (displacement T hT A t) x‖ ≤ B*T*W := by
    have htB : B*(t : ℝ) ≤ B*T := mul_le_mul_of_nonneg_left t.property.2 hB
    have hp : (4*R)^n ≤ (4*R+1)^n := pow_le_pow_left₀ (by positivity) (by linarith) n
    have hm := mul_le_mul htB hp (pow_nonneg (show 0 ≤ 4*R by positivity) n) (mul_nonneg hB hT)
    have hs := mul_le_mul_of_nonneg_right hm (sq_nonneg (n.factorial : ℝ))
    exact (displacement_positive_bound T hT A B R hB hR hsmall hb n hn t t.property x).trans
      (hs.trans_eq (by dsimp [W]; ring))
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (id : E → E) x‖+
        ‖iteratedFDeriv ℝ n (displacement T hT A t) x‖ := norm_add_le _ _
    _ ≤ 1+B*T*W := add_le_add hi hdisp
    _ ≤ W+B*T*W := add_le_add hW le_rfl
    _ = _ := by dsimp [W]; ring

def materialVelocity (t : Icc (0 : ℝ) T) (x : E) : E :=
  A.field t ((flowData T hT A).forward t x)

theorem materialVelocity_bound (B R : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (n : ℕ) (t : Icc (0 : ℝ) T) (x : E) :
    ‖iteratedFDeriv ℝ n (materialVelocity T hT A t) x‖ ≤
      B*(flowRadius B R T R)^n*(n.factorial : ℝ)^2 := by
  apply norm_iteratedFDeriv_comp_gevrey
    (fun y => (flowData T hT A).forward t y) (A.field t : E → E)
    (forward_contDiff T hT A t) (A.smooth t)
    B (1+B*T) (4*R+1) R hB (by positivity) (by positivity) hR.le
  · intro j y
    exact field_jet_bound T A B R hb j t y
  · intro j hj y
    exact forward_positive_bound T hT A B R hB hR hsmall hb j hj t y

def accelerationField (A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)
    (t : Icc (0 : ℝ) T) (x : E) : E :=
  A₁.field t x + fderiv ℝ (A.field t : E → E) x (A.field t x)

omit [FiniteDimensional ℝ E] in
theorem accelerationField_contDiff (A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)
    (t : Icc (0 : ℝ) T) : ContDiff ℝ ∞ (accelerationField T A A₁ t) :=
  (A₁.smooth t).add (((A.smooth t).fderiv_right (m := ∞) (by simp)).clm_apply (A.smooth t))

omit [FiniteDimensional ℝ E] in
theorem accelerationField_bound (A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)
    (B R B₁ R₁ : ℝ) (hB : 0 ≤ B) (hR : 0 < R) (hB₁ : 0 ≤ B₁) (hR₁ : 0 ≤ R₁)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (hb₁ : ∀ n, ‖A₁.jet n‖ ≤ B₁*R₁^n*(n.factorial : ℝ)^2)
    (n : ℕ) (t : Icc (0 : ℝ) T) (x : E) :
    ‖iteratedFDeriv ℝ n (accelerationField T A A₁ t) x‖ ≤
      (B₁+3*B^2*R)*majorant (4*R+R₁) 0 n := by
  have hS : 0 ≤ 4*R+R₁ := by positivity
  have hA (j : ℕ) (y : E) : ‖iteratedFDeriv ℝ j (A.field t : E → E) y‖ ≤
      B*majorant (4*R+R₁) 0 j := by
    have hh := field_jet_bound T A B R hb j t y
    apply hh.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (majorant_radius_mono R (4*R+R₁) hR.le (by linarith) 0 j) hB
  have hA₁ (j : ℕ) (y : E) : ‖iteratedFDeriv ℝ j (A₁.field t : E → E) y‖ ≤
      B₁*majorant (4*R+R₁) 0 j := by
    have hh := field_jet_bound T A₁ B₁ R₁ hb₁ j t y
    apply hh.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (majorant_radius_mono R₁ (4*R+R₁) hR₁ (by linarith) 0 j) hB₁
  have hDA (j : ℕ) (y : E) : ‖iteratedFDeriv ℝ j (fderiv ℝ (A.field t : E → E)) y‖ ≤
      (B*R)*majorant (4*R+R₁) 0 j := by
    rw [norm_iteratedFDeriv_fderiv]
    have hh := field_jet_bound T A B R hb (j+1) t y
    calc
      _ ≤ B*majorant R 1 j := by simpa only [majorant, mul_assoc] using hh
      _ ≤ B*(R*majorant (4*R) 0 j) :=
        mul_le_mul_of_nonneg_left (majorant_one_le_radius_four R hR.le j) hB
      _ ≤ (B*R)*majorant (4*R+R₁) 0 j := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (majorant_radius_mono (4*R) (4*R+R₁) (by positivity) (by linarith) 0 j)
          (mul_nonneg hB hR.le)
  have hprod := clm_apply_bound (fderiv ℝ (A.field t : E → E)) (A.field t)
    ((A.smooth t).fderiv_right (m := ∞) (by simp)) (A.smooth t)
    (4*R+R₁) (B*R) B hS (mul_nonneg hB hR.le) hB 0 0 hDA hA
  have he := add_bound (A₁.field t : E → E)
    (fun y => fderiv ℝ (A.field t : E → E) y (A.field t y))
    (A₁.smooth t) (((A.smooth t).fderiv_right (m := ∞) (by simp)).clm_apply (A.smooth t))
    (4*R+R₁) B₁ (3*(B*R)*B) 0 hA₁ hprod n x
  have hconst : B₁+3*(B*R)*B = B₁+3*B^2*R := by ring
  change ‖iteratedFDeriv ℝ n (fun y => A₁.field t y+
    fderiv ℝ (A.field t : E → E) y (A.field t y)) x‖ ≤ _
  simpa only [hconst] using he

def materialAcceleration (A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)
    (t : Icc (0 : ℝ) T) (x : E) : E :=
  accelerationField T A A₁ t ((flowData T hT A).forward t x)

theorem materialAcceleration_bound (A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)
    (B R B₁ R₁ : ℝ) (hB : 0 ≤ B) (hR : 0 < R) (hB₁ : 0 ≤ B₁) (hR₁ : 0 ≤ R₁)
    (hsmall : B*R*T ≤ 1/8)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (hb₁ : ∀ n, ‖A₁.jet n‖ ≤ B₁*R₁^n*(n.factorial : ℝ)^2)
    (n : ℕ) (t : Icc (0 : ℝ) T) (x : E) :
    ‖iteratedFDeriv ℝ n (materialAcceleration T hT A A₁ t) x‖ ≤
      (B₁+3*B^2*R)*(flowRadius B R T (4*R+R₁))^n*(n.factorial : ℝ)^2 := by
  apply norm_iteratedFDeriv_comp_gevrey
    (fun y => (flowData T hT A).forward t y) (accelerationField T A A₁ t)
    (forward_contDiff T hT A t) (accelerationField_contDiff T A A₁ t)
    (B₁+3*B^2*R) (1+B*T) (4*R+1) (4*R+R₁)
    (by positivity) (by positivity) (by positivity) (by positivity)
  · intro j y
    simpa only [majorant, Nat.add_zero, mul_assoc] using
      accelerationField_bound T A A₁ B R B₁ R₁ hB hR hB₁ hR₁ hb hb₁ j t y
  · intro j hj y
    exact forward_positive_bound T hT A B R hB hR hsmall hb j hj t y

end EulerSmoothFlowGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! A continuous Banach-valued path has its strong time derivative once
that derivative is continuous and is verified through a separating family
of bounded linear observations. The proof reconstructs the actual Bochner
primitive and does not infer strong convergence from pointwise convergence. -/

noncomputable section

namespace EulerSeparatingTimeDerivative

open Set MeasureTheory EulerVolterraConvolution EulerContinuousTimeIntegral
open scoped Topology

variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (T : ℝ) (hT : 0 ≤ T) (f g : C(Icc (0 : ℝ) T,E))
  (L : I → E →L[ℝ] F)
  (hsep : Function.Injective (fun u : E => fun i : I => L i u))
  (hd : ∀ i t (ht : t ∈ Ioo 0 T),
    HasDerivAt (fun r => L i (extendPath T hT f r)) (L i (g ⟨t,ht.1.le,ht.2.le⟩)) t)

include hsep hd in
theorem eq_initial_add_integral (t : Icc (0 : ℝ) T) :
    f t = f ⟨0,le_rfl,hT⟩ + integral T hT g t := by
  apply hsep
  funext i
  change L i (f t) = L i (f ⟨0,le_rfl,hT⟩ + integral T hT g t)
  have hc : Continuous (fun r => L i (extendPath T hT f r)) :=
    (L i).continuous.comp (extendPath_continuous T hT f)
  have hg : Continuous (fun r => L i (extendPath T hT g r)) :=
    (L i).continuous.comp (extendPath_continuous T hT g)
  have hobs : L i (integral T hT g t) = L i (f t)-L i (f ⟨0,le_rfl,hT⟩) := by
    rw [integral_apply, realIntegral,
      ← (L i).intervalIntegral_comp_comm ((extendPath_continuous T hT g).intervalIntegrable 0 t)]
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
      hc.continuousOn (f' := fun r => L i (extendPath T hT g r))
      (fun r hr => by
        have hrT : r ∈ Ioo 0 T := ⟨hr.1,hr.2.trans_le t.property.2⟩
        simpa only [extendPath,projIcc_of_mem hT ⟨hrT.1.le,hrT.2.le⟩]
          using hd i r hrT)
      (hg.intervalIntegrable 0 t)
    simpa only [extendPath,projIcc_of_mem hT t.property,
      projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)] using he
  rw [map_add,hobs]
  abel

include hsep hd in
theorem hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT f) (g t) (Icc (0 : ℝ) T) t := by
  have hp : HasDerivWithinAt
      (fun r => f ⟨0,le_rfl,hT⟩+realIntegral T hT g r) (g t) (Icc (0 : ℝ) T) t := by
    have hp := (realIntegral_hasDerivAt T hT g t).const_add (f ⟨0,le_rfl,hT⟩)
    rw [show extendPath T hT g t = g t from by
      simp only [extendPath,projIcc_of_mem hT t.property]] at hp
    exact hp.hasDerivWithinAt
  apply hp.congr_of_mem _ t.property
  intro r hr
  simpa only [extendPath,projIcc_of_mem hT hr,integral_apply] using
    eq_initial_add_integral T hT f g L hsep hd ⟨r,hr⟩

include hsep hd in
theorem hasDerivAt (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT f) (g ⟨t,ht.1.le,ht.2.le⟩) t :=
  (hasDerivWithinAt T hT f g L hsep hd ⟨t,ht.1.le,ht.2.le⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

end EulerSeparatingTimeDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual acceleration of the constructed nonlinear flow is the
material derivative of its velocity, including the one-sided endpoint
identities. All coefficient time derivatives are literal hypotheses. -/

noncomputable section


open scoped ContDiff Topology

namespace EulerSmoothBanachFlow

open Set Filter EulerVolterraConvolution EulerContinuousTimeIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)

def accelerationFamily (x : E) : C(Icc (0 : ℝ) T,E) :=
  A₁.superposition (pathFamily T hT A x) +
    multiplier (A.derivative.superposition (pathFamily T hT A x)) (velocityFamily T hT A x)

theorem accelerationFamily_apply (x : E) (t : Icc (0 : ℝ) T) :
    accelerationFamily T hT A A₁ x t =
      A₁.field t ((flowData T hT A).forward t x) +
        fderiv ℝ (A.field t : E → E) ((flowData T hT A).forward t x)
          (A.field t ((flowData T hT A).forward t x)) := by
  change A₁.field t ((flowData T hT A).forward t x) +
    A.derivativeField t ((flowData T hT A).forward t x)
      (A.field t ((flowData T hT A).forward t x)) = _
  rw [A.derivativeField_eq]

theorem pathFamily_time_derivative (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (pathFamily T hT A x))
      (velocityFamily T hT A x t) (Icc (0 : ℝ) T) t := by
  apply (pathFamily_hasDerivWithinAt T hT A x t).congr_of_mem _ t.property
  intro s hs
  simp only [extendPath, projIcc_of_mem hT hs, pathFamily_apply]

theorem velocityFamily_time_derivative_interior
    (htime : SmoothTimeField.TimeDerivative T hT A A₁)
    (x : E) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT (velocityFamily T hT A x))
      (accelerationFamily T hT A A₁ x ⟨t,ht.1.le,ht.2.le⟩) t := by
  have hf := (pathFamily_time_derivative T hT A x ⟨t,ht.1.le,ht.2.le⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  have hd := SmoothTimeField.realField_hasFDerivAt T hT A A₁ htime t ht
    (extendPath T hT (pathFamily T hT A x) t)
  have h := hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hf)
  convert h using 1
  · rfl
  · simp only [SmoothTimeField.jointDerivative, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    simp only [SmoothTimeField.realField, extendPath,
      projIcc_of_mem hT ⟨ht.1.le,ht.2.le⟩]
    rfl

theorem velocityFamily_time_derivative
    (htime : SmoothTimeField.TimeDerivative T hT A A₁)
    (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (velocityFamily T hT A x))
      (accelerationFamily T hT A A₁ x t) (Icc (0 : ℝ) T) t := by
  apply EulerSeparatingTimeDerivative.hasDerivWithinAt T hT
    (velocityFamily T hT A x) (accelerationFamily T hT A A₁ x)
    (fun _ : Unit => ContinuousLinearMap.id ℝ E)
  · intro u v h
    exact congrFun h ()
  · intro _ s hs
    exact velocityFamily_time_derivative_interior T hT A A₁ htime x s hs

theorem forward_second_time_derivative
    (htime : SmoothTimeField.TimeDerivative T hT A A₁)
    (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => deriv (fun r => (flowData T hT A).forward r x) s)
      (accelerationFamily T hT A A₁ x t) (Icc (0 : ℝ) T) t := by
  apply (velocityFamily_time_derivative T hT A A₁ htime x t).congr_of_mem _ t.property
  intro s hs
  rw [((flowData T hT A).forward_hasDerivAt s x).deriv]
  change (flowData T hT A).velocity s ((flowData T hT A).forward s x) =
    velocityFamily T hT A x (projIcc 0 T hT s)
  rw [projIcc_of_mem hT hs]
  exact EulerBoundedLipschitzFlow.ofTimeInterval_velocity T hT A.field
    ‖A.derivative.field‖₊ (velocity_lipschitz T A) ⟨s,hs⟩ _

end EulerSmoothBanachFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! A physical label dilation of a smooth velocity has the conjugate
actual flow. Displacement, material velocity and material acceleration
are the literal dilations of the corresponding original fields. -/

noncomputable section

namespace EulerSmoothBanachFlow

open Set ContinuousLinearMap MeasureTheory EulerSmoothFlowGevrey
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E) (ell : ℝ)

def scaledCoefficient : SmoothTimeField (Icc (0 : ℝ) T) E E :=
  (A.precompLinear (ell⁻¹ • ContinuousLinearMap.id ℝ E)).map (ell • ContinuousLinearMap.id ℝ E)

@[simp] theorem scaledCoefficient_apply (t : Icc (0 : ℝ) T) (x : E) :
    (scaledCoefficient T A ell).field t x = ell • A.field t (ell⁻¹ • x) := rfl

theorem scaledCoefficient_timeDerivative
    (A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)
    (htime : SmoothTimeField.TimeDerivative T hT A A₁) :
    SmoothTimeField.TimeDerivative T hT (scaledCoefficient T A ell) (scaledCoefficient T A₁ ell) :=
  (htime.precompLinear (ell⁻¹ • ContinuousLinearMap.id ℝ E)).map (ell • ContinuousLinearMap.id ℝ E)

variable [FiniteDimensional ℝ E]

theorem scaled_flow_eq (hell : ell ≠ 0) (s t : ℝ) (x : E) :
    (flowData T hT (scaledCoefficient T A ell)).flow s t x =
      ell • (flowData T hT A).flow s t (ell⁻¹ • x) := by
  let V := flowData T hT (scaledCoefficient T A ell)
  have hd (r : ℝ) : HasDerivAt (fun q => ell • (flowData T hT A).flow s q (ell⁻¹ • x))
      (V.velocity r (ell • (flowData T hT A).flow s r (ell⁻¹ • x))) r := by
    have h := ((flowData T hT A).flow_hasDerivAt s r (ell⁻¹ • x)).const_smul ell
    convert h using 1
    · rfl
    · change ell • A.field (projIcc 0 T hT r)
        (ell⁻¹ • (ell • (flowData T hT A).flow s r (ell⁻¹ • x))) = _
      simp only [smul_smul,inv_mul_cancel₀ hell,one_smul]
      rfl
  have hi : ell • (flowData T hT A).flow s s (ell⁻¹ • x) = x := by
    simp only [EulerBoundedLipschitzFlow.Data.flow_initial,smul_smul,mul_inv_cancel₀ hell,one_smul]
  exact (congrFun (V.flow_unique s x _ hd hi) t).symm

theorem scaled_displacement_eq (hell : ell ≠ 0) (t : Icc (0 : ℝ) T) (x : E) :
    displacement T hT (scaledCoefficient T A ell) t x =
      ell • displacement T hT A t (ell⁻¹ • x) := by
  rw [displacement_eq,displacement_eq]
  change (flowData T hT (scaledCoefficient T A ell)).flow 0 t x-x = _
  rw [scaled_flow_eq T hT A ell hell,smul_sub,smul_smul,mul_inv_cancel₀ hell,one_smul]
  rfl

theorem scaled_materialVelocity_eq (hell : ell ≠ 0) (t : Icc (0 : ℝ) T) (x : E) :
    materialVelocity T hT (scaledCoefficient T A ell) t x =
      ell • materialVelocity T hT A t (ell⁻¹ • x) := by
  unfold materialVelocity
  rw [scaledCoefficient_apply]
  change ell • A.field t (ell⁻¹ • (flowData T hT (scaledCoefficient T A ell)).flow 0 t x) = _
  rw [scaled_flow_eq T hT A ell hell,smul_smul,inv_mul_cancel₀ hell,one_smul]
  rfl

omit [FiniteDimensional ℝ E] in
theorem scaledCoefficient_fderiv (hell : ell ≠ 0) (t : Icc (0 : ℝ) T) (x : E) :
    fderiv ℝ ((scaledCoefficient T A ell).field t : E → E) x =
      fderiv ℝ (A.field t : E → E) (ell⁻¹ • x) := by
  have h := ((((A.smooth t).differentiable (by simp) (ell⁻¹ • x)).hasFDerivAt).comp x
    ((ell⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt)).const_smul ell
  change HasFDerivAt (fun y => ell • A.field t (ell⁻¹ • y)) _ x at h
  change fderiv ℝ (fun y => ell • A.field t (ell⁻¹ • y)) x = _
  rw [h.fderiv]
  ext v
  simp only [FunLike.coe_smul,Pi.smul_apply,comp_apply,id_apply,map_smul,smul_smul,mul_inv_cancel₀ hell,one_smul]

omit [FiniteDimensional ℝ E] in
theorem scaled_accelerationField_eq
    (A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E) (hell : ell ≠ 0)
    (t : Icc (0 : ℝ) T) (x : E) :
    accelerationField T (scaledCoefficient T A ell) (scaledCoefficient T A₁ ell) t x =
      ell • accelerationField T A A₁ t (ell⁻¹ • x) := by
  simp only [accelerationField,scaledCoefficient_apply,scaledCoefficient_fderiv T A ell hell,
    map_smul,smul_add]

theorem scaled_materialAcceleration_eq
    (A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E) (hell : ell ≠ 0)
    (t : Icc (0 : ℝ) T) (x : E) :
    materialAcceleration T hT (scaledCoefficient T A ell) (scaledCoefficient T A₁ ell) t x =
      ell • materialAcceleration T hT A A₁ t (ell⁻¹ • x) := by
  unfold materialAcceleration
  rw [scaled_accelerationField_eq T A ell A₁ hell]
  change ell • accelerationField T A A₁ t
    (ell⁻¹ • (flowData T hT (scaledCoefficient T A ell)).flow 0 t x) = _
  rw [scaled_flow_eq T hT A ell hell,smul_smul,inv_mul_cancel₀ hell,one_smul]
  rfl

omit [FiniteDimensional ℝ E] in
theorem scaledCoefficient_trace_zero (hell : ell ≠ 0)
    (hdiv : ∀ t x, LinearMap.trace ℝ E (fderiv ℝ (A.field t : E → E) x).toLinearMap=0)
    (t : Icc (0 : ℝ) T) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ ((scaledCoefficient T A ell).field t : E → E) x).toLinearMap=0 := by
  rw [scaledCoefficient_fderiv T A ell hell]
  exact hdiv t _

end EulerSmoothBanachFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! The true physical graph flow and its first two time derivatives.
The change of labels is an actual ODE conjugacy, and the resulting
three-dimensional flow preserves ordinary Lebesgue volume. -/

noncomputable section

namespace EulerGraphInvariantFlow

open Set MeasureTheory ContinuousLinearMap EulerLiftedGradientSpace EulerSmoothBanachFlow
  EulerSmoothFlowGevrey
open scoped ContDiff

variable (k : ℝ) (m : Vector3) (T : ℝ) (hT : 0 ≤ T)
  (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)
  (hgraph : ∀ t z, graphConstraint k m (A.field t z)=0)

include hgraph in
theorem graph_materialVelocity_eq (t : Icc (0 : ℝ) T) (x : Vector3) :
    materialVelocity T hT (graphCoefficient k m T A) t x =
      (materialVelocity T hT A t (graphLinear k m x)).1 := by
  change (A.field t (graphLinear k m
    ((flowData T hT (graphCoefficient k m T A)).flow 0 t x))).1 = _
  rw [← graph_flow_cover k m T hT A hgraph]
  rfl

include hgraph in
theorem graph_accelerationField_eq (t : Icc (0 : ℝ) T) (x : Vector3) :
    accelerationField T (graphCoefficient k m T A) (graphCoefficient k m T A₁) t x =
      (accelerationField T A A₁ t (graphLinear k m x)).1 := by
  let J := graphLinear k m
  let L := fst ℝ Vector3 ℝ
  have hd := (L.hasFDerivAt.comp x
    (((A.smooth t).differentiable (by simp) (J x)).hasFDerivAt.comp x J.hasFDerivAt)).fderiv
  change fderiv ℝ ((graphCoefficient k m T A).field t : Vector3 → Vector3) x =
    L.comp ((fderiv ℝ (A.field t : LiftTangent → LiftTangent) (J x)).comp J) at hd
  have hval : J (A.field t (J x)).1 = A.field t (J x) := by
    apply Prod.ext
    · rfl
    · exact (sub_eq_zero.mp (hgraph t (J x))).symm
  change (A₁.field t (J x)).1+
    fderiv ℝ ((graphCoefficient k m T A).field t : Vector3 → Vector3) x (A.field t (J x)).1 = _
  rw [hd,comp_apply,comp_apply,hval]
  rfl

include hgraph in
theorem graph_materialAcceleration_eq (t : Icc (0 : ℝ) T) (x : Vector3) :
    materialAcceleration T hT (graphCoefficient k m T A) (graphCoefficient k m T A₁) t x =
      (materialAcceleration T hT A A₁ t (graphLinear k m x)).1 := by
  unfold materialAcceleration
  rw [graph_accelerationField_eq k m T A A₁ hgraph]
  change (accelerationField T A A₁ t (graphLinear k m
    ((flowData T hT (graphCoefficient k m T A)).flow 0 t x))).1 = _
  rw [← graph_flow_cover k m T hT A hgraph]
  rfl

def physicalCoefficient (ell : ℝ) : SmoothTimeField (Icc (0 : ℝ) T) Vector3 Vector3 :=
  scaledCoefficient T (graphCoefficient k m T A) ell

@[simp] theorem physicalCoefficient_apply (ell : ℝ) (t : Icc (0 : ℝ) T) (x : Vector3) :
    (physicalCoefficient k m T A ell).field t x = ell • (A.field t (graphLinear k m (ell⁻¹ • x))).1 := rfl

theorem physicalCoefficient_timeDerivative (ell : ℝ)
    (htime : SmoothTimeField.TimeDerivative T hT A A₁) :
    SmoothTimeField.TimeDerivative T hT (physicalCoefficient k m T A ell)
      (physicalCoefficient k m T A₁ ell) :=
  scaledCoefficient_timeDerivative T hT (graphCoefficient k m T A) ell
    (graphCoefficient k m T A₁) (graphCoefficient_timeDerivative k m T hT A A₁ htime)

include hgraph in
theorem physical_flow_eq (ell : ℝ) (hell : ell ≠ 0) (s t : ℝ) (x : Vector3) :
    (flowData T hT (physicalCoefficient k m T A ell)).flow s t x =
      ell • ((flowData T hT A).flow s t (graphLinear k m (ell⁻¹ • x))).1 := by
  rw [physicalCoefficient,scaled_flow_eq T hT (graphCoefficient k m T A) ell hell]
  rw [← graph_flow_eq k m T hT A hgraph]
  rfl

include hgraph in
theorem physical_displacement_eq (ell : ℝ) (hell : ell ≠ 0)
    (t : Icc (0 : ℝ) T) (x : Vector3) :
    displacement T hT (physicalCoefficient k m T A ell) t x =
      ell • (displacement T hT A t (graphLinear k m (ell⁻¹ • x))).1 := by
  rw [physicalCoefficient,scaled_displacement_eq T hT (graphCoefficient k m T A) ell hell,
    ← graph_displacement_eq k m T hT A hgraph]

include hgraph in
theorem physical_materialVelocity_eq (ell : ℝ) (hell : ell ≠ 0)
    (t : Icc (0 : ℝ) T) (x : Vector3) :
    materialVelocity T hT (physicalCoefficient k m T A ell) t x =
      ell • (materialVelocity T hT A t (graphLinear k m (ell⁻¹ • x))).1 := by
  rw [physicalCoefficient,scaled_materialVelocity_eq T hT (graphCoefficient k m T A) ell hell,
    graph_materialVelocity_eq k m T hT A hgraph]

include hgraph in
theorem physical_materialAcceleration_eq (ell : ℝ) (hell : ell ≠ 0)
    (t : Icc (0 : ℝ) T) (x : Vector3) :
    materialAcceleration T hT (physicalCoefficient k m T A ell) (physicalCoefficient k m T A₁ ell) t x =
      ell • (materialAcceleration T hT A A₁ t (graphLinear k m (ell⁻¹ • x))).1 := by
  rw [physicalCoefficient,physicalCoefficient,
    scaled_materialAcceleration_eq T hT (graphCoefficient k m T A) ell
      (graphCoefficient k m T A₁) hell,graph_materialAcceleration_eq k m T hT A A₁ hgraph]

variable (hdiv : ∀ t z,
  LinearMap.trace ℝ LiftTangent (fderiv ℝ (A.field t : LiftTangent → LiftTangent) z).toLinearMap=0)

include hgraph hdiv in
theorem physicalCoefficient_trace_zero (ell : ℝ) (hell : ell ≠ 0)
    (t : Icc (0 : ℝ) T) (x : Vector3) :
    LinearMap.trace ℝ Vector3
      (fderiv ℝ ((physicalCoefficient k m T A ell).field t : Vector3 → Vector3) x).toLinearMap=0 :=
  scaledCoefficient_trace_zero T (graphCoefficient k m T A) ell hell
    (graphCoefficient_trace_zero k m T A hgraph hdiv) t x

include hgraph hdiv in
theorem physical_forward_measurePreserving (ell : ℝ) (hell : ell ≠ 0) (t : Icc (0 : ℝ) T) :
    MeasurePreserving ((flowData T hT (physicalCoefficient k m T A ell)).forward t) volume volume := by
  exact forward_measurePreserving T hT (physicalCoefficient k m T A ell)
    (physicalCoefficient_trace_zero k m T A hgraph hdiv ell hell) volume t

end EulerGraphInvariantFlow
end
end EulerChunkUnit


