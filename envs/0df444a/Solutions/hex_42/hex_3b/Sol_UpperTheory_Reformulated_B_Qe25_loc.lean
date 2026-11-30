-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Qe25.loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:23:24.59881+00:00
-- url     : https://prove2.me/submissions/a3cda807-d559-40ed-bb21-8ccce22f8cf1

import Mathlib
import Definitions.hex_6d.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlgebraSmulCommClassComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
private theorem UpperTheory.Reformulated.B.Qe25.gauge_eq (k r : ℕ) (c : Fin r → ℂ) :
    UpperTheory.Reformulated.B.Qe25.gaugeF k r c =
      ((∏ a : Fin r, ‖c a‖ ^ (UpperTheory.Reformulated.B.Qe25.Mdim k r a - 1) : ℝ) : ℂ) := by
  simp [UpperTheory.Reformulated.B.Qe25.gaugeF, UpperTheory.Reformulated.B.Qe25.resG]
private theorem UpperTheory.Reformulated.B.Qe25.gauge_ne (k r : ℕ) (c : Fin r → ℂ)
    (hc : c ∈ UpperTheory.Reformulated.B.Qe25.OmX r) : UpperTheory.Reformulated.B.Qe25.gaugeF k r c ≠ 0 := by
  rw [UpperTheory.Reformulated.B.Qe25.gauge_eq, Complex.ofReal_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun a _ ↦ pow_ne_zero _ (norm_ne_zero_iff.2 (hc a))
private theorem UpperTheory.Reformulated.B.Qe25.gauge_smooth (k r : ℕ) (c : Fin r → ℂ)
    (hc : c ∈ UpperTheory.Reformulated.B.Qe25.OmX r) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (UpperTheory.Reformulated.B.Qe25.gaugeF k r) c := by
  have h : UpperTheory.Reformulated.B.Qe25.gaugeF k r = fun c ↦ Complex.ofRealCLM
      (∏ a : Fin r, ‖c a‖ ^ (UpperTheory.Reformulated.B.Qe25.Mdim k r a - 1)) :=
    funext fun c ↦ UpperTheory.Reformulated.B.Qe25.gauge_eq k r c
  rw [h]
  refine Complex.ofRealCLM.contDiff.contDiffAt.comp c (contDiffAt_prod fun a _ ↦ ?_)
  exact (ContDiffAt.norm ℝ (contDiffAt_apply ℝ ℂ a c) (hc a)).pow _
end

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qe25
theorem _root_.solution :
    ∀ {X : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] {k r : ℕ} (Φ : (Fin r → ℂ) → X)
      (U : Set (Fin r → ℂ)) (c : Fin r → ℂ),
      IsOpen U →
        U ⊆ UpperTheory.Reformulated.B.Qe25.OmX r →
          c ∈ U →
            ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun (c' : Fin r → ℂ) ↦ UpperTheory.Reformulated.B.Qe25.gaugeF k r c' • Φ c') U →
              ∃ φ ∈ UpperTheory.Reformulated.B.Qe25.WSm r X,
                Φ =ᶠ[nhds c] φ ∧
                  (fun (c' : Fin r → ℂ) ↦ UpperTheory.Reformulated.B.Qe25.gaugeF k r c' • Φ c') =ᶠ[nhds c] fun (c' : Fin r → ℂ) ↦
                    UpperTheory.Reformulated.B.Qe25.gaugeF k r c' • φ c' := by
  intro X _ _ k r Φ U c hU hUO hc hs
  have hΦ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ U := by
    have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun c' ↦ (UpperTheory.Reformulated.B.Qe25.gaugeF k r c')⁻¹) U := fun x hx ↦
      ((UpperTheory.Reformulated.B.Qe25.gauge_smooth k r x (hUO hx)).inv
        (UpperTheory.Reformulated.B.Qe25.gauge_ne k r x (hUO hx))).contDiffWithinAt
    refine (h1.smul hs).congr fun x hx ↦ ?_
    simp only [Pi.smul_apply']
    rw [smul_smul, inv_mul_cancel₀ (UpperTheory.Reformulated.B.Qe25.gauge_ne k r x (hUO hx)), one_smul]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU c hc
  let b : ContDiffBump c := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsupp : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show ε / 2 < ε by linarith)).trans hball
  have heq : Φ =ᶠ[nhds c] fun x ↦ b x • Φ x := by
    filter_upwards [b.eventuallyEq_one] with x hx
    simp [hx]
  refine ⟨fun x ↦ b x • Φ x, ⟨fun x _ ↦ ?_, fun x hx ↦ ?_⟩, heq, ?_⟩
  · by_cases hxU : x ∈ U
    · exact (b.contDiff.contDiffAt.smul (hΦ.contDiffAt (hU.mem_nhds hxU))).contDiffWithinAt
    · have h0 : (b : (Fin r → ℂ) → ℝ) =ᶠ[nhds x] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hxU (hsupp h)
      have h1 : (fun x ↦ b x • Φ x) =ᶠ[nhds x] fun _ ↦ (0 : X) := by
        filter_upwards [h0] with y hy
        simp [hy]
      exact (contDiffAt_const.congr_of_eventuallyEq h1).contDiffWithinAt
  · have h0 : b x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hUO (hsupp h))
    simp [h0]
  · filter_upwards [heq] with x hx
    rw [← hx]
end UpperTheory.Reformulated.B.Qe25
