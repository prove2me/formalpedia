-- Prove2me | solution 1 for MindUploadingTheory.finite_joint_shift_certificate_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T14:12:57.093902+00:00
-- url     : https://prove2.me/submissions/d6103ace-d90d-4f49-a2ac-9cf17cd5a817

import Definitions.hex_c8.hex_45.Def_MUT_JointEnvironmentShift
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MindUploadingTheory
open scoped BigOperators
set_option maxHeartbeats 500000

private theorem p2m_multiplier {D : Type} [Fintype D] [Nonempty D] (c v : D → ℝ)
    (rho eps : ℝ)
    (hpure : ∀ f, c f ≤ rho → v f ≤ eps)
    (hpair : ∀ f g (a b : ℝ), 0 ≤ a → 0 ≤ b → 0 < a+b →
      a*c f+b*c g ≤ (a+b)*rho → a*v f+b*v g ≤ (a+b)*eps) :
    ∃ L ≥ 0, ∀ f, v f ≤ eps + L * (c f-rho) := by
  classical
  let d (f : D) := if rho < c f then (v f-eps)/(c f-rho) else 0
  obtain ⟨g, _, hg⟩ := Finset.exists_max_image (Finset.univ : Finset D) d Finset.univ_nonempty
  let L := max 0 (d g)
  refine ⟨L, le_max_left _ _, fun f => ?_⟩
  by_cases h : rho < c f
  · have hb := (hg f (Finset.mem_univ f)).trans (le_max_right 0 (d g))
    rw [show d f = (v f-eps)/(c f-rho) from if_pos h] at hb
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hb]
  · have hle : c f ≤ rho := le_of_not_gt h
    by_cases hz : d g ≤ 0
    · simpa [L, max_eq_left hz] using hpure f hle
    have hpos : 0 < d g := lt_of_not_ge hz
    have hgc : rho < c g := by
      by_contra! hh
      simpa [d, not_lt.mpr hh] using hpos
    have hgd : d g = (v g-eps)/(c g-rho) := if_pos hgc
    have hL : L * (c g-rho) = v g-eps := by
      rw [show L = d g from max_eq_right hpos.le, hgd, div_mul_cancel₀ _ (sub_ne_zero.mpr hgc.ne')]
    have hp := hpair f g (c g-rho) (rho-c f) (sub_nonneg.mpr hgc.le) (sub_nonneg.mpr hle)
      (by linarith only [sub_pos.mpr hgc, sub_nonneg.mpr hle]) (by ring_nf; exact le_rfl)
    have he := congrArg (fun x : ℝ => (rho-c f) * x) hL
    apply (le_of_mul_le_mul_left ?_ (sub_pos.mpr hgc))
    nlinarith only [hp, he]

private theorem p2m_mixed_plan {X : Type} [Fintype X] [MetricSpace X]
    (p : X → ℝ) (hp : IsFiniteLaw p) (f g : X → X) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    ∃ G : X → X → ℝ, (∀ x y, 0 ≤ G x y) ∧ (∀ x, ∑ y, G x y = p x) ∧
      ∀ w : X → X → ℝ,
        (∑ x, ∑ y, G x y * w x y) =
          a * (∑ x, p x * w x (f x)) + b * (∑ x, p x * w x (g x)) := by
  classical
  let K (f : X → X) (x y : X) := if f x = y then p x else 0
  let G (x y : X) := a*K f x y+b*K g x y
  have h₀ (f : X → X) (x : X) (w : X → ℝ) :
      (∑ y, K f x y * w y) = p x * w (f x) := by
    simp [K, ite_mul]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro x y
    exact add_nonneg (mul_nonneg ha (by unfold K; split; exact hp.1 x; exact le_rfl))
      (mul_nonneg hb (by unfold K; split; exact hp.1 x; exact le_rfl))
  · intro x
    unfold G
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hrow (f : X → X) : (∑ y, K f x y) = p x := by simp [K]
    rw [hrow, hrow, ← add_mul, hab, one_mul]
  · intro w
    unfold G
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, h₀]

theorem solution
    {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]
    (p loss : X → ℝ) (hp : IsFiniteLaw p)
    (rho epsilon : ℝ) (_hrho : 0 ≤ rho) :
    (∀ q, FiniteJointShift p q rho → (∑ x, q x * loss x) ≤ epsilon) ↔
      ∃ (lambda : ℝ) (phi : X → ℝ),
        ShiftDualFeasible loss lambda phi ∧
        shiftDualRisk p rho lambda phi ≤ epsilon := by
  classical
  have houtput (G : X → X → ℝ) :
      (∑ y, shiftPlanOutput G y * loss y) = ∑ x, ∑ y, G x y * loss y := by
    unfold shiftPlanOutput
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  constructor
  · intro H
    let c (f : X → X) := ∑ x, p x * dist x (f x)
    let v (f : X → X) := ∑ x, p x * loss (f x)
    have hmix (f g : X → X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
        (hab : a+b = 1) (hc : a*c f + b*c g ≤ rho) : a*v f+b*v g ≤ epsilon := by
      obtain ⟨G, hG, hrow, hw⟩ := p2m_mixed_plan p hp f g a b ha hb hab
      have hq : IsFiniteLaw (shiftPlanOutput G) := by
        refine ⟨fun y => Finset.sum_nonneg fun x _ => hG x y, ?_⟩
        unfold shiftPlanOutput
        rw [Finset.sum_comm]
        simpa only [hrow] using hp.2
      have hshift : FiniteJointShift p (shiftPlanOutput G) rho :=
        ⟨hq, G, ⟨hG, hrow, (hw dist).trans_le hc⟩, rfl⟩
      rw [← hw (fun _ y => loss y), ← houtput]
      exact H _ hshift
    have hpure (f : X → X) (h : c f ≤ rho) : v f ≤ epsilon := by
      simpa using hmix f f 1 0 zero_le_one le_rfl (add_zero 1) (by simpa using h)
    have hpair (f g : X → X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b)
        (hc : a*c f + b*c g ≤ (a+b)*rho) : a*v f+b*v g ≤ (a+b)*epsilon := by
      have h := hmix f g (a/(a+b)) (b/(a+b)) (div_nonneg ha hab.le) (div_nonneg hb hab.le)
        (by rw [← add_div, div_self hab.ne']) (by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hab]
          simpa only [mul_comm rho] using hc)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hab] at h
      simpa only [mul_comm epsilon] using h
    obtain ⟨L, hL, hopt⟩ := p2m_multiplier c v rho epsilon hpure hpair
    have hbest (x : X) : ∃ y : X, ∀ z : X, loss z-L*dist x z ≤ loss y-L*dist x y := by
      obtain ⟨y, _, hy⟩ := Finset.exists_max_image (Finset.univ : Finset X)
        (fun y => loss y-L*dist x y) Finset.univ_nonempty
      exact ⟨y, fun z => hy z (Finset.mem_univ z)⟩
    choose f hf using hbest
    refine ⟨L, fun x => loss (f x)-L*dist x (f x), ⟨hL, fun x y => ?_⟩, ?_⟩
    · linarith only [hf x y]
    · unfold shiftDualRisk
      have he : (∑ x, p x * (loss (f x)-L*dist x (f x))) = v f-L*c f := by
        unfold v c
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (p _)]
      rw [he]
      linarith only [hopt f]
  · rintro ⟨L, phi, ⟨hL,hdual⟩, hfinal⟩ q ⟨_,G,⟨hn,hr,hc⟩,rfl⟩
    rw [houtput]
    calc
      _ ≤ ∑ x, ∑ y, G x y * (phi x + L*dist x y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hdual x y) (hn x y)
      _ = (∑ x, p x * phi x) + L * (∑ x, ∑ y, G x y * dist x y) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hr, mul_left_comm (G _ _),
          ← Finset.mul_sum]
      _ ≤ shiftDualRisk p rho L phi := by
        unfold shiftDualRisk
        linarith only [mul_le_mul_of_nonneg_left hc hL]
      _ ≤ epsilon := hfinal
