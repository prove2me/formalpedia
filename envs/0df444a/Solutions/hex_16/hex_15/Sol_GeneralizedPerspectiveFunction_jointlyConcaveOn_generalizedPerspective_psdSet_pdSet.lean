-- Prove2me | solution 1 for GeneralizedPerspectiveFunction.jointlyConcaveOn_generalizedPerspective_psdSet_pdSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:39:08.646907+00:00
-- url     : https://prove2.me/submissions/3d0ce24f-42b3-4550-a450-d12e89482e0e

import Definitions.hex_96.hex_17.Def_Quantum_TraceInequality_JensenOperatorInequality
import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Theorems.hex_91.hex_ea.Thm_GeneralizedPerspectiveFunction_jointlyConvexOn_generalizedPerspective_psdSet_pdSet
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
namespace GeneralizedPerspectiveFunction
universe u
open LownerHeinzTheorem
open JensenOperatorInequality
section Convexity
variable {E F G : Type*}
variable [AddCommMonoid E] [Module ℝ E]
variable [AddCommMonoid F] [Module ℝ F]
variable [Preorder G] [AddCommMonoid G] [Module ℝ G]
end Convexity
section Definition
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
end Definition
section Theorem25Forward
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
section CondVCore
end CondVCore
omit [Nontrivial ℋ] in
private lemma generalizedPerspective_neg
    (f h : ℝ → ℝ) (A B : (ℋ →L[ℂ] ℋ)) :
    ((fun x : ℝ ↦ -f x) Δ h) A B = -((f Δ h) A B) := by
  simp [generalizedPerspective, cfcR, cfc_neg, mul_assoc]
omit [Nontrivial ℋ] in
private lemma jointlyConcaveOn_of_jointlyConvexOn_neg
    {s : Set (ℋ →L[ℂ] ℋ)} {t : Set (ℋ →L[ℂ] ℋ)} {Φ : (ℋ →L[ℂ] ℋ) →
        (ℋ →L[ℂ] ℋ) → (ℋ →L[ℂ] ℋ)}
    (hΦ : JointlyConvexOn s t (fun A B ↦ -Φ A B)) :
    JointlyConcaveOn s t Φ := by
  intro A₁ A₂ B₁ B₂ θ hA₁ hA₂ hB₁ hB₂ hθ0 hθ1
  have hneg := hΦ hA₁ hA₂ hB₁ hB₂ hθ0 hθ1
  have hneg' :
      -Φ ((1 - θ) • A₁ + θ • A₂) ((1 - θ) • B₁ + θ • B₂) ≤
        -((1 - θ) • Φ A₁ B₁ + θ • Φ A₂ B₂) := by
    simpa [smul_neg, neg_add, add_comm, add_left_comm, add_assoc] using hneg
  exact (neg_le_neg_iff.mp hneg')
end Theorem25Forward
end GeneralizedPerspectiveFunction
end

set_option autoImplicit true
open GeneralizedPerspectiveFunction
universe u
open LownerHeinzTheorem
open JensenOperatorInequality
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
namespace GeneralizedPerspectiveFunction
theorem _root_.solution
    {f h : ℝ → ℝ}
    (hfconc : OperatorConcaveOnAll.{u} (Set.Ici (0 : ℝ)) f)
    (hfcont : ContinuousOn f (Set.Ici (0 : ℝ)))
    (hf0 : 0 ≤ f 0)
    (hconc : OperatorConcaveOn (ℋ := ℋ) (Set.Ioi (0 : ℝ)) h)
    (hcont : ContinuousOn h (Set.Ioi (0 : ℝ)))
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < h x) :
    JointlyConcaveOn (psdSet (ℋ := ℋ)) pdSet (fun A B ↦ (f Δ h) A B) := by
  have hfneg : OperatorConvexIciAllContNonposAtZero.{u} (fun x : ℝ ↦ -f x) := by
    refine ⟨?_, ?_, ?_⟩
    · intro K _ _ _ _
      exact hfconc (K := K)
    · exact hfcont.neg
    · simpa using (neg_nonpos.mpr hf0)
  have hconv_neg :
      JointlyConvexOn (psdSet (ℋ := ℋ)) (pdSet (ℋ := ℋ))
        (fun A B ↦ -((f Δ h) A B)) := by
    simpa [generalizedPerspective_neg] using
      (jointlyConvexOn_generalizedPerspective_psdSet_pdSet
        (ℋ := ℋ) (f := fun x : ℝ ↦ -f x) (h := h) hfneg hconc hcont hpos)
  exact jointlyConcaveOn_of_jointlyConvexOn_neg (ℋ := ℋ) hconv_neg
end GeneralizedPerspectiveFunction
