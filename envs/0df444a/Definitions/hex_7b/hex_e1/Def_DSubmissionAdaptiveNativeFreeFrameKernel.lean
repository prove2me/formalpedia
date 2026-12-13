-- Prove2me | Definitions.hex_7b.hex_e1.Def_DSubmissionAdaptiveNativeFreeFrameKernel
-- name    : DSubmissionAdaptiveNativeFreeFrameKernel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:43:39.440897+00:00
-- url     : https://prove2.me/theorems/7be1f33c-4b8b-5e83-8d46-6f06bbaff8ae
-- title:
--   D module Submission.AdaptiveNative.FreeFrameKernel
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_4f.hex_b3.Def_DSubmissionAdaptiveNativeChargedFrameKernel
import Definitions.hex_a6.hex_3c.Def_DSubmissionAdaptiveNativeLinearAuxiliaryChartBijection
import Definitions.hex_7a.hex_ef.Def_DSubmissionAdaptiveNativeLinearPhysicalChartCorrectness

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Exact factorization through the two free endpoint Walsh transforms

At the common address the source supplies its prefix frequency and its
remaining canonical coordinates. The rotated destination supplies these in
reverse order and interchanges its two active halves. For a fixed pair of
endpoints these conditions select exactly one common address. -/

namespace AdaptiveDFT.FreeFrameKernel
open OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit)
noncomputable section

/-- The original canonical coordinates in the transformed directions are
the adapted Walsh input plus the representative's canonical prefix. -/
structure Slice (H K : Type*) where
  input : Space H
  shift : Space H
  rest : Space K
def Slice.full {H K : Type*} (s : Slice H K) : Space (H⊕K) := Sum.elim (s.input+s.shift) s.rest
def Slice.key {H K : Type*} (s : Slice H K) (freq : Space H) := (freq,s.rest)
def Slice.exponent {H K : Type*} [Fintype H] (s : Slice H K) (freq : Space H) :=
  dot freq s.input+dot freq s.shift

abbrev Common (H K : Type*) := (Space H × Space K) × (Space H × Space K)
abbrev Halves (H K : Type*) := Slice H K × Slice H K
variable {H K : Type*} [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]

def src (X : Halves H K) (common : Common H K) : ℂ :=
  if common.1.2=X.1.rest ∧ common.2.2=X.2.rest then
    sign (X.1.exponent common.1.1+X.2.exponent common.2.1) else 0
def dst (Y : Halves K H) (common : Common H K) : ℂ :=
  if common.1.1=Y.2.rest ∧ common.2.1=Y.1.rest then
    sign (Y.2.exponent common.1.2+Y.1.exponent common.2.2) else 0

def cross (s : Slice H K) (t : Slice K H) := dot (s.input+s.shift) t.rest+dot s.rest (t.input+t.shift)
def intersection (X : Halves H K) (Y : Halves K H) : Common H K :=
  ((Y.2.rest,X.1.rest),(Y.1.rest,X.2.rest))

theorem factor (X : Halves H K) (Y : Halves K H) :
    ∑ k : Common H K, dst Y k*src X k=sign (cross X.1 Y.2+cross X.2 Y.1) := by
  let k := intersection X Y
  rw [Finset.sum_eq_single k]
  · simp only [k,intersection,src,dst,and_self,ite_true,←sign_add]
    apply congrArg sign
    simp only [Slice.exponent,cross,dot_add_left,dot_add_right]
    rw [dot_symm Y.2.rest X.1.input,dot_symm Y.2.rest X.1.shift,
      dot_symm Y.1.rest X.2.input,dot_symm Y.1.rest X.2.shift]
    ac_rfl
  · intro b _ hne
    by_cases hS : b.1.2=X.1.rest ∧ b.2.2=X.2.rest
    · have hT : ¬(b.1.1=Y.2.rest ∧ b.2.1=Y.1.rest) := fun h => hne (Prod.ext (Prod.ext h.1 hS.1) (Prod.ext h.2 hS.2))
      simp [dst,hT]
    · simp [src,hS]
  · simp

/-- Pair weights, signs from the native label chirps and normalization are
external to the shared common-address sum and remain arbitrary. -/
theorem weighted (X : Halves H K) (Y : Halves K H) (weight : ℂ) (sourcePhase targetPhase : Bit) (D : ℕ) :
    weight/(2:ℂ)^D * ∑ k : Common H K, (sign targetPhase * dst Y k) * (sign sourcePhase * src X k) =
    weight * (sign (targetPhase + (cross X.1 Y.2+cross X.2 Y.1) + sourcePhase)/(2:ℂ)^D) := by
  have h (k : Common H K) : (sign targetPhase*dst Y k)*(sign sourcePhase*src X k)=
      (sign targetPhase*sign sourcePhase)*(dst Y k*src X k) := by ring
  simp_rw [h]
  rw [←mul_sum,factor]
  simp only [sign_add]
  ring

section Canonical
open AdaptiveProductChart (Ambient)
open LinearAdaptedPivot (dualChart gramEquiv)
variable {L a : ℕ}

/-- The numbered dual chart reads the complement first. The source and
destination coefficient vectors therefore pair with the opposite block order. -/
def rotate (H K : Type*) : Space (K⊕H) ≃ₗ[Bit] Space (H⊕K) where
  toFun x := x ∘ Sum.swap
  invFun x := x ∘ Sum.swap
  left_inv x := by funext i; cases i <;> rfl
  right_inv x := by funext i; cases i <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def rotatedDual (ha : Even a) (C : Space (H⊕K) ≃ₗ[Bit] Ambient L a) : Space (K⊕H) ≃ₗ[Bit] Ambient L a :=
  (rotate H K).trans (dualChart C ha)

theorem canonical_cross (ha : Even a) (C : Space (H⊕K) ≃ₗ[Bit] Ambient L a)
    (X : Slice H K) (Y : Slice K H) (u v : Ambient L a)
    (hx : X.full=C.symm u) (hy : Y.full=(rotatedDual ha C).symm v) :
    cross X Y=AdaptiveLabelFrames.dot (AdaptiveLabelFrames.gram v) u := by
  have q := LinearAdaptedPivot.dualChart_pair C ha ((dualChart C ha).symm v) u
  rw [LinearEquiv.apply_symm_apply] at q
  rw [q,Fintype.sum_sum_type]
  have htc (k : H⊕K) : (dualChart C ha).symm v k=Y.full (Sum.swap k) := by
    have h := congrFun hy (Sum.swap k)
    cases k <;> exact h.symm
  simp_rw [htc,←hx]
  change dot (X.input+X.shift) Y.rest+dot X.rest (Y.input+Y.shift)=
    dot Y.rest (X.input+X.shift)+dot (Y.input+Y.shift) X.rest
  rw [dot_symm Y.rest,dot_symm (Y.input+Y.shift)]

section Adapted
variable {E : Type*} [AddCommGroup E] [Module Bit E]
local notation "Rst" p => LinearAdaptedPivot.Rest (ι:=H⊕K) (Sum.inr p)
def trimmed (p : K) (z : Rst p) : Rst p :=
  ⟨Sum.elim 0 (fun k => z.val (.inr k)),z.property⟩
def prefixPart (u : Space H) : Space (H⊕K) := Sum.elim u 0

/-- The actual adapted coefficient reader, with the prefix dropped before
synthesizing the representative used for the middle address and phase. -/
def adapted (C : Space (H⊕K) ≃ₗ[Bit] E) (v : E) (c : E →ₗ[Bit] Bit) (p : K)
    (hp : C.symm v (.inr p)=1) (X : E) : Slice H K :=
  let z := LinearAdaptedPivot.read C v c (.inr p) hp X
  let rep := C.symm (LinearAdaptedPivot.synth C v c (.inr p) (z.1,trimmed p z.2))
  ⟨fun h => z.2.val (.inl h),fun h => rep (.inl h),fun k => rep (.inr k)⟩

omit [Fintype K] in
theorem prefix_vanish (C : Space (H⊕K) ≃ₗ[Bit] E) (c : E →ₗ[Bit] Bit)
    (hc : ∀ i : H, c (C (AdaptiveLabelFrames.unit (.inl i)))=0) (u : Space H) : c (C (prefixPart u))=0 := by
  have he : prefixPart (K:=K) u=∑ i : H, u i • AdaptiveLabelFrames.unit (.inl i) := by
    funext j; cases j <;> simp [prefixPart,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,AdaptiveLabelFrames.unit,mul_ite]
  rw [he,map_sum,map_sum]
  simp [map_smul,hc]

omit [Fintype K] in
theorem adapted_full (C : Space (H⊕K) ≃ₗ[Bit] E) (v : E) (c : E →ₗ[Bit] Bit) (p : K)
    (hp : C.symm v (.inr p)=1) (hn : c v=1) (hc : ∀ i : H, c (C (AdaptiveLabelFrames.unit (.inl i)))=0) (X : E) :
    (adapted C v c p hp X).full=C.symm X := by
  let z := LinearAdaptedPivot.read C v c (.inr p) hp X
  let q := trimmed p z.2
  let u : Space H := fun j => z.2.val (.inl j)
  let Y := LinearAdaptedPivot.synth C v c (.inr p) (z.1,q)
  have ht : z.2.val=prefixPart u+q.val := by
    funext i; rcases i with i|k <;> simp [prefixPart,q,trimmed,u]
  have hx : X=C (prefixPart u)+Y := by
    calc
      _ = LinearAdaptedPivot.synth C v c (.inr p) z := (LinearAdaptedPivot.synth_read C v c (.inr p) hp hn X).symm
      _ = _ := by
        change C z.2.val+(z.1+c (C z.2.val)) • v=C (prefixPart u)+(C q.val+(z.1+c (C q.val)) • v)
        rw [ht,map_add,map_add,prefix_vanish C c hc,zero_add,add_assoc]
  have hcoords := congrArg C.symm hx
  rw [map_add,LinearEquiv.symm_apply_apply] at hcoords
  change (Sum.elim (u+(fun i => C.symm Y (.inl i))) (fun i => C.symm Y (.inr i)))=C.symm X
  rw [hcoords]
  funext i; rcases i with i|k <;> simp [prefixPart]

end Adapted

/-- All packed columns use the same pivot, while their frequencies and
representatives run independently in the Cartesian product. -/
def stack {I : Type*} (S : I → Slice H K) : Slice (I×H) (I×K) :=
  ⟨fun i => (S i.1).input i.2,fun i => (S i.1).shift i.2,fun k => (S k.1).rest k.2⟩

omit [DecidableEq H] [DecidableEq K] in
theorem stack_cross {I : Type*} [Fintype I] (S : I → Slice H K) (T : I → Slice K H) :
    cross (stack S) (stack T)=∑ i, cross (S i) (T i) := by
  simp only [cross,dot,Fintype.sum_prod_type,sum_add_distrib]
  rfl

end Canonical
end
end AdaptiveDFT.FreeFrameKernel


