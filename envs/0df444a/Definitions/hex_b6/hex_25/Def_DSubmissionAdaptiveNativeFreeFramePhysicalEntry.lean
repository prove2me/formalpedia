-- Prove2me | Definitions.hex_b6.hex_25.Def_DSubmissionAdaptiveNativeFreeFramePhysicalEntry
-- name    : DSubmissionAdaptiveNativeFreeFramePhysicalEntry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T22:07:20.977751+00:00
-- url     : https://prove2.me/theorems/b62585a3-4a50-5fd8-8c6e-5b75276f4fc4
-- title:
--   D module Submission.AdaptiveNative.FreeFramePhysicalEntry
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_14.hex_93.Def_DSubmissionAdaptiveNativeFreeFrameSupport

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # A compiled free rectangle's full physical coefficient

This sum ranges over all scheduler words, evaluates both generated endpoint
tables and the two query routes, and tests the actual integer addresses.
Only the unique pair of opposite residual frequencies can contribute. -/
namespace AdaptiveDFT.FreeFramePhysicalEntry
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open AdaptiveProductChart (Anchors)
open PairedWalshProduct (Address PackedHalf selectPaired phase)
open ChargedFrameKernel (aux bundle)
open FreeFrameCompiledKernel (Geometry)
open FreeFramePhysicalKernel (Coord)
open FreeFrameEndpointEntry (packed)
open FreeFrameFrequencyRoute (candidate shape)
open FreeFrameMatchedEntry (route routing residual contribution)
open FreeFrameSupport (atWord)
open ChargedBundleSemantics (code reindex)
open FreeFrameKernel (Common rotatedDual)
noncomputable section
variable {L a m f : ℕ} {H K : Type*} {C : Coord H K L a} {D : Coord K H L a} {S T : Anchors L a}

abbrev W (L a m f : ℕ) := Bits (f*(2*(m+aux L a)))

def coefficient (src : Geometry C S) (dst : Geometry D T) (ha : Even a) (j : Fin m)
    (hs : src.layout.Valid) (ht : dst.layout.Valid) (y x : Address (PackedHalf m (aux L a) f)) : ℂ :=
  ∑ z : W L a m f × W L a m f,
    if (code (route src j false hs f) z.1).1=(code (route dst j true ht f) z.2).1 then
      atWord dst ha j true ht y z.2*atWord src ha j false hs x z.1 else 0

theorem retarget {k : ℕ} (A B : ChargedBundleSemantics.Chart k) (P Q : Bits k → ℂ) :
    (∑ z : Bits k×Bits k, if (code A z.1).1=(code B z.2).1 then Q z.2*P z.1 else 0)=
      ∑ z : Bits k,Q z*P ((reindex A).symm (reindex B z)) := by
  classical
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl; intro z _
  have eq (x : Bits k) : (code A x).1=(code B z).1 ↔ x=(reindex A).symm (reindex B z) := by
    rw [←ChargedBundleSemantics.wordAt_loc,←ChargedBundleSemantics.wordAt_loc]
    constructor
    · intro h
      exact (reindex A).eq_symm_apply.mpr ((bits _).inj h)
    · rintro rfl
      exact congrArg (bits _).loc ((reindex A).apply_symm_apply _)
  simp_rw [eq]
  simp

/-- The source inverse chart used by the executable convolution reads
precisely the matching word in the double-address sum. -/
theorem coefficient_inverse (src : Geometry C S) (dst : Geometry D T) (ha : Even a) (j : Fin m)
    (hs : src.layout.Valid) (ht : dst.layout.Valid) (y x : Address (PackedHalf m (aux L a) f)) :
    coefficient src dst ha j hs ht y x =
      ∑ z : W L a m f, atWord dst ha j true ht y z *
        atWord src ha j false hs x ((reindex (route src j false hs f)).symm (reindex (route dst j true ht f) z)) :=
  retarget ..

theorem collapsed (src : Geometry C S) (dst : Geometry D T) (ha : Even a) (j : Fin m)
    (hs : src.layout.Valid) (ht : dst.layout.Valid)
    (hc : FreeFrameCommonAddress.Compatible (shape src j false) (shape dst j true) src.front src.back dst.front dst.back)
    (y x : Address (PackedHalf m (aux L a) f)) :
    let U := residual dst ha j y true
    let V := residual dst ha j y false
    let P := residual src ha j x true
    let Q := residual src ha j x false
    coefficient src dst ha j hs ht y x =
      (contribution dst ha j true ht y P Q * contribution src ha j false hs x U V) *
        (if (selectPaired j y).2=(selectPaired j x).2 then 1 else 0) := by
  classical
  intro U V P Q
  let a := packed src m f (candidate src ha j x U V)
  let b := packed dst m f (candidate dst ha j y P Q)
  unfold coefficient
  rw [sum_eq_single (a,b)]
  · change (if (routing src ha j false hs x U V).1=(routing dst ha j true ht y P Q).1 then _ else _)=_
    have hm := FreeFrameMatchedEntry.matching src dst ha j hs ht hc x y U V P Q
    by_cases h : (selectPaired j y).2=(selectPaired j x).2
    · rw [if_pos (hm.mpr ⟨rfl,rfl,rfl,rfl,h.symm⟩),if_pos h,mul_one]
      rfl
    · rw [if_neg (fun eq => h (hm.mp eq).2.2.2.2.symm),if_neg h,mul_zero]
  · intro z _ hne
    split
    next he =>
      by_cases hs0 : atWord src ha j false hs x z.1=0
      · rw [hs0,mul_zero]
      by_cases ht0 : atWord dst ha j true ht y z.2=0
      · rw [ht0,zero_mul]
      obtain ⟨u,v,hus⟩ := FreeFrameSupport.supported src ha j false hs x z.1 hs0
      obtain ⟨p,q,hut⟩ := FreeFrameSupport.supported dst ha j true ht y z.2 ht0
      rw [hus,hut] at he
      obtain ⟨hu,hv,hp,hq,_⟩ := (FreeFrameMatchedEntry.matching src dst ha j hs ht hc x y u v p q).mp he
      exact (hne (Prod.ext (hus.trans (by rw [hu,hv])) (hut.trans (by rw [hp,hq])))).elim
    next => rfl
  · simp

variable [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]

/-- Full physical entry, in the numeric scheduler basis, for arbitrary
weight and arbitrary physical source and target words. -/
theorem weighted (ha : Even a) (C : Coord H K L a) (S T : Anchors L a)
    (src : Geometry C S) (dst : Geometry (rotatedDual ha C) T) (j : Fin m)
    (hs : src.layout.Valid) (ht : dst.layout.Valid)
    (hc : FreeFrameCommonAddress.Compatible (shape src j false) (shape dst j true) src.front src.back dst.front dst.back)
    (w : ℂ) (y x : Address (PackedHalf m (aux L a) f)) :
    w/(2:ℂ)^((aux L a+1)*f)*coefficient src dst ha j hs ht y x=w*bundle ha S T j y x := by
  classical
  let sk : Bool → Fin f → Fin src.layout.F := fun _ _ => ⟨0,Nat.two_pow_pos _⟩
  let tk : Bool → Fin f → Fin dst.layout.F := fun _ _ => ⟨0,Nat.two_pow_pos _⟩
  let X := src.sides ha (selectPaired j x).1 sk
  let Y := dst.sides ha (selectPaired j y).1 tk
  let b := FreeFrameKernel.intersection X Y
  let sourcePhase := sign (phase (selectPaired j x).1)
  let targetPhase := sign (phase (selectPaired j y).1)
  have e := FreeFrameNumericEntry.weighted ha C S T src dst sk tk w j y x
  rw [sum_eq_single b] at e
  · have h := collapsed src dst ha j hs ht hc y x
    rw [h,←mul_assoc]
    rw [FreeFrameMatchedEntry.contribution_eq,FreeFrameMatchedEntry.contribution_eq]
    change _=w*bundle ha S T j y x
    have hS : FreeFrameNumericEntry.source src ha j x sk b=
        FreeFrameNumericEntry.signed src ha j x (residual dst ha j y true) (residual dst ha j y false) := by
      change (if b.1.2=X.1.rest ∧ b.2.2=X.2.rest then _ else _)=_
      rw [if_pos ⟨rfl,rfl⟩]; rfl
    have hD : FreeFrameNumericEntry.destination dst ha j y tk b=
        FreeFrameNumericEntry.signed dst ha j y (residual src ha j x true) (residual src ha j x false) := by
      change (if b.1.1=Y.2.rest ∧ b.2.1=Y.1.rest then _ else _)=_
      rw [if_pos ⟨rfl,rfl⟩]; rfl
    rwa [hS,hD] at e
  · intro k _ hk
    by_cases hS : k.1.2=X.1.rest ∧ k.2.2=X.2.rest
    · have hD : ¬(k.1.1=Y.2.rest ∧ k.2.1=Y.1.rest) := fun d => hk (Prod.ext (Prod.ext d.1 hS.1) (Prod.ext d.2 hS.2))
      have hz : FreeFrameNumericEntry.destination dst ha j y tk k=0 := if_neg hD
      rw [hz,mul_zero,zero_mul]
    · have hz : FreeFrameNumericEntry.source src ha j x sk k=0 := if_neg hS
      rw [hz,mul_zero,mul_zero]
  · simp

/-- The physical pencil stores its normalization inside the coefficient;
the grade action multiplies its typed bundle by the reciprocal factor. -/
theorem unnormalized (ha : Even a) (C : Coord H K L a) (S T : Anchors L a)
    (src : Geometry C S) (dst : Geometry (rotatedDual ha C) T) (j : Fin m)
    (hs : src.layout.Valid) (ht : dst.layout.Valid)
    (hc : FreeFrameCommonAddress.Compatible (shape src j false) (shape dst j true) src.front src.back dst.front dst.back)
    (w : ℂ) (y x : Address (PackedHalf m (aux L a) f)) :
    w*coefficient src dst ha j hs ht y x=w*((2:ℂ)^((L*a+2)*f)*bundle ha S T j y x) := by
  have h := weighted ha C S T src dst j hs ht hc (w*(2:ℂ)^((L*a+2)*f)) y x
  change (w*(2:ℂ)^((L*a+2)*f))/(2:ℂ)^((L*a+2)*f)*_= _ at h
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))] at h
  simpa only [mul_assoc] using h

end
end AdaptiveDFT.FreeFramePhysicalEntry


