-- Prove2me | Definitions.hex_ba.hex_7b.Def_DSubmissionAdaptiveNativeFreeFrameGeneratedEndpoint
-- name    : DSubmissionAdaptiveNativeFreeFrameGeneratedEndpoint
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:49:57.353505+00:00
-- url     : https://prove2.me/theorems/ba7bf1dd-7491-5e53-9b50-8f1460515e96
-- title:
--   D module Submission.AdaptiveNative.FreeFrameGeneratedEndpoint
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_38.hex_55.Def_DSubmissionAdaptiveNativeFreeFrameSignedAddresses

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The free-kernel geometry from the generated star-slot directory

For the first pivot found by the verifier, the endpoint and covector tapes
from the star chart satisfy the numeric weighted-kernel interface. The short
matrices in that interface are exactly the matrices returned by the RAM
generator. -/
namespace AdaptiveDFT.FreeFrameGeneratedEndpoint
open OAI.PowerSaving OAI.PowerSaving.RAM
open AdaptiveLabelFrames (Bit unit label gram)
open AdaptiveProductChart (Anchors Ambient Tag LocalTag)
open LinearCanonicalLabelRAM (Slot slotTag)
open FreeFramePhysicalKernel (Coord)
open FreeFrameCompiledKernel (Geometry flat pull)
open FreeFramePackedAlign (Head Tail headIx)
open ChargedFrameMasksRAM (d)
noncomputable section
variable {L a n : ℕ} {H K : Type*}

structure Slots (L a n : ℕ) where
  anchor : Anchors L a
  omitted : Anchors L a
  distinct : ∀ i, anchor i≠omitted i
  order : Fin n → LocalTag anchor omitted
  slots : Fin (d L a) → Slot n
  numbering : Fin (d L a) ≃ Tag anchor omitted
  enumerates : ∀ i, slotTag order (slots i)=numbering i
  dual : Bool

namespace Slots
variable (P : Slots L a n)
def tapes (S : Anchors L a) := LinearAuxiliaryChartCompilerRAM.tapes S P.anchor P.omitted P.order P.slots P.dual
def chart (ha : Even a) := LinearAuxiliaryChartCompilerRAM.chart ha P.anchor P.omitted P.distinct P.numbering P.dual
def layout (S : Anchors L a) (h p : ℕ) := LinearChartDescriptorRAM.layout h p (P.tapes S).1 (P.tapes S).2
abbrev First (S : Anchors L a) (h p : ℕ) := LinearChartDescriptorRAM.First (P.tapes S).1 h p
theorem lens (S : Anchors L a) : (P.tapes S).1.len=d L a ∧ (P.tapes S).2.len=d L a := by
  cases hd : P.dual <;> simp [tapes,LinearAuxiliaryChartCompilerRAM.tapes,LinearCanonicalLabelRAM.ordered,hd,LinearCanonicalLabelRAM.flat]
theorem binary {A o : Anchors L a} (e : Fin n → LocalTag A o) (s : Fin (d L a) → Slot n) (v : Tag A o → Bit) :
    LinearChartDescriptorRAM.Binary (LinearCanonicalLabelRAM.flat e s v) := by
  intro j hj
  rw [Tape.look_of_lt _ _ hj]
  exact (v (slotTag e (s ⟨j,hj⟩))).val_lt
theorem binary_tapes (S : Anchors L a) :
    LinearChartDescriptorRAM.Binary (P.tapes S).1 ∧ LinearChartDescriptorRAM.Binary (P.tapes S).2 := by
  cases hd : P.dual <;> simp only [tapes,LinearAuxiliaryChartCompilerRAM.tapes,LinearCanonicalLabelRAM.ordered,hd,Bool.false_eq_true,ite_false,ite_true] <;>
    exact ⟨binary _ _ _,binary _ _ _⟩

theorem valid {S : Anchors L a} {h p : ℕ} (hp : P.First S h p) : (P.layout S h p).Valid :=
  LinearChartDescriptorRAM.layout_valid hp ((P.lens S).1.trans (P.lens S).2.symm) (P.binary_tapes S).1 (P.binary_tapes S).2

theorem dimension {S : Anchors L a} {h p : ℕ} (hp : P.First S h p) :
    FreeFramePackedIngress.width (P.layout S h p)=LinearAuxiliaryNativeRAM.width L a := by
  have h1 := hp.1
  have h2 := hp.2.1
  have h3 := (P.lens S).1
  change (P.tapes S).1.len=LinearAuxiliaryNativeRAM.width L a+1 at h3
  change h+(p-h)+((P.tapes S).1.len-p-1)=_
  omega

/-- Orthogonality implies existence of the first selected pivot, for either
the primal star chart or the physically rotated dual numbering. -/
theorem first_of_orthogonal (ha : Even a) (S : Anchors L a) (h : ℕ)
    (hc : ∀ j : Fin (d L a), j.val<h → AdaptiveLabelFrames.dot (gram (label S)) (P.chart ha (unit j))=0) :
    ∃ p, P.First S h p := LinearCanonicalLabelRAM.pivot_of_orthogonal ha S P.anchor P.omitted P.distinct
      P.order P.slots P.numbering P.enumerates P.dual h hc

/-- Equating the declared numbered chart with the generated star-slot chart
is enough to discharge all mask, dimension and pivot hypotheses of the
weighted kernel. The prefix covectors are zero for a free endpoint. -/
def geometry (ha : Even a) (S : Anchors L a) (C : Coord H K L a) (h p : ℕ) (hp : P.First S h p)
    (front : H ≃ Head (P.layout S h p)) (back : K ≃ Tail (P.layout S h p))
    (he : (pull (finCongr (congrArg Nat.succ (P.dimension hp)))).trans (flat C (P.layout S h p) front back)=P.chart ha)
    (hc : ∀ j : Fin (d L a), j.val<h → AdaptiveLabelFrames.dot (gram (label S)) (P.chart ha (unit j))=0) : Geometry C S := by
  let l := P.layout S h p
  let B := flat C l front back
  let D := P.chart ha
  let e : Fin l.d ≃ Fin (d L a) := finCongr (congrArg Nat.succ (P.dimension hp))
  have hD : (pull e).trans B=D := he
  have hread (X : Ambient L a) (j : Fin l.d) : D.symm X (e j)=B.symm X j := by
    rw [←hD]; change B.symm X (e.symm (e j))=_; rw [Equiv.symm_apply_apply]
  have hcol (j : Fin l.d) : D (unit (e j))=B (unit j) := by
    rw [←hD]; apply congrArg B
    funext k; simp [pull,unit]
  have read (j : Fin l.d) := LinearCanonicalLabelRAM.flat_coordinates ha S P.anchor P.omitted P.distinct P.order
    P.slots P.numbering P.enumerates P.dual (e j)
  have hept (j : Fin l.d) : ((P.tapes S).1.look j 0:Bit)=B.symm (label S) j := (congrArg Prod.fst (read j)).trans (hread _ j)
  have hcot (j : Fin l.d) : ((P.tapes S).2.look j 0:Bit)=AdaptiveLabelFrames.dot (gram (label S)) (B (unit j)) :=
    (congrArg Prod.snd (read j)).trans (congrArg (AdaptiveLabelFrames.dot (gram (label S))) (hcol j))
  refine ⟨l,front,back,P.dimension hp,LinearChartDescriptorRAM.layout_encodes hp ((P.lens S).1.trans (P.lens S).2.symm)
    (P.binary_tapes S).1 (P.binary_tapes S).2 B (label S) _ hept hcot,?_,?_⟩
  · have hie : (FreeFramePackedIngress.pivot l).val=p := by change h+(p-h)=p; have := hp.1; omega
    have hr := hept (FreeFramePackedIngress.pivot l)
    rw [hie,hp.2.2.1,Nat.cast_one] at hr
    exact hr.symm
  · intro j
    change AdaptiveLabelFrames.dot (gram (label S)) (B (unit (headIx l j)))=0
    rw [←hcol]
    exact hc _ j.isLt

/-- The verifier emits both matrices used in the geometric factorization
from the same numeric anchor, omitted-letter and slot tapes. -/
theorem generates (ha : Even a) (S : Anchors L a) (C : Coord H K L a) (h p : ℕ) (hp : P.First S h p)
    (front : H ≃ Head (P.layout S h p)) (back : K ≃ Tail (P.layout S h p))
    (he : (pull (finCongr (congrArg Nat.succ (P.dimension hp)))).trans (flat C (P.layout S h p) front back)=P.chart ha)
    (hc : ∀ j : Fin (d L a), j.val<h → AdaptiveLabelFrames.dot (gram (label S)) (P.chart ha (unit j))=0) :
    let g := P.geometry ha S C h p hp front back he hc
    let M := LinearAuxiliaryChartCompilerRAM.matrix ha S g.nativeChart (g.position (FreeFramePackedIngress.pivot g.layout))
    (run (LinearAuxiliaryChartCompilerRAM.generate P.dual) (LinearAuxiliaryChartCompilerRAM.physical S P.anchor P.omitted P.order P.slots h)).OK
      (LinearAuxiliaryMatrixRAM.masks (M false),LinearAuxiliaryMatrixRAM.masks (M true))
      (LinearAuxiliaryChartCompilerRAM.Work L a n) (LinearAuxiliaryChartCompilerRAM.Cap L a n) := by
  intro g M
  let i := g.position (FreeFramePackedIngress.pivot g.layout)
  have hi : i.val=p := by change h+(p-h)=p; have := hp.1; omega
  have hB : g.nativeChart=P.chart ha := he
  dsimp only [M]
  rw [hB]
  exact LinearAuxiliaryChartCompilerRAM.generate_ok ha S P.anchor P.omitted P.distinct P.order P.slots
    P.numbering P.enumerates P.dual h i (hi.symm ▸ hp)

end Slots
end
end AdaptiveDFT.FreeFrameGeneratedEndpoint


