-- Prove2me | Definitions.hex_14.hex_93.Def_DSubmissionAdaptiveNativeFreeFrameSupport
-- name    : DSubmissionAdaptiveNativeFreeFrameSupport
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T22:04:42.338802+00:00
-- url     : https://prove2.me/theorems/14936040-5ba2-511c-84fd-7007e1f72ec2
-- title:
--   D module Submission.AdaptiveNative.FreeFrameSupport
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_21.hex_e9.Def_DSubmissionAdaptiveNativeFreeFrameMatchedEntry

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Support of the physical free scheduler's endpoint entries -/
namespace AdaptiveDFT.FreeFrameSupport
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open AdaptiveProductChart (Anchors)
open PairedWalshProduct (Address PackedHalf)
open ChargedFrameKernel (aux)
open FreeFrameCompiledKernel (Geometry)
open FreeFramePhysicalKernel (Coord)
open FreeFrameAuxiliaryCode (preword)
open FreeFrameEndpointEntry (original packed chart)
open FreeFrameFrequencyRoute (candidate halfWord)
open FreeFrameMatchedEntry (route routing contribution)
open FreeFrameWalshAxes (Word)
noncomputable section
variable {L a m f : ℕ} {H K : Type*} {C : Coord H K L a} {S : Anchors L a}

def slots (m h b : ℕ) : Fin m ⊕ (Fin h ⊕ Fin b) ≃ Fin (m+(h+b)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
def read {h b : ℕ} (X : Space (PackedWalshGauge.Half (m+(h+b)) f)) : Word m h b f :=
  { counts := fun i => X (i.1,slots m h b (.inl i.2))
    front := fun i => X (i.1,slots m h b (.inr (.inl i.2)))
    rest := fun i => X (i.1,slots m h b (.inr (.inr i.2))) }
theorem read_half {h b : ℕ} (X : Space (PackedWalshGauge.Half (m+(h+b)) f)) : (read X).half=X := by
  funext ⟨c,t⟩; obtain ⟨i,rfl⟩ := (slots m h b).surjective t
  change ((slots m h b).symm (slots m h b i)).elim _ _=_
  rw [Equiv.symm_apply_apply]
  rcases i with y|⟨y|y⟩ <;> rfl
theorem recover {h b : ℕ} (Y : Address (PackedWalshGauge.Half (m+(h+b)) f)) :
    (read (PairedWalshProduct.left Y)).pair (read (PairedWalshProduct.right Y))=Y := by
  funext j; rcases j with u|u <;> apply congrFun (read_half _) u

def atWord (g : Geometry C S) (ha : Even a) (j : Fin m) (dst : Bool) (hv : g.layout.Valid)
    (x : Address (PackedHalf m (aux L a) f)) (z : Bits (f*(2*(m+aux L a)))) : ℂ :=
  let A := chart g ha m f
  let X := original m (aux L a) f x
  FreeQueryMixingRAM.signedValue (ChargedBundleSemantics.code (route g j dst hv f) z).2
    (if dst then FreeBundleSemantics.targetEntry (m:=m) (h:=g.layout.h) A X z
     else FreeBundleSemantics.sourceEntry (m:=m) (h:=g.layout.h) A z X)

theorem supported (g : Geometry C S) (ha : Even a) (j : Fin m) (dst : Bool) (hv : g.layout.Valid)
    (x : Address (PackedHalf m (aux L a) f)) (z : Bits (f*(2*(m+aux L a)))) (hz : atWord g ha j dst hv x z≠0) :
    ∃ u v : Space (Fin f×H), z=packed g m f (candidate g ha j x u v) := by
  let E := packed g m f
  let Y := E.symm z
  let A := read (PairedWalshProduct.left Y)
  let B := read (PairedWalshProduct.right Y)
  have hy : E (A.pair B)=z := (congrArg E (recover Y)).trans (E.apply_symm_apply z)
  let X := FreeFrameNumericEntry.word g ha j x false
  let D := FreeFrameNumericEntry.word g ha j x true
  have e := FreeFrameEndpointEntry.entries g ha j x (A.pair B)
  let N := m+(g.layout.h+(g.layout.r+g.layout.tailBits))
  let W := BundleFiberSemantics.entry (FreeBundleSemantics.pick N m g.layout.h)
    (PackedWalshGauge.reaxis N f (A.pair B)) (PackedWalshGauge.reaxis N f (X.pair D))
  have he : W≠0 := by
    intro hw
    apply hz
    unfold atWord
    rw [←hy]
    cases dst <;> dsimp only [E] <;> simp only [Bool.false_eq_true,ite_false,ite_true,e.1,e.2]
    all_goals change FreeQueryMixingRAM.signedValue _ (_ * W)=0; simp [hw,FreeQueryMixingRAM.signedValue]
  have hw := Word.entry A B X D
  change W=_ at hw
  have hfix : X.same A ∧ D.same B := by
    by_contra hn
    exact he (hw.trans (if_neg hn))
  let freq := fun (V : Word m g.layout.h (g.layout.r+g.layout.tailBits) f) (i : Fin f×H) => V.front (i.1,g.front i.2)
  have eq (r) (V : Word m g.layout.h (g.layout.r+g.layout.tailBits) f) (he : (FreeFrameNumericEntry.word g ha j x r).same V) :
      halfWord g ha j x r (freq V)=V := by
    cases V with | mk co fr re =>
      dsimp only [Word.same] at he
      change Word.mk (FreeFrameNumericEntry.word g ha j x r).counts _ (FreeFrameNumericEntry.word g ha j x r).rest=Word.mk co fr re
      rw [he.1,he.2]
      congr 1
      funext ⟨c,k⟩; simp [FreeFrameFrequencyRoute.frequency,freq]
  refine ⟨freq A,freq B,?_⟩
  rw [←hy]
  unfold candidate
  rw [eq false A hfix.1,eq true B hfix.2]

end
end AdaptiveDFT.FreeFrameSupport


