-- Prove2me | Definitions.hex_2c.hex_b8.Def_DSubmissionAdaptiveNativeFreeFrameAuxiliaryCode
-- name    : DSubmissionAdaptiveNativeFreeFrameAuxiliaryCode
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T22:00:36.686664+00:00
-- url     : https://prove2.me/theorems/2cb8e905-1d04-511b-b1c2-124318f7b88e
-- title:
--   D module Submission.AdaptiveNative.FreeFrameAuxiliaryCode
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_39.hex_36.Def_DSubmissionAdaptiveNativeFreeFrameCommonAddress
import Definitions.hex_ca.hex_37.Def_DSubmissionAdaptiveNativeFreeBundleSemantics
import Definitions.hex_12.hex_49.Def_DSubmissionAdaptiveNativeLinearFreeEndpointBanksRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Signed reads of the compiled free auxiliary chart in physical axis order

A chart keeps both count words, applies the two generated matrices to their
respective auxiliary bits, and contributes the auxiliary part of the native
chirp. Its image is exactly the word entering the free Walsh child. -/
namespace AdaptiveDFT.FreeFrameAuxiliaryCode
open OAI.PowerSaving hiding Vec
open OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit)
open AdaptiveProductChart (Anchors)
open PairedWalshProduct (Address PackedHalf left right selectPaired)
open LinearAuxiliaryMatrixRAM (Vec Mat pack pack_bound masks bank)
open ChargedFrameKernel (aux column)
open FreeFrameCompiledKernel (Geometry)
open FreeFramePhysicalKernel (Coord)
open FreeFrameWalshAxes (Word)
noncomputable section
variable {m n f L a : ℕ} {H K : Type*}

def side {ι : Type*} (r : Bool) (x : Address ι) := if r then right x else left x
def counts (x : Address (PackedHalf m n f)) (r : Bool) (c : Fin f) : Vec m := fun i => side r x (c,.inl i)
def extras (x : Address (PackedHalf m n f)) (r : Bool) (c : Fin f) : Vec n := fun i => side r x (c,.inr i)

def chirp (x : Address (PackedHalf m n f)) : Bit :=
  ∑ c : Fin f, dot (extras x false c) (extras x true c)

theorem pack_split (v : Vec n) {p q : ℕ} (h : p+q=n) :
    pack v=pack (fun i : Fin p => v ⟨i,by have := i.isLt; omega⟩)+
      2^p*pack (fun i : Fin q => v ⟨p+i,by have := i.isLt; omega⟩) := by
  subst n
  simp only [pack,bits_loc,Fin.sum_univ_add,Fin.val_castAdd,Fin.val_natAdd,pow_add,mul_sum]
  congr 1
  apply sum_congr rfl; intro i _; simp only [Fin.natAdd]; ring

def body (x : Address (PackedHalf m n f)) (r : Bool) (c : Fin f) :=
  pack (fun t : Fin (m+n) => side r x (c,finSumFinEquiv.symm t))
theorem body_parts (x : Address (PackedHalf m n f)) (r : Bool) (c : Fin f) :
    body x r c=pack (counts x r c)+2^m*pack (extras x r c) := by
  unfold body
  rw [pack_split (p:=m) (q:=n) _ rfl]
  have hl (i : Fin m) : finSumFinEquiv.symm (i.castAdd n)=Sum.inl i := finSumFinEquiv.symm_apply_apply (.inl i)
  have hr (i : Fin n) : finSumFinEquiv.symm (Fin.natAdd m i)=Sum.inr i := finSumFinEquiv.symm_apply_apply (.inr i)
  congr 1
  · apply congrArg pack; funext i; exact congrArg (fun t => side r x (c,t)) (hl i)
  · congr 1; apply congrArg pack; funext i; exact congrArg (fun t => side r x (c,t)) (hr i)

def transformed (P Q : Mat n) (x : Address (PackedHalf m n f)) : Address (PackedHalf m n f) :=
  let half := fun r (M : Mat n) (z : PackedHalf m n f) =>
    z.2.elim (counts x r z.1) (M.mulVec (extras x r z.1))
  Sum.elim (half false P) (half true Q)

def digit (x : Address (PackedHalf m n f)) (c : Fin f) := body x false c+2^(m+n)*body x true c
theorem loc (x : Address (PackedHalf m n f)) :
    (PackedWalshGauge.address m n f x).val=FreeFrameSignedAddresses.serial (MiddleGaugeTableRAM.volume (m+n)) (digit x) :=
  PackedWalshGauge.location_columns (m+n) f (PackedWalshGauge.tagAddress m n f x)

theorem digit_lt (x : Address (PackedHalf m n f)) (c : Fin f) : digit x c<MiddleGaugeTableRAM.volume (m+n) := by
  have hb (r) : body x r c<2^(m+n) := pack_bound _
  have hm := Nat.mul_le_mul_left (2^(m+n)) (Nat.succ_le_of_lt (hb true))
  rw [Nat.mul_succ] at hm
  change body x false c+2^(m+n)*body x true c<2^(m+n)*2^(m+n)
  have := hb false; omega

/-- A read of the complete emitted table, for arbitrary short matrices and
every column of an original packed address. -/
theorem table_read (P Q : Mat n) (x : Address (PackedHalf m n f)) :
    let z := (LinearAuxiliaryEndpointRAM.table true m f P Q).look (PackedWalshGauge.address m n f x).val (0,0)
    z.1=(PackedWalshGauge.address m n f (transformed P Q x)).val ∧ (z.2:Bit)=chirp x := by
  intro z
  let D := LinearAuxiliaryEndpointRAM.digits true (2^m) (2^n) (bank (masks P)) (bank (masks Q))
  have hlen : D.len=MiddleGaugeTableRAM.volume (m+n) := by change (2^m*2^n)*(2^m*2^n)=2^(m+n)*2^(m+n); rw [pow_add]
  have h := FreeFrameSignedAddresses.lift_read D (by rw [hlen]; unfold MiddleGaugeTableRAM.volume; positivity)
    (digit x) (fun c => hlen ▸ digit_lt x c)
  have hd (c : Fin f) : D.look (digit x c) (0,0)=(digit (transformed P Q x) c,
      MiddleGaugeTableRAM.parity (pack (extras x false c)) (pack (extras x true c))) := by
    simp only [digit,body_parts,pow_add]
    exact LinearAuxiliaryEndpointRAM.digit_at true m P Q _ _ _ _ (pack_bound _) (pack_bound _)
  have hz : z=(AdaptiveSignedRoutingRAM.liftColumns D f).look (FreeFrameSignedAddresses.serial D.len (digit x)) (0,0) := by
    change (AdaptiveSignedRoutingRAM.liftColumns D f).look _ _=_
    rw [loc,hlen]
  rw [hz]
  constructor
  · rw [h.1,loc,hlen]; simp only [hd]
  · rw [h.2]; simp only [hd,LinearAuxiliaryMatrixRAM.parity_pack,ZMod.natCast_zmod_val,chirp,dot]

def matrix {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (r : Bool) :=
  LinearAuxiliaryChartCompilerRAM.matrix ha S g.nativeChart (g.position (FreeFramePackedIngress.pivot g.layout)) r

def preword {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (j : Fin m)
    (x : Address (PackedHalf m (aux L a) f)) :=
  (FreeFrameNumericEntry.word g ha j x false).pair (FreeFrameNumericEntry.word g ha j x true)

theorem picked_tail (j : Fin m) (x : Address (PackedHalf m (aux L a) f)) (r : Bool) (c : Fin f) :
    (fun k : Fin (aux L a) => column (side r (selectPaired j x).1) c k.succ)=extras x r c := by
  cases r <;> rfl

theorem bitsWidth {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) :
    g.layout.h+(g.layout.r+g.layout.tailBits)=aux L a := by simpa only [←Nat.add_assoc] using g.dimension

theorem half_word {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (j : Fin m)
    (x : Address (PackedHalf m (aux L a) f)) (r : Bool) (c : Fin f) :
    pack (fun t => (FreeFrameNumericEntry.word g ha j x r).half (c,t))=
      pack (counts x r c)+2^m*pack ((matrix g ha r).mulVec (extras x r c)) := by
  let h := g.layout.h
  let b := g.layout.r+g.layout.tailBits
  let A := FreeFrameNumericEntry.word g ha j x r
  let T := (matrix g ha r).mulVec (extras x r c)
  let e : Fin m ⊕ (Fin h ⊕ Fin b) ≃ Fin (m+(h+b)) := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  have hr (t : Fin m ⊕ (Fin h ⊕ Fin b)) : A.half (c,e t)=
      t.elim (fun i => A.counts (c,i)) (Sum.elim (fun i => A.front (c,i)) (fun i => A.rest (c,i))) := by
    change (e.symm (e t)).elim _ _=_
    rw [Equiv.symm_apply_apply]
  have hs (k : Fin (FreeFramePackedIngress.width g.layout)) :
      g.short ha r (column (side r (selectPaired j x).1) c) k=T ((finCongr g.dimension) k) := by
    change (matrix g ha r).mulVec _ _=_
    rw [picked_tail]
  rw [pack_split (p:=m) (q:=h+b) _ rfl]
  congr 1
  · apply congrArg pack; funext i; exact hr (.inl i)
  · congr 1
    rw [pack_split (p:=h) (q:=b) _ rfl,pack_split (p:=h) (q:=b) T (bitsWidth g)]
    congr 1
    · apply congrArg pack; funext i
      exact (hr (.inr (.inl i))).trans (hs _)
    · congr 1; apply congrArg pack; funext i
      exact (hr (.inr (.inr i))).trans (hs _)

/-- The address returned by the compiled endpoint is the exact input of
the selected-axis child, including both its count and residual fields. -/
theorem geometry_read {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (j : Fin m)
    (x : Address (PackedHalf m (aux L a) f)) :
    let z := (LinearAuxiliaryEndpointRAM.table true m f (matrix g ha false) (matrix g ha true)).look
      (PackedWalshGauge.address m (aux L a) f x).val (0,0)
    z.1=PackedWalshGauge.location _ f (preword g ha j x) ∧ (z.2:Bit)=chirp x := by
  intro z
  have h := table_read (matrix g ha false) (matrix g ha true) x
  refine ⟨h.1.trans ?_,h.2⟩
  rw [loc,PackedWalshGauge.location_columns]
  let N := m+(g.layout.h+(g.layout.r+g.layout.tailBits))
  have he : N=m+aux L a := congrArg (m+·) (bitsWidth g)
  change (∑ c, digit _ c*(MiddleGaugeTableRAM.volume (m+aux L a))^c.val)=
    ∑ c, (pack (fun t => (FreeFrameNumericEntry.word g ha j x false).half (c,t))+
      2^N*pack (fun t => (FreeFrameNumericEntry.word g ha j x true).half (c,t)))*(MiddleGaugeTableRAM.volume N)^c.val
  simp only [half_word,he,digit,body_parts]
  rfl

end
end AdaptiveDFT.FreeFrameAuxiliaryCode


