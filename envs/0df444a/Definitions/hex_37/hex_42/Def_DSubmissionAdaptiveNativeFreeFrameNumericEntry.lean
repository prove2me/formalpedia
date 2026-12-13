-- Prove2me | Definitions.hex_37.hex_42.Def_DSubmissionAdaptiveNativeFreeFrameNumericEntry
-- name    : DSubmissionAdaptiveNativeFreeFrameNumericEntry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:58:05.555266+00:00
-- url     : https://prove2.me/theorems/374275ac-4498-57c6-9197-ae488bb88ff3
-- title:
--   D module Submission.AdaptiveNative.FreeFrameNumericEntry
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_16.hex_95.Def_DSubmissionAdaptiveNativeFreeFrameWalshAxes

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Weighted free geometry using the actual numeric child matrix entries

Each endpoint word keeps its physical count and residual short-matrix bits.
The gathered child replaces its two prefixes by the two shared frequencies.
Multiplying its numeric matrix entry by the two alignment signs gives the
free kernel contribution at that common address. -/
namespace AdaptiveDFT.FreeFrameNumericEntry
open OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit)
open AdaptiveProductChart (Anchors)
open FreeFramePhysicalKernel (Coord)
open FreeFrameCompiledKernel (Geometry)
open FreeFrameWalshAxes (Word)
open FreeFrameKernel (Slice Halves Common rotatedDual)
open PairedWalshProduct (Address PackedHalf Active selectPaired phase left right)
open ChargedFrameKernel (aux column bundle)
open PackedWalshGauge (reaxis)
noncomputable section
variable {L a m f : ℕ} {H K : Type*}

def half {ι : Type*} (r : Bool) (x : Address ι) := if r then right x else left x

/-- The actual pre-Walsh word, with its original native counts and the
prefix and remainder of its generated matrix output. -/
def word {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (j : Fin m)
    (x : Address (PackedHalf m (aux L a) f)) (r : Bool) : Word m g.layout.h (g.layout.r+g.layout.tailBits) f :=
  let z := fun c => g.short ha r (column (half r (selectPaired j x).1) c)
  { counts := fun i => half r x (i.1,.inl i.2)
    front := fun i => FreeFramePackedIngress.inputPrefix g.layout (z i.1) i.2
    rest := fun i => z i.1 ⟨g.layout.h+i.2,by have := i.2.isLt; dsimp [FreeFramePackedIngress.width]; omega⟩ }

def number {n : ℕ} (e : H ≃ Fin n) (x : Space (Fin f×H)) : Space (Fin f×Fin n) := fun i => x (i.1,e.symm i.2)
def replace {n b : ℕ} (x : Word m n b f) (z : Space (Fin f×Fin n)) : Word m n b f := { x with front := z }

variable [Fintype H] [Fintype K]

/-- Read each emitted numeric half alignment at the actual common frequency. -/
def alignment {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (j : Fin m)
    (x : Address (PackedHalf m (aux L a) f)) (r : Bool) (u : Space (Fin f×H)) : Bit :=
  let l := g.layout
  ∑ c : Fin f,
    let v := column (half r (selectPaired j x).1) c
    let z := g.short ha r v
    let U := fun i => u (c,g.front.symm i)
    let i := FreeFramePackedIngress.address l (v 0) z ⟨LinearAuxiliaryMatrixRAM.pack U,LinearAuxiliaryMatrixRAM.pack_bound U⟩
    ((LinearPhysicalChartsRAM.align l.F l.R l.endpoint l.covector i).2:Bit)

omit [Fintype K] in
theorem alignment_eq {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (j : Fin m)
    (x : Address (PackedHalf m (aux L a) f)) (k : Bool → Fin f → Fin g.layout.F) (u : Space (Fin f×H)) (r : Bool) :
    alignment g ha j x r u=dot u (fun i => (g.row ha r (column (half r (selectPaired j x).1) i.1) (k r i.1)).shift i.2) := by
  rw [dot,Fintype.sum_prod_type]
  apply sum_congr rfl; intro c _
  let l := g.layout
  let v := column (half r (selectPaired j x).1) c
  let z := g.short ha r v
  let U := fun i => u (c,g.front.symm i)
  let p : Fin l.F := ⟨LinearAuxiliaryMatrixRAM.pack U,LinearAuxiliaryMatrixRAM.pack_bound U⟩
  let i := FreeFramePackedIngress.address l (v 0) z p
  let B := FreeFramePackedIngress.inputPrefix l z
  let A := FreeFramePackedAlign.slice l B (FreeFramePackedIngress.address l (v 0) z (k r c))
  have hs := FreeFramePackedAlign.align_phase l B i
  have hu : FreeFramePackedAlign.freq l i=U := FreeFramePackedIngress.frequency l _ _ U
  have hv : FreeFramePackedAlign.slice l B i=A := FreeFramePackedIngress.slice_frequency l B _ z p (k r c)
  rw [hu,hv] at hs
  refine hs.trans ?_
  change (∑ t, U t*A.shift t)=(∑ t, u (c,t)*A.shift (g.front t))
  rw [←g.front.sum_comp]
  simp [U]

/-- The two real translated half signs times the selected-axis entry for
this shared frequency, on the endpoint's complete physical native word. -/
def signed {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (j : Fin m)
    (x : Address (PackedHalf m (aux L a) f)) (u v : Space (Fin f×H)) : ℂ :=
  let A := word g ha j x false
  let B := word g ha j x true
  let n := m+(g.layout.h+(g.layout.r+g.layout.tailBits))
  sign (alignment g ha j x false u+alignment g ha j x true v) *
    BundleFiberSemantics.entry (LinearBundleRAM.selected (LinearBundleAxesRAM.table n m g.layout.h n))
      (reaxis n f ((replace A (number g.front u)).pair (replace B (number g.front v)))) (reaxis n f (A.pair B))

omit [Fintype K] in
theorem pair_front {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (j : Fin m)
    (x : Address (PackedHalf m (aux L a) f)) (k : Bool → Fin f → Fin g.layout.F) (u : Space (Fin f×H)) (r : Bool) :
    dot (number g.front u) (word g ha j x r).front =
      dot u (if r then (g.sides ha (selectPaired j x).1 k).2.input else (g.sides ha (selectPaired j x).1 k).1.input) := by
  let e := Equiv.prodCongr (Equiv.refl (Fin f)) g.front
  unfold dot
  rw [←e.sum_comp]
  apply sum_congr rfl; intro i _
  have he : g.front.symm (g.front i.2)=i.2 := g.front.symm_apply_apply _
  cases r <;> change u (i.1,g.front.symm (g.front i.2))*_=u i*_ <;> rw [he] <;> rfl

omit [Fintype K] in
theorem signed_eq {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (j : Fin m)
    (x : Address (PackedHalf m (aux L a) f)) (k : Bool → Fin f → Fin g.layout.F) (u v : Space (Fin f×H)) :
    let X := g.sides ha (selectPaired j x).1 k
    signed g ha j x u v=sign (X.1.exponent u+X.2.exponent v) := by
  intro X
  dsimp only [signed]
  rw [Word.entry (replace (word g ha j x false) (number g.front u)) (replace (word g ha j x true) (number g.front v)) (word g ha j x false) (word g ha j x true)]
  have hp := pair_front g ha j x k u false
  have hd := pair_front g ha j x k v true
  change dot (number g.front u) (word g ha j x false).front=dot u X.1.input at hp
  change dot (number g.front v) (word g ha j x true).front=dot v X.2.input at hd
  have hpa : alignment g ha j x false u=dot u X.1.shift := alignment_eq g ha j x k u false
  have hda : alignment g ha j x true v=dot v X.2.shift := alignment_eq g ha j x k v true
  simp only [Word.same,replace,and_self,ite_true,hp,hd,hpa,hda,←sign_add]
  apply congrArg sign
  change (_+_)+(_+_)=(dot u X.1.input+dot u X.1.shift)+(dot v X.2.input+dot v X.2.shift)
  ac_rfl

variable [DecidableEq H] [DecidableEq K]

def source {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S) (ha : Even a) (j : Fin m)
    (x : Address (PackedHalf m (aux L a) f)) (freq : Bool → Fin f → Fin g.layout.F) (k : Common (Fin f×H) (Fin f×K)) : ℂ :=
  let X := g.sides ha (selectPaired j x).1 freq
  if k.1.2=X.1.rest ∧ k.2.2=X.2.rest then signed g ha j x k.1.1 k.2.1 else 0

def destination {C : Coord K H L a} {T : Anchors L a} (g : Geometry C T) (ha : Even a) (j : Fin m)
    (y : Address (PackedHalf m (aux L a) f)) (freq : Bool → Fin f → Fin g.layout.F) (k : Common (Fin f×H) (Fin f×K)) : ℂ :=
  let Y := g.sides ha (selectPaired j y).1 freq
  if k.1.1=Y.2.rest ∧ k.2.1=Y.1.rest then signed g ha j y k.2.2 k.1.2 else 0

/-- Every Walsh factor on the left is the physical child's numeric matrix
entry in verifier axis order, applied to generated short-matrix words.
The resulting scalar is the charged bundle for any pair of labels. -/
theorem weighted (ha : Even a) (C : Coord H K L a) (S T : Anchors L a)
    (src : Geometry C S) (dst : Geometry (rotatedDual ha C) T)
    (sk : Bool → Fin f → Fin src.layout.F) (tk : Bool → Fin f → Fin dst.layout.F)
    (w : ℂ) (j : Fin m) (y x : Address (PackedHalf m (aux L a) f)) :
    (w/(2:ℂ)^((aux L a+1)*f) * ∑ k : Common (Fin f×H) (Fin f×K),
      (sign (phase (selectPaired j y).1)*destination dst ha j y tk k)*
      (sign (phase (selectPaired j x).1)*source src ha j x sk k)) *
      (if (selectPaired j y).2=(selectPaired j x).2 then 1 else 0)=w*bundle ha S T j y x := by
  have hs (k : Common (Fin f×H) (Fin f×K)) : source src ha j x sk k=FreeFrameKernel.src (src.sides ha (selectPaired j x).1 sk) k := by
    unfold source FreeFrameKernel.src; rw [signed_eq src ha j x sk]
  have ht (k : Common (Fin f×H) (Fin f×K)) : destination dst ha j y tk k=FreeFrameKernel.dst (dst.sides ha (selectPaired j y).1 tk) k := by
    unfold destination FreeFrameKernel.dst; rw [signed_eq dst ha j y tk,add_comm]
  simp_rw [hs,ht]
  exact FreeFrameCompiledKernel.weighted ha C S T src dst sk tk w j y x

end
end AdaptiveDFT.FreeFrameNumericEntry


