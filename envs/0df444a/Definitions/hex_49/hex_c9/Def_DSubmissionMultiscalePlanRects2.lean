-- Prove2me | Definitions.hex_49.hex_c9.Def_DSubmissionMultiscalePlanRects2
-- name    : DSubmissionMultiscalePlanRects2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:01:32.518521+00:00
-- url     : https://prove2.me/theorems/49c9afc3-46b1-5bba-985c-0b1aff7e83ad
-- title:
--   D module Submission.Multiscale.PlanRects
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_9c.hex_f9.Def_DSubmissionMultiscalePlanTrees2
import Definitions.hex_2b.hex_8b.Def_DSubmissionMultiscaleRectKernel2
import Definitions.hex_df.hex_e4.Def_DSubmissionMultiscaleChargedBits2
import Definitions.hex_01.hex_e5.Def_DSubmissionMultiscaleCosetLetters
import Definitions.hex_92.hex_a2.Def_DSubmissionAdaptiveNativePreparedGradeBoundaryRAM
import Definitions.hex_76.hex_03.Def_DSubmissionAdaptiveNativeQueryGradeDirectoryRAM
import Definitions.hex_1c.hex_d9.Def_DSubmissionMultiscaleEndpointChart2
import Definitions.hex_d0.hex_99.Def_DSubmissionMultiscaleRectangleBits2
import Definitions.hex_1a.hex_f6.Def_DSubmissionEngineMoves
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit false

/-! # The rectangle and charged plan tables

Mathematical definitions of the free rectangle list (one rectangle per realized
key), its endpoint charts, query routes, mask spectra and directory into the
egress leaves, and of the charged groups `R_{J,a}`. The planner RAM computes
exactly these tables.

A free key `σ` with `D ≠ univ` uses the pivot chart: pivot `pt` is the first
position outside `D`, and the star position `ps` is `1` if `pt = 0`, else `0`.
With `D = univ` it uses the plain chart. A local label `x` (coset coordinates on `D`)
names the red source `srcLabel x` and the blue destination `dstLabel x`; their endpoint
halves are those of the rectangle with that source (resp. destination). So both endpoint
sides run on `2^(ell)` = `Π_{p∈D} 2^(r_p - 1)` labels, the actual sources and destinations. -/

namespace Multiscale.Shape
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.EndpointChart Multiscale.RectangleBits
noncomputable section

variable (S : Shape) (B : S.Banks)

/-! ## Realized keys -/

def pairList : List (S.Label × S.Label) := S.labels.flatMap fun v => S.labels.map fun w => (v, w)

open Classical in
def freePairs : List (S.Label × S.Label) :=
  (S.pairList).filter fun vw => decide (Odd (S.diff vw.1 vw.2).card ∧ B.Covered vw.1 vw.2)

def keyList : List S.Key := ((S.freePairs B).map fun vw => B.sig vw.1 vw.2).dedup

/-- Blue symbols of a key. -/
def blueOf (σ : S.Key) (s : S.Sym) : Prop := (B.keyColouring σ).colour s.1 s.2 = 1

instance (σ : S.Key) : DecidablePred (S.blueOf B σ) := fun _ => Classical.dec _

/-- The block states of a key, in block order. -/
def keyStates (σ : S.Key) : List BState :=
  (List.finRange S.d).map fun i => ((σ.local i.val).card, σ.form i, σ.flip i)

/-! ## Local labels: coset coordinates

On `p ∈ D` the red letters of a key are the hyperplane `dot(ℓ_p, y) = φ_p` and the blue
letters the hyperplane `dot(ℓ_p, y) = φ_p + 1` (`ℓ_p`, `φ_p` the key's form and flip). Both are
parametrized by `F₂^(r_p - 1)` (`Coset.ins`). A local label `x ∈ F₂^ell`, `ell = Σ_{p∈D} (r_p - 1)`,
names the red source `srcLabel x` and the blue destination `dstLabel x`. The XOR difference of
`srcLabel x` and `dstLabel y` is `diffLabel (x + y)`, so the rectangle is a convolution on
`F₂^ell`, and both endpoint sides run only on real sources and destinations. -/

/-- Coordinate bits of the letters on `D`. -/
def ell (σ : S.Key) : ℕ := ∑ p ∈ σ.D, (S.r p - 1)

/-- Offset of position `p ∈ D` within the local label. -/
def dOff (σ : S.Key) (p : Fin S.L) : ℕ := ∑ q ∈ σ.D.filter (fun q => q < p), (S.r q - 1)

/-- The coordinates of position `p` inside a local label. -/
def part (σ : S.Key) (x : RectangleAction.Local (S.ell σ)) (p : Fin S.L) : Space (Fin (S.r p - 1)) :=
  fun i => if h : S.dOff σ p + i.val < S.ell σ then x ⟨S.dOff σ p + i.val, h⟩ else 0

/-- Concatenate per-position coordinates over `D`. -/
def toLocal (σ : S.Key) (u : ∀ p : Fin S.L, Space (Fin (S.r p - 1))) : RectangleAction.Local (S.ell σ) :=
  fun i =>
  match (List.finRange S.L).find? (fun p => p ∈ σ.D ∧ S.dOff σ p ≤ i.val ∧ i.val < S.dOff σ p + (S.r p - 1)) with
  | some p => if h : i.val - S.dOff σ p < S.r p - 1 then u p ⟨i.val - S.dOff σ p, h⟩ else 0
  | none => 0

/-- The pivot of the key's form at `p`. -/
def keyPivot (σ : S.Key) (p : Fin S.L) : ℕ := Coset.pivot ((B.keyColouring σ).form p)

/-- The label with common letters off `D` and colour `c` on `D`, with coordinates `x`. -/
def cosetLabel (σ : S.Key) (c : F) (x : RectangleAction.Local (S.ell σ)) : S.Label := fun p =>
  if p ∈ σ.D then Coset.ins ((B.keyColouring σ).form p) ((B.keyColouring σ).flip p + c) (S.part σ x p)
  else σ.common p

/-- The red source of a local label. -/
def srcLabel (σ : S.Key) (x : RectangleAction.Local (S.ell σ)) : S.Label := S.cosetLabel B σ 0 x

/-- The blue destination of a local label. -/
def dstLabel (σ : S.Key) (x : RectangleAction.Local (S.ell σ)) : S.Label := S.cosetLabel B σ 1 x

/-- The coordinates of a red or blue label. -/
def localOf (σ : S.Key) (w : S.Label) : RectangleAction.Local (S.ell σ) :=
  S.toLocal σ fun p => Coset.drop (S.keyPivot B σ p) (w p)

/-- The difference label `srcLabel x + dstLabel y` of `z = x + y` (zero off `D`). -/
def diffLabel (σ : S.Key) (z : RectangleAction.Local (S.ell σ)) : S.Label := fun p =>
  if p ∈ σ.D then Coset.ins ((B.keyColouring σ).form p) 1 (S.part σ z p) else 0

/-! ## Pivot, star and orders -/

def ptOf (σ : S.Key) : Fin S.L := ((List.finRange S.L).find? fun p => p ∉ σ.D).getD S.p₀

def psOf (σ : S.Key) : Fin S.L :=
  ((List.finRange S.L).find? fun p => p ≠ S.ptOf σ).getD S.p₀

/-- Source order: the pivot first, then the other positions except the star. -/
def srcPos (σ : S.Key) (k : Fin (S.L - 1)) : Fin S.L :=
  (S.ptOf σ :: (List.finRange S.L).filter fun p => p ≠ S.psOf σ ∧ p ≠ S.ptOf σ).getD k.val S.p₀

/-- Destination order (star = pivot): inside positions first, then `D`. -/
def dstPos (σ : S.Key) (k : Fin (S.L - 1)) : Fin S.L :=
  ((List.finRange S.L).filter (fun p => p ∉ σ.D ∧ p ≠ S.ptOf σ) ++
    (List.finRange S.L).filter (fun p => p ∈ σ.D)).getD k.val S.p₀

/-- Plain order (star = `p₀`): the other positions in increasing order. -/
def plainPos (k : Fin (S.L - 1)) : Fin S.L :=
  ((List.finRange S.L).filter fun p => p ≠ S.p₀).getD k.val S.p₀

/-! ## Endpoint data -/

structure SrcData where
  hL : Odd S.L
  R : S.Rect
  ps : Fin S.L
  hps : ps ≠ R.pt
  O : S.Order ps
  hO : ∀ h : 0 < S.L - 1, O.pos ⟨0, h⟩ = R.pt

structure DstData where
  hL : Odd S.L
  R : S.Rect
  O : S.Order R.pt
  hO : ∀ k : Fin (S.L - 1), k.val < R.I.card - 1 → O.pos k ∉ R.D

structure PlainData where
  hL : Odd S.L
  R : PlainRect S
  ps : Fin S.L
  O : S.Order ps

variable {S} in
def SrcData.halves (x : SrcData S) : Half S.Sym S.auxDim × Half S.Sym S.auxDim :=
  (x.R.srcHalf x.hL false x.ps x.hps x.O x.hO, x.R.srcHalf x.hL true x.ps x.hps x.O x.hO)

variable {S} in
def DstData.halves (x : DstData S) : Half S.Sym S.auxDim × Half S.Sym S.auxDim :=
  (x.R.dstHalf x.hL false x.O x.hO, x.R.dstHalf x.hL true x.O x.hO)

variable {S} in
def PlainData.srcHalves (x : PlainData S) : Half S.Sym S.auxDim × Half S.Sym S.auxDim :=
  (x.R.srcHalf x.hL false x.ps x.O, x.R.srcHalf x.hL true x.ps x.O)

variable {S} in
def PlainData.dstHalves (x : PlainData S) : Half S.Sym S.auxDim × Half S.Sym S.auxDim :=
  (x.R.dstHalf x.hL false x.ps x.O, x.R.dstHalf x.hL true x.ps x.O)

/-- The endpoint data a source label must use in the rectangle of `σ`. -/
def SrcFits (σ : S.Key) (v : S.Label) (x : SrcData S) : Prop :=
  x.R.v = v ∧ x.R.D = σ.D ∧ x.R.pt = S.ptOf σ ∧ (∀ s, x.R.blue s ↔ S.blueOf B σ s) ∧
    x.ps = S.psOf σ ∧ x.O.pos = S.srcPos σ

def DstFits (σ : S.Key) (w : S.Label) (x : DstData S) : Prop :=
  x.R.w = w ∧ x.R.D = σ.D ∧ x.R.pt = S.ptOf σ ∧ (∀ s, x.R.blue s ↔ S.blueOf B σ s) ∧
    (∀ p ∉ σ.D, x.R.v p = σ.common p) ∧ x.O.pos = S.dstPos σ

def PlainSrcFits (σ : S.Key) (v : S.Label) (x : PlainData S) : Prop :=
  x.R.v = v ∧ (∀ s, x.R.blue s ↔ S.blueOf B σ s) ∧ x.ps = S.p₀ ∧ x.O.pos = S.plainPos

def PlainDstFits (σ : S.Key) (w : S.Label) (x : PlainData S) : Prop :=
  x.R.w = w ∧ (∀ s, x.R.blue s ↔ S.blueOf B σ s) ∧ x.ps = S.p₀ ∧ x.O.pos = S.plainPos

variable (m f : ℕ)

abbrev PChart := AdaptiveDFT.ChargedBundleSemantics.Chart (f * (2 * (m + S.auxDim)))

def idChart : S.PChart m f := ColumnChart.chart (Equiv.refl _) (fun _ => 0)

open Classical in
/-- The source halves of label `v` in the rectangle of `σ`, if it is a red source. -/
def srcHalvesOf (σ : S.Key) (v : S.Label) : Option (Half S.Sym S.auxDim × Half S.Sym S.auxDim) :=
  if σ.D = univ then
    if h : ∃ x : PlainData S, S.PlainSrcFits B σ v x then some (Classical.choose h).srcHalves else none
  else
    if h : ∃ x : SrcData S, S.SrcFits B σ v x then some (Classical.choose h).halves else none

open Classical in
def dstHalvesOf (σ : S.Key) (w : S.Label) : Option (Half S.Sym S.auxDim × Half S.Sym S.auxDim) :=
  if σ.D = univ then
    if h : ∃ x : PlainData S, S.PlainDstFits B σ w x then some (Classical.choose h).dstHalves else none
  else
    if h : ∃ x : DstData S, S.DstFits B σ w x then some (Classical.choose h).halves else none

def chartOf (E : Option (Half S.Sym S.auxDim × Half S.Sym S.auxDim)) : S.PChart m f :=
  match E with
  | some (EL, ER) => endpointChart EL ER
  | none => S.idChart m f

def srcRouteOf (E : Option (Half S.Sym S.auxDim × Half S.Sym S.auxDim)) (j : Fin m) : S.PChart m f :=
  match E with
  | some (EL, ER) => srcRoute EL ER j (srcRoutePair_bijective EL ER j)
  | none => S.idChart m f

def dstRouteOf (E : Option (Half S.Sym S.auxDim × Half S.Sym S.auxDim)) (j : Fin m) : S.PChart m f :=
  match E with
  | some (EL, ER) => dstRoute EL ER j (dstRoutePair_bijective EL ER j)
  | none => S.idChart m f

/-- Bundle widths. -/
def hsOf (σ : S.Key) : ℕ := if σ.D = univ then 0 else 1
def hdOf (σ : S.Key) : ℕ := if σ.D = univ then 0 else (S.L - σ.D.card) - 1

/-! ## Free rectangles of one grade boundary -/

/-- Ranks of query `j` (one-based, zero = absent) from grade `src` to grade `dst`. -/
def rankTape (t j src dst : ℕ) : Tape ℕ :=
  AdaptiveDFT.QueryGradeDirectoryRAM.ranks (2 ^ (2 * t)) (2 ^ j)
    (AdaptiveDFT.SparseMiddleGradesRAM.grade (2 * t) src) (AdaptiveDFT.SparseMiddleGradesRAM.grade (2 * t) dst)

open Classical in
def unpackLocal (n k : ℕ) : RectangleAction.Local n :=
  if h : ∃ b, AdaptiveDFT.FlatLabelConvolutionRAM.pack n b = k then Classical.choose h else 0

open Classical in
/-- The free mask of a rectangle, as a function of the local difference. -/
def maskOf (σ : S.Key) (z : RectangleAction.Local (S.ell σ)) : ℂ :=
  if B.Kernel σ (S.diffLabel B σ z) then -((ChargedMask.P S.r S.p₀ σ.D : ℚ) : ℂ) else 0

open Classical in
/-- Index of an ingress leaf node, or `0` if absent. -/
def leafIndex (σ : S.Key) (v : S.Label) : ℕ :=
  let leaves := S.level B (srcOK S B) S.d
  if (v, S.keyStates σ) ∈ leaves then leaves.idxOf (v, S.keyStates σ) else 0

variable (t src dst : ℕ)

def freePlan (σ : S.Key) : AdaptiveDFT.FreeRectangleBoundaryRAM.Plan.T :=
  let n := S.ell σ
  let H := m + S.auxDim
  let V := 2 ^ (f * (2 * H))
  let srcE (k : ℕ) := S.srcHalvesOf B σ (S.srcLabel B σ (unpackLocal n k))
  let dstE (k : ℕ) := S.dstHalvesOf B σ (S.dstLabel B σ (unpackLocal n k))
  AdaptiveDFT.FreeRectangleBoundaryRAM.plan H m (S.hsOf σ) (S.hdOf σ) f
    ((2 * t).choose src) ((2 * t).choose dst) n V ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹
    (Tape.tab (2 ^ n) fun k =>
      (S.leafIndex B σ (S.srcLabel B σ (unpackLocal n k)), (S.chartOf m f (srcE k)).tape))
    (Tape.tab (2 ^ n) fun k => (0, (S.chartOf m f (dstE k)).tape))
    (Tape.tab (2 ^ n) fun k =>
      AdaptiveDFT.AdaptiveLinearCover.walsh (S.maskOf B σ) (unpackLocal n k) / (2 ^ n : ℂ))
    (AdaptiveDFT.FreePreparedPlanRAM.queries m
      (Tape.tab m fun j => rankTape t j src dst)
      (Tape.tab m fun j => Tape.tab (2 ^ n) fun k =>
        if h : j < m then (S.srcRouteOf m f (srcE k) ⟨j, h⟩).tape else Tape.empty _)
      (Tape.tab m fun j => Tape.tab (2 ^ n) fun k =>
        if h : j < m then (S.dstRouteOf m f (dstE k) ⟨j, h⟩).tape else Tape.empty _))

open Classical in
/-- The rectangle outputs that accumulate into each egress leaf. -/
def freeDirectory : AdaptiveDFT.RectangleBankAccumulationRAM.Lists :=
  let leaves := S.level B (dstOK S B) S.d
  let keys := (S.keyList B).zipIdx
  Tape.tab leaves.length fun e =>
    let n := leaves.getD e (S.labelOf 0, [])
    let refs := keys.filterMap fun ⟨σ, k⟩ =>
      if S.keyStates σ = n.2 ∧ B.Dst σ n.1 then
        some (k, AdaptiveDFT.FlatLabelConvolutionRAM.pack (S.ell σ) (S.localOf B σ n.1)) else none
    Tape.tab refs.length fun i => refs.getD i (0, 0)

/-- The free part of the plan: all rectangles, no identity ranks. -/
def freePrepared : AdaptiveDFT.PreparedGradeBoundaryRAM.Plan.T :=
  (((2 * t).choose dst, 2 ^ (f * (2 * (m + S.auxDim)))),
    (Tape.tab 0 fun _ => 0, S.freeDirectory B,
      Tape.tab (S.keyList B).length fun k =>
        (1, AdaptiveDFT.ChargedRectangleBoundaryRAM.Plan.blank, S.freePlan B m f t src dst ((S.keyList B).getD k ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0⟩))))

/-! ## Charged groups -/

/-- All position sets, by bit mask. -/
def setOf (n : ℕ) : Finset (Fin S.L) := univ.filter fun p => n.testBit p.val

open Classical in
/-- Position sets with a nonzero charged coefficient. -/
def chargedSets : List (Finset (Fin S.L)) :=
  ((List.range (2 ^ S.L)).map S.setOf).filter fun J => ChargedMask.coeff S.r S.p₀ J ≠ 0

open Classical in
/-- Charged groups `(J, a)`: `a` ranges over the labels that vanish off `J`. -/
def chargedGroups : List (Finset (Fin S.L) × S.Label) :=
  (S.chargedSets).flatMap fun J =>
    (S.labels.filter fun a => decide (∀ p ∉ J, a p = 0)).map fun a => (J, a)

open Classical in
def members (g : Finset (Fin S.L) × S.Label) : List S.Label :=
  S.labels.filter fun v => decide (S.Agree g.1 v g.2)

variable (hL : Odd S.L)

/-- The charged source descriptors are read at the image position, so they hold
the inverse of the source chart. -/
def srcChartInv (v : S.Label) (j : Fin m) : S.PChart m f :=
  let e := Multiscale.Transport.colMap (Equiv.ofBijective _ (chargedSrcCol_bijective hL v j))
  ColumnChart.chart e.symm ((chirpCol j ∘ Multiscale.Transport.colSplit) ∘ e.symm)

def chargedPlan (g : Finset (Fin S.L) × S.Label) : AdaptiveDFT.ChargedRectangleBoundaryRAM.Plan.T :=
  let Ms := S.members g
  let H := m + S.auxDim
  AdaptiveDFT.ChargedRectangleBoundaryRAM.plan Ms.length ((2 * t).choose dst) (2 ^ (f * (2 * H)))
    (((ChargedMask.coeff S.r S.p₀ g.1 : ℚ) : ℂ) / (2 : ℂ) ^ ((S.auxDim + 1) * f))
    (Tape.tab m fun j => Tape.tab Ms.length fun l =>
      if h : j < m then (dstChart (f := f) hL (Ms.getD l (S.labelOf 0)) ⟨j, h⟩).tape else Tape.empty _)
    (Tape.tab m fun j =>
      (((if h : j < m then activeFlags (S := S) ⟨j, h⟩ else Tape.empty _), f * (2 * H)),
        rankTape t j src dst,
        Tape.tab Ms.length fun l =>
          (S.labelCode (Ms.getD l (S.labelOf 0)),
            if h : j < m then (S.srcChartInv m f hL (Ms.getD l (S.labelOf 0)) ⟨j, h⟩).tape else Tape.empty _)))

open Classical in
/-- Each label lists the charged groups containing it, with its local index. -/
def chargedDirectory : AdaptiveDFT.RectangleBankAccumulationRAM.Lists :=
  let gs := (S.chargedGroups).zipIdx
  Tape.tab (2 ^ S.labelBits) fun l =>
    let w := S.labelOf l
    let refs := gs.filterMap fun ⟨g, k⟩ =>
      if w ∈ S.members g then some (k, (S.members g).idxOf w) else none
    Tape.tab refs.length fun i => refs.getD i (0, 0)

/-- The charged part of the plan, with the identity (padding query) ranks. -/
def chargedPrepared : AdaptiveDFT.PreparedGradeBoundaryRAM.Plan.T :=
  (((2 * t).choose dst, 2 ^ (f * (2 * (m + S.auxDim)))),
    (rankTape t m src dst, S.chargedDirectory,
      Tape.tab (S.chargedGroups).length fun k =>
        (0, S.chargedPlan m f t src dst hL ((S.chargedGroups).getD k (∅, fun _ => 0)),
          AdaptiveDFT.FreeRectangleBoundaryRAM.Plan.blank)))

end
end Multiscale.Shape


