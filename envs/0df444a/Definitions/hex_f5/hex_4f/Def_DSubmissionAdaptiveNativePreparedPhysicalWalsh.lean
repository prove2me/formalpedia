-- Prove2me | Definitions.hex_f5.hex_4f.Def_DSubmissionAdaptiveNativePreparedPhysicalWalsh
-- name    : DSubmissionAdaptiveNativePreparedPhysicalWalsh
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T01:36:05.67131+00:00
-- url     : https://prove2.me/theorems/f54fc306-55c5-5a61-95b7-d4efd5df6cb4
-- title:
--   D module Submission.AdaptiveNative.PreparedPhysicalWalsh
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_6a.hex_f9.Def_DSubmissionAdaptiveNativePackedWalshGauge
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_4d.hex_c4.Def_DSubmissionAdaptiveNativeFlatMiddleCanonicalRAMB

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Walsh semantics of the physical middle-bank traversal

Once the physical boundary implements the paired queries, the same
integer descent, complement tape and gauge used by the RAM perform
the ordinary Walsh transform on every occupied row. The final statement
uses the same high-first packed reads consumed by the flat scheduler.
-/

namespace AdaptiveDFT.PreparedPhysicalWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Matrix
open PackedMiddleSemantics (Adjacent read rank)
open MiddleGradeInjectionRAM (PortB Data Rectangular)
open MiddleGradeTraversalRAM (up)
open MiddleGaugeTableRAM (table)
open PackedWalshGauge (physicalQuery physical_comm physical_invol)
noncomputable section

def width (m a f : ℕ) := 2*(m+a)*f
def R (t : ℕ) := (2*t).choose t
def complement (t : ℕ) :=
  MiddleGaugeReadoutRAM.complementTable (2^(2*t)) (SparseMiddleGradesRAM.grade (2*t) t)
def row (X : Data) (l i : ℕ) := (X.look l (Tape.empty _)).look i (Tape.empty ℂ)

def input (t m a f : ℕ) (X : Data) : Data :=
  MiddleGaugeReadoutRAM.image 0 1 (complement t) (table (m+a) f) X
def result (route : Handler (PortB .left)) (t m a f : ℕ) (X : Data) : Data :=
  let Y := up .left route t (input t m a f X) t
  MiddleGaugeReadoutRAM.image 1 ((2:ℂ)^((m+a)*f)/(t.factorial:ℂ)^2)
    (complement t) (table (m+a) f) Y

theorem shape {t m W : ℕ} (a f : ℕ) (hm : 2*t=m+1)
    (route : Handler (PortB .left))
    (hroute : Adjacent route t W (2^width m a f) (physicalQuery a f hm))
    (U : Data) (hU : U.len=W) :
    Rectangular W (R t) (2^width m a f) (result route t m a f U) := by
  have hP : (complement t).len=R t := SparseMiddleGradesRAM.grade_len _ _
  have hG : (table (m+a) f).len=2^width m a f := MiddleGaugeTableRAM.table_len ..
  have hX := PackedMiddleSemantics.gauge_shape 0 1 (complement t) (table (m+a) f) U
    W (R t) (2^width m a f) hU hP hG
  have hY := (PackedMiddleSemantics.up_spec (physicalQuery a f hm) (physical_comm a f hm)
    route hroute (input t m a f U) hX t le_rfl).1.1
  exact PackedMiddleSemantics.gauge_shape 1 _ _ _ _ _ _ _ hY hP hG

theorem value_at {t m W : ℕ} (a f : ℕ) (hm : 2*t=m+1) (odd : Odd m)
    (route : Handler (PortB .left))
    (hroute : Adjacent route t W (2^width m a f) (physicalQuery a f hm))
    (U : Data) (hU : U.len=W) (l : ℕ) (hl : l<W) (i : ℕ) (hi : i<R t)
    (x : Bits (width m a f)) :
    (row (result route t m a f U) l i).look ((bits (width m a f)).loc x) 0 =
      (wal (Fin (width m a f)) *ᵥ fun y => (row U l i).look ((bits (width m a f)).loc y) 0) x := by
  let low := width m a f
  let G := table (m+a) f
  have hG : G.len=2^(2*(m+a)*f) := MiddleGaugeTableRAM.table_len ..
  have hA (j : ℕ) (hj : j<2^(2*(m+a)*f)) : (G.look j (0,0)).1<2^(2*(m+a)*f) := by
    rw [← hG]
    exact (MiddleGaugeTableRAM.table_bounded (m+a) f j (hG.symm ▸ hj)).1
  obtain ⟨S,hs,hRank⟩ := PackedMiddleSemantics.rank_surj (2*t) t i hi
  let X := PackedWalshGauge.axes m a f
  let z := X.symm x
  have hz : X z=x := X.apply_symm_apply x
  let addr := PackedWalshGauge.address m a f
  have he : (addr z).val=(bits low).loc x := by
    change (bits low).loc (X z) = _
    rw [hz]
  have hSwap : (⟨(G.look (addr z).val (0,0)).1,hA (addr z).val (addr z).isLt⟩ : Fin (2^low))
      = addr (PairedWalshProduct.swap z) := by
    apply Fin.ext
    exact congrArg Prod.fst (PackedWalshGauge.tagged_table z)
  have hmid := PackedMiddleSemantics.gauged_word (physicalQuery a f hm) (physical_comm a f hm)
    (physical_invol a f hm) route hroute ((m+a)*f) G hG hA U hU l hl S hs (addr z)
  have hrec := PackedWalshGauge.physical_recover a f hm odd (read (V := 2^(2*(m+a)*f)) U l S) z
  let applyWord (j : Fin (2^(2*(m+a)*f))) : ℂ :=
    (2:ℂ)^((m+a)*f) * (PackedMiddleSemantics.signAt G (addr z).val *
      (MiddleLayer.word (physicalQuery a f hm) (physical_comm a f hm) Finset.univ •
        fun p => PackedMiddleSemantics.signAt G p.val * read U l S p) j)
  have hmid := hmid.trans ((congrArg applyWord hSwap).trans hrec)
  change (row (result route t m a f U) l (rank S)).look (addr z).val 0 =
    (wal (Fin low) *ᵥ fun y => (row U l (rank S)).look ((bits low).loc y) 0) (X z) at hmid
  rw [hRank,he,hz] at hmid
  exact hmid

/-- The actual normalized bank action is the unnormalized Walsh transform
on each row in the physical layout. -/
theorem row_eq {t m W : ℕ} (a f : ℕ) (hm : 2*t=m+1) (odd : Odd m)
    (route : Handler (PortB .left))
    (hroute : Adjacent route t W (2^width m a f) (physicalQuery a f hm))
    (U : Data) (hU : Rectangular W (R t) (2^width m a f) U)
    (l : ℕ) (hl : l<W) (i : ℕ) (hi : i<R t) :
    row (result route t m a f U) l i =
      AdaptiveSignedRoutingRAM.Butterfly.iterLayers 1 (row U l i) (width m a f) := by
  let low := width m a f
  let v := RectangleCallbackLedgerRAM.decode low (row U l i)
  have ht : (row U l i).len=2^low := (hU.2 l hl).2 i hi
  rw [RectangleCallbackLedgerRAM.tape_decode low (row U l i) ht,FlatMiddleCanonicalRAM.direct_canonical]
  apply Layout.verify _ _ (0:ℂ)
  · exact ((shape a f hm route hroute U hU.1).2 l hl).2 i hi
  · intro x
    exact value_at a f hm odd route hroute U hU.1 l hl i hi x

theorem row_walsh {t m W : ℕ} (a f : ℕ) (hm : 2*t=m+1) (odd : Odd m)
    (route : Handler (PortB .left))
    (hroute : Adjacent route t W (2^width m a f) (physicalQuery a f hm))
    (U : Data) (hU : Rectangular W (R t) (2^width m a f) U)
    (l : ℕ) (hl : l<W) (i : ℕ) (hi : i<R t) (x : Space (Fin (width m a f))) :
    (row (result route t m a f U) l i).look (FlatLabelConvolutionRAM.pack (width m a f) x) 0 =
      AdaptiveLinearCover.walsh (fun y => (row U l i).look (FlatLabelConvolutionRAM.pack (width m a f) y) 0) x := by
  rw [row_eq a f hm odd route hroute U hU l hl i hi]
  simpa using FlatLabelConvolutionRAM.flat_walsh _ 1 (row U l i)
    (by rw [mul_one]; exact (hU.2 l hl).2 i hi) 0 (by decide) x

/-- Once the prepared executor has the physical grade action, its bank
values satisfy the flat scheduler's occupied-row contract, including a
partially filled final bank. -/
theorem scheduler_rows {t m W : ℕ} (a f S K : ℕ) (hm : 2*t=m+1) (odd : Odd m)
    (route : Handler (PortB .left))
    (hroute : Adjacent route t W (2^width m a f) (physicalQuery a f hm))
    (X : Tape ℂ) (Y : ℕ → ℕ → Data)
    (hY : ∀ b<K, ∀ j<FlatMiddleSchedulerRAM.chunks (R t) S,
      Y b j = result route t m a f
        (MiddleBankPackingRAM.packed W (R t) (2^width m a f) S
          (b*FlatMiddleSchedulerRAM.capacity W (2^width m a f) S) (j*R t) X)) :
    FlatMiddleSchedulerRAM.RowWalsh (width m a f) W (R t) S K X Y := by
  intro b hb j hj l hl i hi x
  rw [hY b hb j hj]
  exact row_walsh a f hm odd route hroute _ (MiddleBankPackingRAM.packed_rectangular ..)
    l hl i (hi.trans_le (Nat.min_le_left ..)) x

end
end AdaptiveDFT.PreparedPhysicalWalsh


