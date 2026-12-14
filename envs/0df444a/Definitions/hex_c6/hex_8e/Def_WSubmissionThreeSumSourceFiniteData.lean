-- Prove2me | Definitions.hex_c6.hex_8e.Def_WSubmissionThreeSumSourceFiniteData
-- name    : WSubmissionThreeSumSourceFiniteData
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:50:56.41575+00:00
-- url     : https://prove2.me/theorems/c68eb72e-cda1-50fc-a7ff-e4a321f25545
-- title:
--   W module Submission.ThreeSum.SourceFiniteData
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_c5.hex_de.Def_WSubmissionThreeSumSourceFiniteInputs
import Definitions.hex_93.hex_33.Def_WSubmissionThreeSumLightSourceControlsHostProgram
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Retained source banks for the concrete normalized finite arrays -/

namespace ThreeSum.SourceFiniteData

open Light GlobalEncoding OutputDecodeRecords BandPartition BandCandidateRows BandRawA

structure Stored (μ : ℕ → ℤ) (base g p h J cut : ℕ) (B C : List ℤ) (shift r : ℤ) : Prop where
  returned : r=(LightSourceControlsHost.finish base B.length C.length g h J cut : ℤ)
  controls : Seg μ base (SourceControlLayout.values h J cut)
  buckets : SourceBandPairData.Stored μ (fun j => B.getD j 0) (fun j => C.getD j 0)
    (LightSourceControlsHost.sourceBase base) B.length C.length g p (BlockSourceEncoding.modulus h J) shift
  banks : SourceBandBankData.Stored μ (fun j => B.getD j 0) (fun j => C.getD j 0)
    (LightSourceBandHost.bankHeader (LightSourceControlsHost.sourceBase base) B.length C.length g h J)
    B.length C.length g h J cut
    (LightSourceBandHost.occurrenceBase (LightSourceControlsHost.sourceBase base) B.length C.length g h J)
    (p : ℤ) shift

theorem Stored.occurrence {μ : ℕ → ℤ} {base g p h J cut i k : ℕ} {B C : List ℤ} {shift r : ℤ}
    (H : Stored μ base g p h J cut B C shift r)
    (hi : i < SourceBandPairSlices.count B.length C.length g) (hk : k < LightBlockSourceCatalog.count h J) :
    LightBlockSourceBatch.BankAt μ
      (SourceBandBankLayout.baseAt
        (LightSourceBandHost.bankHeader (LightSourceControlsHost.sourceBase base) B.length C.length g h J+5)
        h J cut i) (LightBlockSourceCatalog.count h J) cut k (p : ℤ) shift
      (finiteBandPositions B.length g i) (fun t : Fin B.length => B.getD t.val 0)
      (finiteBandPositions C.length g i) (fun t : Fin C.length => C.getD t.val 0)
      (BlockSourceOccurrenceOrder.representative h J k) :=
  SourceBandFinite.occurrence H.banks hi hk

theorem Stored.decoded {μ : ℕ → ℤ} {base g p h J cut i k : ℕ} {B C : List ℤ} {shift r : ℤ}
    (H : Stored μ base g p h J cut B C shift r)
    (hi : i < SourceBandPairSlices.count B.length C.length g) (hk : k < localCount h^J) :
    LightBlockSourceBatch.BankAt μ
      (SourceBandBankLayout.baseAt
        (LightSourceBandHost.bankHeader (LightSourceControlsHost.sourceBase base) B.length C.length g h J+5)
        h J cut i) (LightBlockSourceCatalog.count h J) cut
      (OutputDecodeOccurrenceCode.code (scheduleSize h) (layerCount h) J k) (p : ℤ) shift
      (finiteBandPositions B.length g i) (fun t : Fin B.length => B.getD t.val 0)
      (finiteBandPositions C.length g i) (fun t : Fin C.length => C.getD t.val 0)
      ((GlobalKeyEnumeration.globalRecords h J).getD k (outputDefault h J)) :=
  SourceBandFinite.decoded H.banks hi hk

/-- The actual color/band payload with its normalized lists exposed, so
the owner records and finite source banks use the very same B/C witnesses. -/
def Normalized (μ : ℕ → ℤ) (av ae bv be cv ce tables rec vals g : ℕ) (hg : 0 < g)
    (originalA originalB originalC A B C : List ℤ)
    (hsA : A.Pairwise (· < ·)) (hsB : B.Pairwise (· < ·)) (hsC : C.Pairwise (· < ·)) (r : ℤ) : Prop :=
  let rs := sortedRecords A B C g hg hsA hsB hsC
  r=((items A.length g rs).length : ℤ) ∧
    LightBandPreprocessing.Represents μ av ae g hg originalA A hsA ∧
    LightBandPreprocessing.Represents μ bv be g hg originalB B hsB ∧
    LightBandPreprocessing.Represents μ cv ce g hg originalC C hsC ∧
    LightBandEnumeration.Tables μ tables
      (family (fun i => A.getD i 0) A.length g hg (LightSortedBands.getD_strict hsA))
      (family (fun i => B.getD i 0) B.length g hg (LightSortedBands.getD_strict hsB))
      (family (fun i => C.getD i 0) C.length g hg (LightSortedBands.getD_strict hsC)) ∧
    Seg μ rec (cells rs) ∧
    BandRawA.Stored μ vals (LightBandRawA.ownerBase vals rs.length g)
      (LightBandRawA.positionBase vals rs.length g) (fun i => A.getD i 0) (items A.length g rs)

theorem Normalized.to_output {μ : ℕ → ℤ} {av ae bv be cv ce tables rec vals g : ℕ} {hg : 0 < g}
    {originalA originalB originalC A B C : List ℤ}
    {hsA : A.Pairwise (· < ·)} {hsB : B.Pairwise (· < ·)} {hsC : C.Pairwise (· < ·)} {r : ℤ}
    (H : Normalized μ av ae bv be cv ce tables rec vals g hg originalA originalB originalC A B C hsA hsB hsC r) :
    LightBandRawAColor.Output μ av ae bv be cv ce tables rec vals g hg originalA originalB originalC r :=
  ⟨A,hsA,B,hsB,C,hsC,H⟩

theorem Normalized.of_output {μ : ℕ → ℤ} {av ae bv be cv ce tables rec vals g : ℕ} {hg : 0 < g}
    {originalA originalB originalC : List ℤ} {r : ℤ}
    (H : LightBandRawAColor.Output μ av ae bv be cv ce tables rec vals g hg originalA originalB originalC r) :
    ∃ (A : List ℤ) (hsA : A.Pairwise (· < ·))
      (B : List ℤ) (hsB : B.Pairwise (· < ·)) (C : List ℤ) (hsC : C.Pairwise (· < ·)),
      Normalized μ av ae bv be cv ce tables rec vals g hg originalA originalB originalC A B C hsA hsB hsC r := H

end ThreeSum.SourceFiniteData
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


