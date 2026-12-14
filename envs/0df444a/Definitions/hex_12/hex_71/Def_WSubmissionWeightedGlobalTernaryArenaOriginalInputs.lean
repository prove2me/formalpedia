-- Prove2me | Definitions.hex_12.hex_71.Def_WSubmissionWeightedGlobalTernaryArenaOriginalInputs
-- name    : WSubmissionWeightedGlobalTernaryArenaOriginalInputs
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:50:34.923808+00:00
-- url     : https://prove2.me/theorems/12719bde-7433-5f08-9d90-9698e73fe68a
-- title:
--   W module Submission.Weighted.Global.TernaryArenaOriginalInputs
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_68.hex_9d.Def_WSubmissionWeightedGlobalTernaryArenaSeedData
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaPrefixInputs
open Light WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSeedData TernaryExtensionEncoding
variable {p : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]

/-- Reads made by the original-feature and extension-menu initializers. All
addresses are in the immutable input prefix, before the arena. -/
structure Originals (I : Input) (A : Inputs) (seedCount featureBound tagBound positionCap : ℕ)
    (ℓ : E→ₗ[ZMod p] ZMod p) (seeds : ℕ→E×E)
    (L R O : ℕ→ℕ→ℤ) (initial : ℕ→ℤ) : Prop where
  BEnd : A.Bmatrix+I.nB*(A.J+2)≤I.free
  CEnd : A.Cmatrix+I.nC*(A.J+2)≤I.free
  OEnd : A.Omatrix+I.requesterCount*(A.J+2)≤I.free
  menuEnd : A.menu+seedCount*(A.J+2)≤I.free
  positionEnd : A.positions+I.requesterCount≤I.free
  leftEnd : A.leftTagged+I.nB*(A.J+2)≤I.free
  rightEnd : A.rightTagged+I.nC*(A.J+2)≤I.free
  feature : featureBound<p
  BBound : ∀i<I.nB,∀t<A.J+2, |L i t|≤(featureBound : ℤ)
  CBound : ∀i<I.nC,∀t<A.J+2, |R i t|≤(featureBound : ℤ)
  OBound : ∀i<I.requesterCount,∀t<A.J+2, |O i t|≤(featureBound : ℤ)
  leftBound : ∀i<I.nB,∀t<A.J+2, |L i t|≤(tagBound : ℤ)
  rightBound : ∀i<I.nC,∀t<A.J+2, |R i t|≤(tagBound : ℤ)
  BRead : ∀i<I.nB,∀k<A.J+2, initial (A.Bmatrix+i*(A.J+2)+k)=
    physical (J := A.J) (fun i t => L i t.val) i k
  CRead : ∀i<I.nC,∀k<A.J+2, initial (A.Cmatrix+i*(A.J+2)+k)=
    physical (J := A.J) (fun i t => R i t.val) i k
  ORead : ∀i<I.requesterCount,∀k<A.J+2, initial (A.Omatrix+i*(A.J+2)+k)=
    physical (J := A.J) (fun i t => O i t.val) i k
  menuRead : ∀ordinal<seedCount,∀(k : ℕ) (hk : k<A.J+2),
    initial (A.menu+ordinal*(A.J+2)+k)=
      (TernaryOriginalRowMenu.seedRow (A.J+2) ℓ (seeds ordinal) (digitOrder A.J ⟨k,hk⟩)).val
  positionRead : ∀i<I.requesterCount,initial (A.positions+i)=(I.positions i : ℤ)
  positionBound : ∀i<I.requesterCount,I.positions i≤positionCap
  leftRead : ∀i<I.nB,∀t<A.J+2,
    initial (A.leftTagged+i*(A.J+2)+TernarySignedLayout.offset A.J t)=L i t
  rightRead : ∀i<I.nC,∀t<A.J+2,
    initial (A.rightTagged+i*(A.J+2)+TernarySignedLayout.offset A.J t)=R i t


/-- Actual arena/header initialization preserves the original prefix
certificate whenever it keeps all cells before the arena free pointer. -/
theorem Originals.of_kept {I : Input} {A : Inputs} {seedCount featureBound tagBound positionCap : ℕ}
    {ℓ : E→ₗ[ZMod p] ZMod p} {seeds : ℕ→E×E} {L R O : ℕ→ℕ→ℤ} {μ ν : ℕ→ℤ}
    (H : Originals I A seedCount featureBound tagBound positionCap ℓ seeds L R O μ)
    (hk : Kept μ ν I.free) : Originals I A seedCount featureBound tagBound positionCap ℓ seeds L R O ν := by
  have cell_lt {base count i k : ℕ} (hend : base+count*(A.J+2)≤I.free)
      (hi : i<count) (hki : k<A.J+2) : base+i*(A.J+2)+k<I.free := by nlinarith
  exact { H with
    BRead:=fun i hi k hki => (hk _ (cell_lt H.BEnd hi hki)).trans (H.BRead i hi k hki)
    CRead:=fun i hi k hki => (hk _ (cell_lt H.CEnd hi hki)).trans (H.CRead i hi k hki)
    ORead:=fun i hi k hki => (hk _ (cell_lt H.OEnd hi hki)).trans (H.ORead i hi k hki)
    menuRead:=fun ordinal ho k hki => (hk _ (cell_lt H.menuEnd ho hki)).trans (H.menuRead ordinal ho k hki)
    positionRead:=fun i hi => (hk _ (by have hh:=H.positionEnd;omega)).trans (H.positionRead i hi)
    leftRead:=fun i hi t ht => (hk _ (cell_lt H.leftEnd hi (TernarySignedLayout.offset_lt ht))).trans (H.leftRead i hi t ht)
    rightRead:=fun i hi t ht => (hk _ (cell_lt H.rightEnd hi (TernarySignedLayout.offset_lt ht))).trans (H.rightRead i hi t ht) }

end ThreeSum.WeightedGlobalArenaPrefixInputs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


