-- Prove2me | Definitions.hex_6e.hex_2d.Def_WSubmissionWeightedGlobalTernaryArenaSeedDataReads
-- name    : WSubmissionWeightedGlobalTernaryArenaSeedDataReads
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:30:07.89187+00:00
-- url     : https://prove2.me/theorems/6e2daf9b-0086-5909-bc18-8df3458c5939
-- title:
--   W module Submission.Weighted.Global.TernaryArenaSeedDataReads
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_55.hex_3c.Def_WSubmissionWeightedGlobalTernaryArenaSeedPrimitiveGuards
import Definitions.hex_68.hex_9d.Def_WSubmissionWeightedGlobalTernaryArenaSeedData
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaSeedDataReads
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaLayout WeightedGlobalArenaSeedCandidate
open LightWeightedGlobalSeedScoreFactory WeightedGlobalArenaSeedData TernaryExtensionEncoding TernaryOriginalRowMenu
variable {p : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
set_option maxHeartbeats 6000000

/-- The old packed keys and backend menu coefficients need no extra range
or digit-span assumptions beyond their actual mathematical construction. -/
theorem reads (I : Input) (A : Inputs) (r b ordinal positionCap : ℕ)
    (ℓ : E→ₗ[ZMod p] ZMod p) (seed : E×E)
    (row : ℕ→(Fin (A.J+2)→ZMod p)→ₗ[ZMod p] ZMod p)
    (L R O : ℕ→Fin (A.J+2)→ℤ) (rows : List (Fin A.J→ZMod p))
    (catalog : ℕ→ℕ→ℕ) (μ : ℕ→ℤ)
    (hBend : A.Bmatrix+I.nB*(A.J+2)≤I.free)
    (hCend : A.Cmatrix+I.nC*(A.J+2)≤I.free)
    (hOend : A.Omatrix+I.requesterCount*(A.J+2)≤I.free)
    (hMenuEnd : A.menu+ordinal*(A.J+2)+(A.J+2)≤I.free)
    (hPositionEnd : A.positions+I.requesterCount≤I.free)
    (hb : b<p)
    (bL : ∀i<I.nB,∀t, |L i t|≤(b : ℤ))
    (bR : ∀i<I.nC,∀t, |R i t|≤(b : ℤ))
    (bO : ∀i<I.requesterCount,∀t, |O i t|≤(b : ℤ))
    (hL : ∀i<I.nB,∀k<A.J+2, μ (A.Bmatrix+i*(A.J+2)+k)=physical L i k)
    (hR : ∀i<I.nC,∀k<A.J+2, μ (A.Cmatrix+i*(A.J+2)+k)=physical R i k)
    (hO : ∀i<I.requesterCount,∀k<A.J+2, μ (A.Omatrix+i*(A.J+2)+k)=physical O i k)
    (hCoeff : ∀(k : ℕ) (hk : k<A.J+2), μ (A.menu+ordinal*(A.J+2)+k)=
      (seedRow (A.J+2) ℓ seed (digitOrder A.J ⟨k,hk⟩)).val)
    (oldB : ∀i<I.nB, μ (addr I.free I.capacity 4+i)=(coefficientCode (hash row r L i) : ℤ))
    (oldC : ∀i<I.nC, μ (addr I.free I.capacity 5+i)=(coefficientCode (hash row r R i) : ℤ))
    (oldO : ∀i<I.requesterCount, μ (addr I.free I.capacity 6+i)=(coefficientCode (hash row r O i) : ℤ))
    (hRep : TernaryStoredSpan.Represents catalog (p^r) (rows.map (TernaryPhysicalDigitSpan.reversal A.J)))
    (hCatalog : ∀k<p^r,∀i<A.J, catalog k i<p)
    (hCatalogRead : ∀k<p^r,∀i<A.J, μ (addr I.free I.capacity 7+A.J*k+i)=(catalog k i : ℤ))
    (hPos : ∀i<I.requesterCount, μ (A.positions+i)=(I.positions i : ℤ))
    (hPosBound : ∀i<I.requesterCount, I.positions i≤positionCap) :
    WeightedGlobalArenaSeedPrimitiveGuards.Reads I A ordinal
      (data I A r b ordinal ℓ seed row L R O rows catalog) μ positionCap := by
  have value_bound {n : ℕ} (V : ℕ→Fin (A.J+2)→ℤ)
      (h : ∀i<n,∀t, |V i t|≤(b : ℤ)) :
      ∀i<n,∀k<A.J+2, |physical V i k|≤(b : ℤ) := by
    intro i hi k hk
    simpa only [physical,dif_pos hk] using h i hi (digitOrder A.J ⟨k,hk⟩)
  refine {
    matrixB:=hBend
    matrixC:=hCend
    matrixO:=hOend
    menu:=hMenuEnd
    positions:=hPositionEnd
    bB:=hb
    bC:=hb
    bO:=hb
    Bbound:=value_bound L bL
    Cbound:=value_bound R bR
    Obound:=value_bound O bO
    coeffBound:=?_
    oldB:=?_
    oldC:=?_
    oldO:=?_
    BRead:=hL
    CRead:=hR
    ORead:=hO
    coeffRead:=?_
    oldBRead:=oldB
    oldCRead:=oldC
    oldORead:=oldO
    represents:=by
      change TernaryStoredSpan.Represents catalog (p^((r+1)-1)) (rows.map (TernaryPhysicalDigitSpan.reversal A.J))
      set_option backward.isDefEq.respectTransparency false in
        simpa only [Nat.add_sub_cancel] using hRep
    catalogBound:=by simpa only [data,config,Nat.add_sub_cancel] using hCatalog
    catalogRead:=by simpa only [data,config,Nat.add_sub_cancel] using hCatalogRead
    digits:=?_
    positionRead:=hPos
    positionBound:=hPosBound }
  · intro k hk
    simpa only [data,dif_pos hk] using (seedRow (A.J+2) ℓ seed (digitOrder A.J ⟨k,hk⟩)).val_lt.le
  · intro i hi
    simpa only [data,config,Nat.add_sub_cancel] using coefficientCode_lt (hash row r L i)
  · intro i hi
    simpa only [data,config,Nat.add_sub_cancel] using coefficientCode_lt (hash row r R i)
  · intro i hi
    simpa only [data,config,Nat.add_sub_cancel] using coefficientCode_lt (hash row r O i)
  · intro k hk
    simpa only [data,dif_pos hk,Config.row,config] using hCoeff k hk
  · intro i hi
    change (if hk : i<A.J+2 then (seedRow (A.J+2) ℓ seed (digitOrder A.J ⟨i,hk⟩)).val else 0)=
      LightStoredSpan.rowValues (TernaryPhysicalDigitSpan.physicalDigits (seedRow (A.J+2) ℓ seed)) i
    rw [dif_pos (show i<A.J+2 by omega),LightStoredSpan.rowValues,dif_pos hi,
      TernaryPhysicalDigitSpan.physicalDigits_val]
    congr 2
    apply Fin.ext
    simp only [digitOrder,Equiv.coe_fn_mk,TernarySignedLayout.offset]
    rw [if_pos hi]

end ThreeSum.WeightedGlobalArenaSeedDataReads
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


