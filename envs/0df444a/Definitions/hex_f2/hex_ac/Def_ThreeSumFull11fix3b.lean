-- Prove2me | Definitions.hex_f2.hex_ac.Def_ThreeSumFull11fix3b
-- name    : ThreeSumFull11fix3b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:17:30.018622+00:00
-- url     : https://prove2.me/theorems/f2ac8d55-bed4-55d4-8123-3e5a72edd295
-- title:
--   ThreeSumFull11fix3b
-- statement:
--   ThreeSumFull11fix3b is a split continuation chunk in the ThreeSum development, following the published chunk 11fix3a. It contains units 9-18 (LightSignedLeafGeneral through LightReportingSuffixBatch) of the former chunk 11fix2 development, with the same statements and proofs. This chunk continues the light-suffix reporting construction for the three-sum argument.
-- source:
--   Local v4.33.1 port; see handoffs/threesum/11fix3b/chunk_11fix3b.lean (gate run176).

import Definitions.hex_97.hex_c7.Def_ThreeSumFull11fix3a
import Mathlib
import Mathlib.Data.Finset.Max

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightSignedLeafGeneral (from Submission/Submission/ThreeSum/LightSignedLeafGeneral.lean) -/

/-!
# Signed leaves with arbitrary prefix overlap

Two bounded width scans construct the actual prefix unions and their
cardinalities. The compact source-table reads and signed multiplication
then give the same leaf function used by the sparse query theorem.
-/

namespace ThreeSum.LightSignedLeafGeneral

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- The arguments agree with `LightSignedLeaf`; no disjointness is required.
One extra scratch cell receives each actual union cardinality. -/
def body (pUnion pLookup pSign : ℕ) : Stmt :=
  (Stmt.seq (
  .call pUnion [v 0,v 3,v 4,v 8,v 11,(Expr.op Op.add (v 11 ) ( k 1))] 12 ) (Stmt.seq (
  .set 13 (M (v 11)) ) (Stmt.seq (
  .call pLookup [v 0,v 1,v 13,v 12,v 2,v 9,(Expr.op Op.add (v 11 ) ( k 1))] 14 ) (Stmt.seq (
  .call pUnion [v 0,v 5,v 6,v 8,v 11,(Expr.op Op.add (v 11 ) ( k 1))] 15 ) (Stmt.seq (
  .set 16 (M (v 11)) ) (Stmt.seq (
  .call pLookup [v 0,v 1,v 16,v 15,v 2,v 10,(Expr.op Op.add (v 11 ) ( k 1))] 17 ) (Stmt.seq (
  .set 18 ((Expr.op Op.mul (v 14 ) ( v 17))) ) (
  .call pSign [v 18,v 7] 0
))))))))

def time (W : ℕ) : ℕ :=
  2*LightMaskUnion.time W+2*LightStageLookup.time W+LightSign.time W+160

theorem meets {pMain pUnion pLookup pSign pSize pAddress pSetup pBuild pFill pRow pLinear pPowers pRank pOffset pErase : ℕ}
    (hmain : P[pMain]? = some (body pUnion pLookup pSign))
    (hUnion : P[pUnion]? = some (LightMaskUnion.body pPowers pErase))
    (hLookup : P[pLookup]? = some (LightStageLookup.body pSize pAddress))
    (hSign : P[pSign]? = some LightSign.body)
    (hSize : P[pSize]? = some (LightDownsetSize.body pSetup pOffset))
    (hAddress : P[pAddress]? = some (LightDownsetAddress.body pSetup pOffset))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {W cut stage baseL baseR work B D d : ℕ}
    (preL preR S : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ work)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (hcardL : (preL ∪ S).card ≤ cut) (hcardR : (preR ∪ S).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hd : d+W+6 ≤ lim.depth) :
    Meets lim P pMain d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        S.card,subsetMask S,baseL,baseR,work] μ (time W)
      (fun r μ' => r = SignedLeaf.value f g stage preL preR S ∧ Kept μ μ' work) := by
  have hScard : S.card ≤ W := by simpa using Finset.card_le_univ S
  have hCL : (preL ∪ S).card ≤ W := hcardL.trans hcut
  have hCR : (preR ∪ S).card ≤ W := hcardR.trans hcut
  have hpowWord : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^(W+1) ≤ (W+1)*2^(W+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact (by exact_mod_cast hh : ((2^(W+1) : ℕ) : ℤ) ≤ (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  have haddrL : LightStageLookup.readAddr cut baseL stage (preL ∪ S) < work := by
    have hr := subsetRank_lt hcardL
    have hm := Nat.mul_le_mul_right (downsetCap W cut) (Nat.succ_le_succ hstage)
    unfold LightStageLookup.readAddr
    simp only [Nat.succ_mul] at hm hdataL
    omega
  have haddrR : LightStageLookup.readAddr cut baseR stage (preR ∪ S) < work := by
    have hr := subsetRank_lt hcardR
    have hm := Nat.mul_le_mul_right (downsetCap W cut) (Nat.succ_le_succ hstage)
    unfold LightStageLookup.readAddr
    simp only [Nat.succ_mul] at hm hdataR
    omega
  have hreadL : μ (LightStageLookup.readAddr cut baseL stage (preL ∪ S)) =
      SubsetStages.stageValue f stage (preL ∪ S) := by
    simpa only [LightStageLookup.readAddr,LightZetaStages.stageBase] using hstoredL stage hstage _ hcardL
  have hreadR : μ (LightStageLookup.readAddr cut baseR stage (preR ∪ S)) =
      SubsetStages.stageValue g stage (preR ∪ S) := by
    simpa only [LightStageLookup.readAddr,LightZetaStages.stageBase] using hstoredR stage hstage _ hcardR
  have hproduct : |SubsetStages.stageValue f stage (preL ∪ S)*
      SubsetStages.stageValue g stage (preR ∪ S)| ≤ lim.word := by
    rw [abs_mul]
    have h₁ := SubsetStages.stageValue_abs_le f hf stage hstage (preL ∪ S) hcardL
    have h₂ := SubsetStages.stageValue_abs_le g hg stage hstage (preR ∪ S) hcardR
    have hh := mul_le_mul h₁ h₂ (abs_nonneg _) (Int.natCast_nonneg _)
    exact hh.trans (by simpa only [Nat.cast_mul] using hproductWord)
  apply Meets.of_body hmain
  unfold body time
  have huL := LightMaskUnion.meets (d := d+1) (μ := μ) (dst := work) (work := work+1)
    hUnion C.powers hErase preL S hw (by omega) (by omega) hpowWord (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (huL _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen huL ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskUnion.time, LightStageLookup.time, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> omega)
      on_goal -1 => (rintro maskL μ₁ ⟨hmaskL,hcardReadL,hpowersL,hkeepUL⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkeepL₁ : Kept μ μ₁ work := by
    intro i hi
    exact hkeepUL i ⟨by omega,Or.inl hi⟩
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((preL ∪ S).card : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcardReadL, LightMaskUnion.time, LightStageLookup.time, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcardReadL, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcardReadL, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hreadL₁ : μ₁ (LightStageLookup.readAddr cut baseL stage (preL ∪ S)) =
      SubsetStages.stageValue f stage (preL ∪ S) := (hkeepL₁ _ haddrL).trans hreadL
  have hcL := LightStageLookup.meets (d := d+1) (μ := μ₁) (work := work+1)
    hLookup hSize hAddress C hOffset (preL ∪ S) _ hw hcut (by omega) hspace hword hcardL hstage hreadL₁ (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcL _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcL ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmaskL, LightMaskUnion.time, LightStageLookup.time, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmaskL, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmaskL, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> omega)
      on_goal -1 => (rintro left μ₂ ⟨hleft,hkeepLR⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkeepL₂ : Kept μ μ₂ work := by
    intro i hi
    exact (hkeepLR i (by omega)).trans (hkeepL₁ i hi)
  have huR := LightMaskUnion.meets (d := d+1) (μ := μ₂) (dst := work) (work := work+1)
    hUnion C.powers hErase preR S hw (by omega) (by omega) hpowWord (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (huR _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen huR ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskUnion.time, LightStageLookup.time, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> omega)
      on_goal -1 => (rintro maskR μ₃ ⟨hmaskR,hcardReadR,hpowersR,hkeepUR⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkeepR₁ : Kept μ μ₃ work := by
    intro i hi
    exact (hkeepUR i ⟨by omega,Or.inl hi⟩).trans (hkeepL₂ i hi)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((preR ∪ S).card : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcardReadR, LightMaskUnion.time, LightStageLookup.time, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcardReadR, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcardReadR, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hreadR₁ : μ₃ (LightStageLookup.readAddr cut baseR stage (preR ∪ S)) =
      SubsetStages.stageValue g stage (preR ∪ S) := (hkeepR₁ _ haddrR).trans hreadR
  have hcR := LightStageLookup.meets (d := d+1) (μ := μ₃) (work := work+1)
    hLookup hSize hAddress C hOffset (preR ∪ S) _ hw hcut (by omega) hspace hword hcardR hstage hreadR₁ (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcR _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcR ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmaskR, LightMaskUnion.time, LightStageLookup.time, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmaskR, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmaskR, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> omega)
      on_goal -1 => (rintro right μ₄ ⟨hright,hkeepRR⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkeepR₂ : Kept μ μ₄ work := by
    intro i hi
    exact (hkeepRR i (by omega)).trans (hkeepR₁ i hi)
  have hpBound := abs_le.mp hproduct
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (SubsetStages.stageValue f stage (preL ∪ S)*SubsetStages.stageValue g stage (preR ∪ S)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hleft, hright, LightMaskUnion.time, LightStageLookup.time, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hleft, hright, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hleft, hright, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hsign := LightSign.meets (d := d+1) (μ := μ₄) (e := S.card) hSign hw (by omega) hproduct
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hsign _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hsign ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskUnion.time, LightStageLookup.time, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskUnion.time, LightStageLookup.time, LightSign.time] <;> omega)
      on_goal -1 => (rintro res μ₅ ⟨hres,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₅
  exact ⟨hres,hkeepR₂⟩

def program : Program :=
  [body 1 2 14,LightMaskUnion.body 10 13,LightStageLookup.body 3 4,
    LightDownsetSize.body 5 12,LightDownsetAddress.body 5 12,
    LightSubsetSetup.body 6 10 11,buildBody 7 8,fillBody,rowBody 9,
    LightArray.linearBody,powTableBody,rankBody 11,LightSubsetOffset.body,
    LightMaskErase.body 13,LightSign.body]

theorem program_procs : LightSubsetSetup.Procs program 5 6 7 8 9 10 11 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {W cut stage baseL baseR work B D d : ℕ}
    (preL preR S : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ work)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (hcardL : (preL ∪ S).card ≤ cut) (hcardR : (preR ∪ S).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hd : d+W+6 ≤ lim.depth) :
    Meets lim program 0 d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        S.card,subsetMask S,baseL,baseR,work] μ (time W)
      (fun r μ' => r = SignedLeaf.value f g stage preL preR S ∧ Kept μ μ' work) :=
  meets rfl rfl rfl rfl rfl rfl program_procs rfl rfl preL preR S f g hw hcut hstage
    hdataL hdataR hspace hword hproductWord hcardL hcardR hf hg hstoredL hstoredR hd

theorem time_bound (W : ℕ) : time W ≤ 7800*(W+1)^2 := by
  have hu := LightMaskUnion.time_bound W
  have ht := LightStageLookup.time_bound W
  unfold time LightSign.time
  nlinarith

end ThreeSum.LightSignedLeafGeneral
end

section
/-! unit: Submission.ThreeSum.LightSignedLeafCell (from Submission/Submission/ThreeSum/LightSignedLeafCell.lean) -/

/-! # Writing one initial signed-product cell at its compact address -/

namespace ThreeSum.LightSignedLeafCell

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open LightZetaCell

variable {lim : Limits} {P : Program}

/-- The actual leaf and address subprograms, with all of their dependencies. -/
structure Procs (P : Program) (pLeaf pAddress : ℕ) where
  (pUnion pLookup pSign pSize pSetup pBuild pFill pRow pLinear pPowers pRank pOffset pErase : ℕ)
  leaf : P[pLeaf]? = some (LightSignedLeafGeneral.body pUnion pLookup pSign)
  union : P[pUnion]? = some (LightMaskUnion.body pPowers pErase)
  lookup : P[pLookup]? = some (LightStageLookup.body pSize pAddress)
  sign : P[pSign]? = some LightSign.body
  size : P[pSize]? = some (LightDownsetSize.body pSetup pOffset)
  address : P[pAddress]? = some (LightDownsetAddress.body pSetup pOffset)
  setup : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank
  offset : P[pOffset]? = some LightSubsetOffset.body
  erase : P[pErase]? = some (LightMaskErase.body pErase)

/-- Width, source cutoff, suffix stage, both prefix cardinalities and masks,
leaf cardinality and mask, source bases, destination, polynomial scratch. -/
def body (pLeaf pAddress : ℕ) : Stmt :=
  (Stmt.seq (
  .call pLeaf [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 12] 13 ) (Stmt.seq (
  .call pAddress [v 0,v 7,v 8,v 12] 14 ) (
  .store ((Expr.op Op.add (v 11 ) ( v 14))) (v 13)
)))

def time (W : ℕ) : ℕ := LightSignedLeafGeneral.time W+LightDownsetAddress.time W+70

theorem meets {pMain pLeaf pAddress : ℕ}
    (hmain : P[pMain]? = some (body pLeaf pAddress)) (C : Procs P pLeaf pAddress)
    {μ : ℕ → ℤ} {W sourceCut boxCut stage baseL baseR dst work B D d : ℕ}
    (preL preR S : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ work)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ work)
    (hdst : dst+downsetCap W boxCut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (hS : S.card ≤ boxCut)
    (hcardL : (preL ∪ S).card ≤ sourceCut) (hcardR : (preR ∪ S).card ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hd : d+W+7 ≤ lim.depth) :
    Meets lim P pMain d
      [W,sourceCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        S.card,subsetMask S,baseL,baseR,dst,work] μ (time W)
      (fun _ μ' => μ' (dst+subsetRank S) = SignedLeaf.value f g stage preL preR S ∧
        KeptExcept μ μ' work (dst+subsetRank S)) := by
  have hr := subsetRank_lt hS
  have hv : |SignedLeaf.value f g stage preL preR S| ≤ lim.word :=
    (SignedLeaf.abs_value_le f g stage preL preR S hstage hcardL hcardR hf hg).trans hproductWord
  have hvBounds := abs_le.mp hv
  apply Meets.of_body hmain
  unfold body time
  have hl := LightSignedLeafGeneral.meets (d := d+1) (μ := μ)
    C.leaf C.union C.lookup C.sign C.size C.address C.setup C.offset C.erase
    preL preR S f g hw hcut hstage hdataL hdataR hspace hword hproductWord
    hcardL hcardR hf hg hstoredL hstoredR (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSignedLeafGeneral.time, LightDownsetAddress.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> omega)
      on_goal -1 => (rintro value μ₁ ⟨hvalue,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have ha := LightDownsetAddress.meets (d := d+1) (μ := μ₁) (work := work)
    C.address C.setup C.offset hw (by omega) hword (subsetMask_isMask S) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (ha _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen ha ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSignedLeafGeneral.time, LightDownsetAddress.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> omega)
      on_goal -1 => (rintro rank μ₂ ⟨hrank,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hrankS : rank = (subsetRank S : ℤ) := hrank
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+subsetRank S) (SignedLeaf.value f g stage preL preR S) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrankS, hvalue, LightSignedLeafGeneral.time, LightDownsetAddress.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrankS, hvalue, LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrankS, hvalue, LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp,?_⟩
  intro i hi hne
  change Function.update μ₂ (dst+subsetRank S) (SignedLeaf.value f g stage preL preR S) i = _
  rw [Function.update_of_ne hne]
  exact (hkeep₂ i hi).trans (hkeep₁ i hi)

def program : Program :=
  [body 1 5,LightSignedLeafGeneral.body 2 3 15,LightMaskUnion.body 11 14,
    LightStageLookup.body 4 5,LightDownsetSize.body 6 13,LightDownsetAddress.body 6 13,
    LightSubsetSetup.body 7 11 12,buildBody 8 9,fillBody,rowBody 10,
    LightArray.linearBody,powTableBody,rankBody 12,LightSubsetOffset.body,
    LightMaskErase.body 14,LightSign.body]

def procs : Procs program 1 5 where
  pUnion := 2
  pLookup := 3
  pSign := 15
  pSize := 4
  pSetup := 6
  pBuild := 7
  pFill := 8
  pRow := 9
  pLinear := 10
  pPowers := 11
  pRank := 12
  pOffset := 13
  pErase := 14
  leaf := rfl
  union := rfl
  lookup := rfl
  sign := rfl
  size := rfl
  address := rfl
  setup := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl
  erase := rfl

theorem time_bound (W : ℕ) : time W ≤ 9300*(W+1)^2 := by
  have hl := LightSignedLeafGeneral.time_bound W
  have ha := LightDownsetAddress.time_bound W
  have hp : 1 ≤ (W+1)^2 := Nat.one_le_pow' 2 W
  unfold time
  omega

end ThreeSum.LightSignedLeafCell
end

section
/-! unit: Submission.ThreeSum.LightSignedLeafBatch (from Submission/Submission/ThreeSum/LightSignedLeafBatch.lean) -/

/-! # Initial signed-product table writes on one actual mask layer -/

namespace ThreeSum.LightSignedLeafBatch

open Light ThreeSum.SubsetAddress ThreeSum.LightZetaCell ThreeSum.MaskDecode

variable {lim : Limits} {P : Program}

theorem storedThrough_of_on {W cut base : ℕ} {μ μ' : ℕ → ℤ}
    {f : Finset (Fin W) → ℤ}
    (h : LightZetaStages.StoredThrough μ base cut f W)
    (hkeep : ∀ i, base ≤ i → i < base+(W+1)*downsetCap W cut → μ' i = μ i) :
    LightZetaStages.StoredThrough μ' base cut f W := by
  intro j hj S hS
  have hr := subsetRank_lt hS
  have hm := Nat.mul_le_mul_right (downsetCap W cut) (Nat.succ_le_succ hj)
  simp only [Nat.succ_mul] at hm
  have he := hkeep (base+j*downsetCap W cut+subsetRank S) (by omega) (by
    simp only [Nat.succ_mul]
    omega)
  exact he.trans (h j hj S hS)

/-- Width, source cutoff, suffix stage, both prefix cardinalities and masks,
layer cardinality, number of masks, mask base, source bases, output, scratch. -/
def body (pCell : ℕ) : Stmt :=
  .for 14 (v 8)
    (.call pCell [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,M ((Expr.op Op.add (v 9 ) ( v 14))),
      v 10,v 11,v 12,v 13] 15)

def time (W n : ℕ) : ℕ := n*(LightSignedLeafCell.time W+55)+20

def values {W : ℕ} (μ : ℕ → ℤ) (dst : ℕ) (masks : List ℕ)
    (weight : Finset (Fin W) → ℤ) (S : Finset (Fin W)) : ℤ :=
  if subsetMask S ∈ masks then weight S else μ (dst+subsetRank S)

def Inv {W : ℕ} (μ : ℕ → ℤ) (sourceCut boxCut stage cardinal maskBase baseL baseR dst work : ℕ)
    (masks : List ℕ) (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,sourceCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      cardinal,masks.length,maskBase,baseL,baseR,dst,work,j,r],μ'⟩ ∧
    KeptBut μ μ' work dst (downsetCap W boxCut) ∧
    TableAt μ' dst boxCut
      (values μ dst (masks.take j) (SignedLeaf.value f g stage preL preR))

theorem meets {pMain pCell pLeaf pAddress : ℕ}
    (hmain : P[pMain]? = some (body pCell))
    (hcell : P[pCell]? = some (LightSignedLeafCell.body pLeaf pAddress))
    (C : LightSignedLeafCell.Procs P pLeaf pAddress)
    {μ : ℕ → ℤ} {W sourceCut boxCut stage cardinal maskBase baseL baseR dst work B D d : ℕ}
    (masks : List ℕ) (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ work)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ work)
    (hdst : dst+downsetCap W boxCut ≤ work) (hmasks : maskBase+masks.length ≤ work)
    (hsepL : Apart baseL ((W+1)*downsetCap W sourceCut) dst (downsetCap W boxCut))
    (hsepR : Apart baseR ((W+1)*downsetCap W sourceCut) dst (downsetCap W boxCut))
    (hsepMasks : Apart maskBase masks.length dst (downsetCap W boxCut))
    (hspace : work+1+LightPascal.tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (hpreL : preL.card+boxCut ≤ sourceCut) (hpreR : preR.card+boxCut ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hseg : SegN μ maskBase masks)
    (hvalid : ∀ m ∈ masks, IsMask W cardinal m) (hcardinal : cardinal ≤ boxCut)
    (hd : d+W+8 ≤ lim.depth) :
    Meets lim P pMain d
      [W,sourceCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        cardinal,masks.length,maskBase,baseL,baseR,dst,work] μ (time W masks.length)
      (fun _ μ' => TableAt μ' dst boxCut
        (values μ dst masks (SignedLeaf.value f g stage preL preR)) ∧
        KeptBut μ μ' work dst (downsetCap W boxCut)) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ sourceCut boxCut stage cardinal maskBase baseL baseR dst work masks preL preR f g)
    masks.length (LightSignedLeafCell.time W+40) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,μ,?_,SameOn.refl,?_⟩
    · simp [update_frame_setLocal]
      change frame [(W : ℤ),sourceCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        cardinal,masks.length,maskBase,baseL,baseR,dst,work,0] =
        frame ([(W : ℤ),sourceCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
          cardinal,masks.length,maskBase,baseL,baseR,dst,work,0] ++ [0])
      exact (frame_append_zeros _ 1).symm
    · intro S hS
      simp [values]
  case round =>
    rintro j _ hj _ ⟨r,μ',rfl,hkept,hout⟩
    let m := masks[j]
    have hm : IsMask W cardinal m := hvalid m (List.getElem_mem hj)
    let S := decode W m
    have hScard : S.card = cardinal := by
      dsimp only [S]
      rw [decode_card hm.1,hm.2]
    have hSmask : subsetMask S = m := subsetMask_decode hm.1
    have hS : S.card ≤ boxCut := hScard.trans_le hcardinal
    have hrS := subsetRank_lt hS
    have hL : (preL ∪ S).card ≤ sourceCut :=
      (Finset.card_union_le _ _).trans ((Nat.add_le_add_left hS _).trans hpreL)
    have hR : (preR ∪ S).card ≤ sourceCut :=
      (Finset.card_union_le _ _).trans ((Nat.add_le_add_left hS _).trans hpreR)
    have hsourceL : LightZetaStages.StoredThrough μ' baseL sourceCut f W :=
      storedThrough_of_on hstoredL (by
        intro i hi₀ hi₁
        exact hkept i ⟨by omega,by omega⟩)
    have hsourceR : LightZetaStages.StoredThrough μ' baseR sourceCut g W :=
      storedThrough_of_on hstoredR (by
        intro i hi₀ hi₁
        exact hkept i ⟨by omega,by omega⟩)
    have hmaskread : μ' (maskBase+j) = (m : ℤ) :=
      (hkept _ ⟨by omega,by omega⟩).trans (hseg.getElem hj)
    have hc := LightSignedLeafCell.meets (d := d+1) hcell C preL preR S f g
      hw hcut hstage hdataL hdataR hdst hspace hword hproductWord hS hL hR
      hf hg hsourceL hsourceR (by omega)
    rw [hScard,hSmask] at hc
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmaskread, LightSignedLeafCell.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmaskread, LightSignedLeafCell.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmaskread, LightSignedLeafCell.time] <;> omega)
      on_goal -1 => (rintro res μ'' ⟨hnew,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,res,μ'',?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      exact (hkeep i hi.1 (by omega)).trans (hkept i hi)
    · intro T hT
      have hrT := subsetRank_lt hT
      have htake : masks.take (j+1) = masks.take j ++ [m] := by
        simpa only [m] using List.take_succ_eq_append_getElem (l := masks) hj
      by_cases heq : T = S
      · subst T
        rw [hnew]
        simp [values,htake,hSmask]
      · have hrne : dst+subsetRank T ≠ dst+subsetRank S := by
          intro hh
          exact heq (subsetRank_injective W (Nat.add_left_cancel hh))
        have hmne : subsetMask T ≠ m := by
          intro hh
          exact heq (subsetMask_injective W (hh.trans hSmask.symm))
        rw [hkeep _ (by omega) hrne,hout T hT]
        simp only [values,htake,List.mem_append,List.mem_singleton,hmne,or_false]
  case done =>
    rintro _ _ ⟨r,μ',rfl,hkept,hout⟩
    exact ⟨by simpa only [List.take_length] using hout,hkept⟩
  case bound =>
    rintro j _ hj _ ⟨r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

theorem values_layer {W cardinal : ℕ} (μ : ℕ → ℤ) (dst : ℕ)
    (weight : Finset (Fin W) → ℤ) (S : Finset (Fin W)) :
    values μ dst (enumerateLayer W cardinal) weight S =
      if S.card = cardinal then weight S else μ (dst+subsetRank S) := by
  have hm := subsetMask_isMask S
  simp only [values,mem_enumerateLayer,IsMask,hm.1,true_and,hm.2]

theorem time_bound (W n : ℕ) : time W n ≤ 9400*(W+1)^2*(n+1) := by
  have h := LightSignedLeafCell.time_bound W
  have hmul := Nat.mul_le_mul_left n h
  have hpoly : 1 ≤ (W+1)^2 := Nat.one_le_pow' 2 W
  have hsmall := Nat.mul_le_mul_left n (show 55 ≤ 100*(W+1)^2 by omega)
  unfold time
  nlinarith

end ThreeSum.LightSignedLeafBatch
end

section
/-! unit: Submission.ThreeSum.LightSignedLeafTable (from Submission/Submission/ThreeSum/LightSignedLeafTable.lean) -/

/-!
# Constructing the compact initial signed-product table

This program enumerates each stored cardinality layer, evaluates every
leaf through actual source-stage reads, and writes its exact compact
address. It allocates a downset-sized mask buffer and polynomial scratch.
-/

namespace ThreeSum.LightSignedLeafTable

open Light ThreeSum.SubsetAddress ThreeSum.LightZetaCell
open ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def enumBudget (W cut : ℕ) : ℕ := 800*(W+1)*(downsetCap W cut+1)
def batchBudget (W cut : ℕ) : ℕ := 9400*(W+1)^2*(downsetCap W cut+1)
def roundBudget (W cut : ℕ) : ℕ := enumBudget W cut+batchBudget W cut+80

def roundBody (pEnumSetup pBatch : ℕ) : Stmt :=
  (Stmt.seq (
  .call pEnumSetup [v 0,v 13,v 11,v 12] 14 ) (
  .call pBatch [v 0,v 1,v 3,v 4,v 5,v 6,v 7,v 13,v 14,v 11,v 8,v 9,v 10,v 12] 15
))

/-- Width, source and box cutoffs, suffix stage, two prefix cardinalities and
masks, source bases, destination, mask buffer, polynomial scratch. -/
def body (pEnumSetup pBatch : ℕ) : Stmt :=
  .for 13 ((Expr.op Op.add (v 2 ) ( k 1))) (roundBody pEnumSetup pBatch)

def time (W cut : ℕ) : ℕ := (cut+1)*(roundBudget W cut+20)+20

def stageValues {W : ℕ} (μ : ℕ → ℤ) (dst j : ℕ)
    (weight : Finset (Fin W) → ℤ) (S : Finset (Fin W)) : ℤ :=
  if S.card < j then weight S else μ (dst+subsetRank S)

def Inv {W : ℕ} (μ : ℕ → ℤ) (sourceCut boxCut stage baseL baseR dst maskBase work : ℕ)
    (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ (n r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      baseL,baseR,dst,maskBase,work,j,n,r],μ'⟩ ∧
    KeptBut μ μ' maskBase dst (downsetCap W boxCut) ∧
    TableAt μ' dst boxCut (stageValues μ dst j (SignedLeaf.value f g stage preL preR))

theorem meets {pMain pEnumSetup pEnum pBatch pCell pLeaf pAddress : ℕ}
    (hmain : P[pMain]? = some (body pEnumSetup pBatch))
    (C : LightSignedLeafCell.Procs P pLeaf pAddress)
    (hEnumSetup : P[pEnumSetup]? = some (LightSubsetEnumerationSetup.body C.pPowers pEnum))
    (hEnum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    (hBatch : P[pBatch]? = some (LightSignedLeafBatch.body pCell))
    (hCell : P[pCell]? = some (LightSignedLeafCell.body pLeaf pAddress))
    {μ : ℕ → ℤ} {W sourceCut boxCut stage baseL baseR dst maskBase work B D d : ℕ}
    (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hboxCut : boxCut ≤ W)
    (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ maskBase)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ maskBase)
    (hdst : dst+downsetCap W boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap W boxCut ≤ work)
    (hsepL : Apart baseL ((W+1)*downsetCap W sourceCut) dst (downsetCap W boxCut))
    (hsepR : Apart baseR ((W+1)*downsetCap W sourceCut) dst (downsetCap W boxCut))
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (hpreL : preL.card+boxCut ≤ sourceCut) (hpreR : preR.card+boxCut ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hd : d+W+9 ≤ lim.depth) :
    Meets lim P pMain d
      [W,sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        baseL,baseR,dst,maskBase,work] μ (time W boxCut)
      (fun _ μ' => TableAt μ' dst boxCut (SignedLeaf.value f g stage preL preR) ∧
        KeptBut μ μ' maskBase dst (downsetCap W boxCut)) := by
  have hword₀ : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^(W+1) : ℕ) ≤ (W+1)*2^(W+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact (by exact_mod_cast hh : ((2^(W+1) : ℕ) : ℤ) ≤
      (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ sourceCut boxCut stage baseL baseR dst maskBase work preL preR f g)
    (boxCut+1) (roundBudget W boxCut) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,μ,?_,SameOn.refl,?_⟩
    · simp [update_frame_setLocal]
      change frame [(W : ℤ),sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        baseL,baseR,dst,maskBase,work,0] =
        frame ([(W : ℤ),sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
          baseL,baseR,dst,maskBase,work,0] ++ [0,0])
      exact (frame_append_zeros _ 2).symm
    · intro S hS
      simp [stageValues]
  case round =>
    rintro j _ hj _ ⟨n,r,μ',rfl,hkept,hout⟩
    have hjcut : j ≤ boxCut := by omega
    have hchoose := LightZetaPass.choose_le_cap hboxCut hjcut
    have hsourceL : LightZetaStages.StoredThrough μ' baseL sourceCut f W :=
      LightSignedLeafBatch.storedThrough_of_on hstoredL (by
        intro i hi₀ hi₁
        exact hkept i ⟨by omega,by omega⟩)
    have hsourceR : LightZetaStages.StoredThrough μ' baseR sourceCut g W :=
      LightSignedLeafBatch.storedThrough_of_on hstoredR (by
        intro i hi₀ hi₁
        exact hkept i ⟨by omega,by omega⟩)
    have hen := LightSubsetEnumerationSetup.meets (d := d+1) hEnumSetup C.setup.powers hEnum
      (μ := μ') (L := W) (k := j) (dst := maskBase) (work := work)
      hw (by omega) hword₀ (by omega) (by omega) (by omega)
    have hentime : LightSubsetEnumerationSetup.time W j ≤ enumBudget W boxCut :=
      (LightSubsetEnumerationSetup.time_bound W j).trans
        (Nat.mul_le_mul_left (800*(W+1)) (Nat.succ_le_succ hchoose))
    unfold roundBody roundBudget
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hen.mono_time hentime) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hen.mono_time hentime) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumBudget, batchBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumBudget, batchBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumBudget, batchBudget] <;> omega)
      on_goal -1 => (rintro count μ₁ ⟨hcount,hseg,hpowers,henkept⟩; try with_unfolding_none refine Ends.skip ?_))
    have hsourceL₁ : LightZetaStages.StoredThrough μ₁ baseL sourceCut f W :=
      LightSignedLeafBatch.storedThrough_of_on hsourceL (by
        intro i hi₀ hi₁
        exact henkept i ⟨by omega,Or.inl (by omega)⟩)
    have hsourceR₁ : LightZetaStages.StoredThrough μ₁ baseR sourceCut g W :=
      LightSignedLeafBatch.storedThrough_of_on hsourceR (by
        intro i hi₀ hi₁
        exact henkept i ⟨by omega,Or.inl (by omega)⟩)
    have hb := LightSignedLeafBatch.meets (d := d+1) hBatch hCell C
      (enumerateLayer W j) preL preR f g hw hcut hstage (by omega) (by omega) (by omega)
      (by rw [enumerateLayer_length]; omega) hsepL hsepR (Or.inr hdst)
      hspace hword hproductWord hpreL hpreR hf hg hsourceL₁ hsourceR₁ hseg
      (fun m hm => (mem_enumerateLayer W j m).mp hm) hjcut (by omega)
    have hbtime : LightSignedLeafBatch.time W (enumerateLayer W j).length ≤ batchBudget W boxCut := by
      rw [enumerateLayer_length]
      exact (LightSignedLeafBatch.time_bound W (W.choose j)).trans
        (Nat.mul_le_mul_left (9400*(W+1)^2) (Nat.succ_le_succ hchoose))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hb.mono_time hbtime) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hb.mono_time hbtime) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount, enumerateLayer_length, enumBudget, batchBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcount, enumerateLayer_length, enumBudget, batchBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcount, enumerateLayer_length, enumBudget, batchBudget] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hnew,hbkept⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,count,res,μ₂,?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      exact (hbkept i ⟨by omega,hi.2⟩).trans
        ((henkept i ⟨by omega,Or.inl hi.1⟩).trans (hkept i hi))
    · intro T hT
      have hr := subsetRank_lt hT
      have hn := hnew T hT
      rw [LightSignedLeafBatch.values_layer] at hn
      have hbefore : μ₁ (dst+subsetRank T) = μ' (dst+subsetRank T) :=
        henkept _ ⟨by omega,Or.inl (by omega)⟩
      by_cases heq : T.card = j
      · have hlt : T.card < j+1 := by omega
        simpa only [stageValues,heq,ite_true,show j < j+1 by omega] using hn
      · rw [if_neg heq,hbefore,hout T hT] at hn
        have hlt : T.card < j+1 ↔ T.card < j := by omega
        simpa only [stageValues,hlt] using hn
  case done =>
    rintro _ _ ⟨n,r,μ',rfl,hkept,hout⟩
    refine ⟨?_,hkept⟩
    intro T hT
    simpa only [stageValues,show T.card < boxCut+1 by omega,ite_true] using hout T hT
  case bound =>
    rintro j _ hj _ ⟨n,r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program :=
  [body 1 2,LightSubsetEnumerationSetup.body 12 18,LightSignedLeafBatch.body 3,
    LightSignedLeafCell.body 4 8,LightSignedLeafGeneral.body 5 6 17,LightMaskUnion.body 12 16,
    LightStageLookup.body 7 8,LightDownsetSize.body 9 15,LightDownsetAddress.body 9 15,
    LightSubsetSetup.body 10 12 14,buildBody 11 13,fillBody,powTableBody,rowBody 19,
    rankBody 14,LightSubsetOffset.body,LightMaskErase.body 16,LightSign.body,
    LightSubsetEnumeration.body 18,LightArray.linearBody]

def procs : LightSignedLeafCell.Procs program 4 8 where
  pUnion := 5
  pLookup := 6
  pSign := 17
  pSize := 7
  pSetup := 9
  pBuild := 10
  pFill := 11
  pRow := 13
  pLinear := 19
  pPowers := 12
  pRank := 14
  pOffset := 15
  pErase := 16
  leaf := rfl
  union := rfl
  lookup := rfl
  sign := rfl
  size := rfl
  address := rfl
  setup := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl
  erase := rfl

theorem program_meets     {μ : ℕ → ℤ} {W sourceCut boxCut stage baseL baseR dst maskBase work B D d : ℕ}
    (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hboxCut : boxCut ≤ W)
    (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ maskBase)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ maskBase)
    (hdst : dst+downsetCap W boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap W boxCut ≤ work)
    (hsepL : Apart baseL ((W+1)*downsetCap W sourceCut) dst (downsetCap W boxCut))
    (hsepR : Apart baseR ((W+1)*downsetCap W sourceCut) dst (downsetCap W boxCut))
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (hpreL : preL.card+boxCut ≤ sourceCut) (hpreR : preR.card+boxCut ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hd : d+W+9 ≤ lim.depth) :
    Meets lim program 0 d
      [W,sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        baseL,baseR,dst,maskBase,work] μ (time W boxCut)
      (fun _ μ' => TableAt μ' dst boxCut (SignedLeaf.value f g stage preL preR) ∧
        KeptBut μ μ' maskBase dst (downsetCap W boxCut)) :=
  meets rfl procs rfl rfl rfl rfl preL preR f g hw hcut hboxCut hstage
    hdataL hdataR hdst hmasks hsepL hsepR hspace hword hproductWord hpreL hpreR
    hf hg hstoredL hstoredR hd

theorem time_bound {W cut : ℕ} (hcut : cut ≤ W) :
    time W cut ≤ 12000*(W+1)^3*(downsetCap W cut+1) := by
  have hp : 1 ≤ (W+1)^2*(downsetCap W cut+1) := by
    have hh : 0 < (W+1)^2*(downsetCap W cut+1) := by positivity
    omega
  have hlin : W+1 ≤ (W+1)^2 := by nlinarith
  have hsmall := Nat.mul_le_mul_right (downsetCap W cut+1) hlin
  have hb : roundBudget W cut+20 ≤ 11000*((W+1)^2*(downsetCap W cut+1)) := by
    unfold roundBudget enumBudget batchBudget
    nlinarith
  have hm := Nat.mul_le_mul_left (cut+1) hb
  have hc := Nat.mul_le_mul_right (11000*((W+1)^2*(downsetCap W cut+1)))
    (Nat.succ_le_succ hcut)
  have hp₃ : 1 ≤ (W+1)^3*(downsetCap W cut+1) := by
    have hh : 0 < (W+1)^3*(downsetCap W cut+1) := by positivity
    omega
  unfold time
  calc
    _ ≤ (W+1)*(11000*((W+1)^2*(downsetCap W cut+1)))+20 :=
      Nat.add_le_add_right (hm.trans hc) 20
    _ = 11000*((W+1)^3*(downsetCap W cut+1))+20 := by ring
    _ ≤ 12000*((W+1)^3*(downsetCap W cut+1)) := by omega
    _ = _ := by ring

end ThreeSum.LightSignedLeafTable
end

section
/-! unit: Submission.ThreeSum.LightSignedBoxSetup (from Submission/Submission/ThreeSum/LightSignedBoxSetup.lean) -/

/-!
# Complete compact box preprocessing from the two stored source transforms

The initial signed-product leaf table is computed by machine execution.
The program then constructs every compact prefix-zeta stage, yielding the
exact box-table contract consumed by the sparse query machine.
-/

namespace ThreeSum.LightSignedBoxSetup

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- The arguments agree with the initial leaf-table builder. -/
def body (pLeafTable pBoxStages : ℕ) : Stmt :=
  (Stmt.seq (
  .call pLeafTable [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12] 13 ) (
  .call pBoxStages [v 0,v 2,v 10,v 11,v 12] 0
))

def time (W cut : ℕ) : ℕ := LightSignedLeafTable.time W cut+LightBoxStages.time W cut+60

theorem meets
    {pMain pLeafTable pBoxStages pEnumSetup pEnum pLeafBatch pLeafCell pLeaf pAddress pZetaPass pZetaBatch pZetaCell : ℕ}
    (hmain : P[pMain]? = some (body pLeafTable pBoxStages))
    (C : LightSignedLeafCell.Procs P pLeaf pAddress)
    (hTable : P[pLeafTable]? = some (LightSignedLeafTable.body pEnumSetup pLeafBatch))
    (hEnumSetup : P[pEnumSetup]? = some (LightSubsetEnumerationSetup.body C.pPowers pEnum))
    (hEnum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    (hLeafBatch : P[pLeafBatch]? = some (LightSignedLeafBatch.body pLeafCell))
    (hLeafCell : P[pLeafCell]? = some (LightSignedLeafCell.body pLeaf pAddress))
    (hBoxStages : P[pBoxStages]? = some (LightBoxStages.body C.pSize pZetaPass))
    (hZetaPass : P[pZetaPass]? = some (LightZetaPass.body pEnumSetup pZetaBatch))
    (hZetaBatch : P[pZetaBatch]? = some (LightZetaBatch.body pZetaCell))
    (hZetaCell : P[pZetaCell]? = some (LightZetaCell.body C.pSetup C.pOffset C.pErase C.pRank))
    {μ : ℕ → ℤ} {W sourceCut boxCut stage baseL baseR boxBase maskBase work B D d : ℕ}
    (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hboxCut : boxCut ≤ W)
    (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ boxBase)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ boxBase)
    (hbox : boxBase+(W+1)*downsetCap W boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap W boxCut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^W*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (hpreL : preL.card+boxCut ≤ sourceCut) (hpreR : preR.card+boxCut ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hd : d+W+10 ≤ lim.depth) :
    Meets lim P pMain d
      [W,sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        baseL,baseR,boxBase,maskBase,work] μ (time W boxCut)
      (fun _ μ' =>
        LightBoxStages.StoredThrough μ' boxBase boxCut (SignedLeaf.value f g stage preL preR) W ∧
        LightZetaStages.StoredThrough μ' baseL sourceCut f W ∧
        LightZetaStages.StoredThrough μ' baseR sourceCut g W ∧
        KeptBut μ μ' maskBase boxBase ((W+1)*downsetCap W boxCut)) := by
  have hcap : downsetCap W boxCut ≤ (W+1)*downsetCap W boxCut :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^stage*B)*(2^stage*D) ≤ 2^W*((2^stage*B)*(2^stage*D)) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact (by exact_mod_cast hh : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤
      ((2^W*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ)).trans hvalueWord
  have hleafBound : ∀ S, S.card ≤ boxCut →
      |SignedLeaf.value f g stage preL preR S| ≤ (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) := by
    intro S hS
    apply SignedLeaf.abs_value_le (cut := sourceCut) f g stage preL preR S hstage
    · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_left hS _).trans hpreL)
    · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_left hS _).trans hpreR)
    · exact hf
    · exact hg
  apply Meets.of_body hmain
  unfold body time
  have hl := LightSignedLeafTable.meets (d := d+1) (μ := μ)
    hTable C hEnumSetup hEnum hLeafBatch hLeafCell preL preR f g hw hcut hboxCut hstage
    (by omega) (by omega) (by omega) hmasks (Or.inl hdataL) (Or.inl hdataR)
    hspace hword hproductWord hpreL hpreR hf hg hstoredL hstoredR (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSignedLeafTable.time, LightBoxStages.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSignedLeafTable.time, LightBoxStages.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSignedLeafTable.time, LightBoxStages.time] <;> omega)
      on_goal -1 => (rintro leafRet μ₁ ⟨hleaves,hkeepLeaf⟩; try with_unfolding_none refine Ends.skip ?_))
  have hb := LightBoxStages.meets (d := d+1) (μ := μ₁)
    hBoxStages C.size hZetaPass hEnumSetup hEnum hZetaBatch hZetaCell C.setup C.offset C.erase
    (SignedLeaf.value f g stage preL preR) hw hboxCut hbox hmasks (by omega) hword hvalueWord
    hleaves hleafBound (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hb ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSignedLeafTable.time, LightBoxStages.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSignedLeafTable.time, LightBoxStages.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSignedLeafTable.time, LightBoxStages.time] <;> omega)
      on_goal -1 => (rintro boxRet μ₂ ⟨hboxes,hkeepBox⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkept : KeptBut μ μ₂ maskBase boxBase ((W+1)*downsetCap W boxCut) := by
    intro i hi
    exact (hkeepBox i hi).trans (hkeepLeaf i ⟨hi.1,by omega⟩)
  refine ⟨hboxes,?_,?_,hkept⟩
  · apply LightSignedLeafBatch.storedThrough_of_on hstoredL
    intro i hi₀ hi₁
    exact hkept i ⟨by omega,Or.inl (by omega)⟩
  · apply LightSignedLeafBatch.storedThrough_of_on hstoredR
    intro i hi₀ hi₁
    exact hkept i ⟨by omega,Or.inl (by omega)⟩

def program : Program :=
  [body 1 2,LightSignedLeafTable.body 3 4,LightBoxStages.body 9 21,
    LightSubsetEnumerationSetup.body 14 20,LightSignedLeafBatch.body 5,
    LightSignedLeafCell.body 6 10,LightSignedLeafGeneral.body 7 8 19,LightMaskUnion.body 14 18,
    LightStageLookup.body 9 10,LightDownsetSize.body 11 17,LightDownsetAddress.body 11 17,
    LightSubsetSetup.body 12 14 16,buildBody 13 15,fillBody,powTableBody,rowBody 24,
    rankBody 16,LightSubsetOffset.body,LightMaskErase.body 18,LightSign.body,
    LightSubsetEnumeration.body 20,LightZetaPass.body 3 22,LightZetaBatch.body 23,
    LightZetaCell.body 11 17 18 16,LightArray.linearBody]

def procs : LightSignedLeafCell.Procs program 6 10 where
  pUnion := 7
  pLookup := 8
  pSign := 19
  pSize := 9
  pSetup := 11
  pBuild := 12
  pFill := 13
  pRow := 15
  pLinear := 24
  pPowers := 14
  pRank := 16
  pOffset := 17
  pErase := 18
  leaf := rfl
  union := rfl
  lookup := rfl
  sign := rfl
  size := rfl
  address := rfl
  setup := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl
  erase := rfl

theorem program_meets     {μ : ℕ → ℤ} {W sourceCut boxCut stage baseL baseR boxBase maskBase work B D d : ℕ}
    (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hboxCut : boxCut ≤ W)
    (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ boxBase)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ boxBase)
    (hbox : boxBase+(W+1)*downsetCap W boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap W boxCut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^W*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (hpreL : preL.card+boxCut ≤ sourceCut) (hpreR : preR.card+boxCut ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hd : d+W+10 ≤ lim.depth) :
    Meets lim program 0 d
      [W,sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        baseL,baseR,boxBase,maskBase,work] μ (time W boxCut)
      (fun _ μ' =>
        LightBoxStages.StoredThrough μ' boxBase boxCut (SignedLeaf.value f g stage preL preR) W ∧
        LightZetaStages.StoredThrough μ' baseL sourceCut f W ∧
        LightZetaStages.StoredThrough μ' baseR sourceCut g W ∧
        KeptBut μ μ' maskBase boxBase ((W+1)*downsetCap W boxCut)) :=
  meets rfl procs rfl rfl rfl rfl rfl rfl rfl rfl rfl preL preR f g
    hw hcut hboxCut hstage hdataL hdataR hbox hmasks hspace hword hvalueWord
    hpreL hpreR hf hg hstoredL hstoredR hd

theorem time_bound {W cut : ℕ} (hcut : cut ≤ W) :
    time W cut ≤ 19000*(W+1)^4*(downsetCap W cut+1) := by
  have hl := LightSignedLeafTable.time_bound hcut
  have hb := LightBoxStages.time_bound hcut
  have hp : (W+1)^3 ≤ (W+1)^4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hm := Nat.mul_le_mul_right (downsetCap W cut+1) (Nat.mul_le_mul_left 12000 hp)
  have hpos : 1 ≤ (W+1)^4*(downsetCap W cut+1) := by
    have hh : 0 < (W+1)^4*(downsetCap W cut+1) := by positivity
    omega
  unfold time
  nlinarith

end ThreeSum.LightSignedBoxSetup
end

section
/-! unit: Submission.ThreeSum.LightBlockQuery (from Submission/Submission/ThreeSum/LightBlockQuery.lean) -/

/-!
# The actual sparse-query machine returns the original raw prefix mass

All coordinate transport, prefix sizes, source bounds, and cutoff facts
are discharged for the concrete block histograms. The remaining storage
premises are precisely the arrays produced by source and box preprocessing.
-/

namespace ThreeSum.LightBlockQuery

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts

variable {lim : Limits} {P : Program}

abbrev width (h J : ℕ) : ℕ := J*(512*h)
abbrev sourceCut (h J : ℕ) : ℕ := 2*h*J
abbrev residualSize (h J k : ℕ) : ℕ := (J-k)*(2*h)

theorem sourceCut_le_width (h J : ℕ) : sourceCut h J ≤ width h J := by
  have hh : 2*h ≤ 512*h := by omega
  simpa only [sourceCut,width,Nat.mul_comm] using Nat.mul_le_mul_right J hh

section OriginalIndices

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem queryValue_eq_prefixQuery {h J k : ℕ} (pMod shift : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512*h)))) (hk : k ≤ J) (hp : ValidPrefix w.2.2 k pre)
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % pMod + lift w.2.1*pMod + shift)-globalKey w.2.2) :
    queryValue pMod shift B C b c w.2.2 k (prefixRows (J := J) pre) =
      ((prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k pre : ℕ) : ℤ) := by
  calc
    _ = transformPrefixValue pMod shift B C b c w.2.2 (prefixIndices J k) (prefixRows (J := J) pre) :=
      queryValue_eq_transformPrefixValue pMod shift B C b c w.2.2 (prefixRows (J := J) pre) hk
    _ = storedQueryValue pMod shift A B C a b c w k pre := by
      simp [storedQueryValue,hp,hkey]
    _ = _ := storedQueryValue_eq_prefixQuery pMod shift A B C a b c w pre hk

theorem meets {pMain pExplicit pBoxes pSign pEnum pLeafSum pBoxSum : ℕ}
    (hmain : P[pMain]? = some (LightSparseQuery.body pExplicit pBoxes pSign))
    (hExplicit : P[pExplicit]? = some (LightExplicitSum.body pEnum pLeafSum))
    (hBoxes : P[pBoxes]? = some (LightCanonicalBoxSum.body pEnum pBoxSum))
    (hSign : P[pSign]? = some LightSign.body)
    (CE : LightExplicitSum.Procs P pEnum pLeafSum)
    (CB : LightCanonicalBoxSum.Procs P pEnum pBoxSum)
    {μ : ℕ → ℤ} {h J k t baseL baseR boxCut boxBase maskBase work depth : ℕ}
    (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512*h)))) (hk : k ≤ J) (hp : ValidPrefix w.2.2 k pre)
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % pMod + lift w.2.1*pMod + shift)-globalKey w.2.2)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdataL : baseL+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ maskBase)
    (hdataR : baseR+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ maskBase)
    (hdataBox : boxBase+(width h J+1)*downsetCap (width h J) boxCut ≤ maskBase)
    (hmasks : maskBase+LightSparseQuery.queryItems (residualSize h J k) t ≤ work)
    (hspace : work+tableSize (width h J)+(width h J+1) ≤ lim.space)
    (hword : (((width h J+1)*2^(width h J+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : (LightSparseQuery.magnitudeBound (width h J) (suffixStage J (512*h) k)
      (residualSize h J k) t B.card C.card : ℤ) ≤ lim.word)
    (ht : t ≤ residualSize h J k+1) (hboxCut : boxCut ≤ residualSize h J k)
    (hflags : residualSize h J k-t ≤ boxCut)
    (hstoredL : LightZetaStages.StoredThrough μ baseL (sourceCut h J)
      (leftSource pMod B b w.2.2) (width h J))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (sourceCut h J)
      (rightSource pMod shift C c w.2.2) (width h J))
    (hstoredBox : LightBoxStages.StoredThrough μ boxBase boxCut
      (SignedLeaf.value (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
        (suffixStage J (512*h) k) (leftPrefix k (prefixRows (J := J) pre))
        (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre))) (width h J))
    (hd : depth+width h J+9 ≤ lim.depth) :
    Meets lim P pMain depth
      [width h J,sourceCut h J,suffixStage J (512*h) k,k*h,
        subsetMask (leftPrefix k (prefixRows (J := J) pre)),k*h,
        subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre)),residualSize h J k,
        subsetMask (querySet k (outputRows w.2.2)),t,baseL,baseR,boxCut,boxBase,maskBase,work]
      μ (LightSparseQuery.time (width h J) (residualSize h J k) t)
      (fun r μ' =>
        r = ((prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k pre : ℕ) : ℤ) ∧
        KeptBut μ μ' work maskBase (LightSparseQuery.queryItems (residualSize h J k) t)) := by
  have hQ : ∀ i, (outputRows w.2.2 i).card = 2*h :=
    fun i => LayerCounts.mem_vertices.mp (w.2.2 i).2.property
  have hu : ∀ i ∈ prefixIndices J k,
      prefixRows (J := J) pre i ⊆ outputRows w.2.2 i ∧ (prefixRows (J := J) pre i).card = h := by
    intro i hi
    exact hp.2 i (mem_prefixIndices.mp hi)
  have hLc := leftPrefix_card hk (prefixRows (J := J) pre) (fun i hi => (hu i hi).2)
  have hRc := rightPrefix_card hk (outputRows w.2.2) (prefixRows (J := J) pre) hQ hu
  have hQc : (querySet k (outputRows w.2.2)).card = residualSize h J k := querySet_card hk _ hQ
  have hc := LightSparseQuery.meets hmain hExplicit hBoxes hSign CE CB
    (d := depth) (μ := μ) (cut := sourceCut h J)
    (querySet k (outputRows w.2.2)) (leftPrefix k (prefixRows (J := J) pre))
    (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre))
    (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
    hw (sourceCut_le_width h J) (suffixStage_le J (512*h) k) hdataL hdataR hdataBox
    (by simpa only [hQc] using hmasks) hspace hword (by simpa only [hQc] using hvalueWord)
    (by simpa only [hQc] using ht) (by simpa only [hQc] using hboxCut)
    (by simpa only [hQc] using hflags)
    (leftPrefix_disjoint_query k (outputRows w.2.2) (prefixRows (J := J) pre))
    (rightPrefix_disjoint_query k (outputRows w.2.2) (prefixRows (J := J) pre))
    (left_union_card_le hk (outputRows w.2.2) (prefixRows (J := J) pre) hQ (fun i hi => (hu i hi).2))
    (right_union_card_le hk (outputRows w.2.2) (prefixRows (J := J) pre) hQ hu)
    (fun S _ => leftSource_abs_le pMod B b w.2.2 S)
    (fun S _ => rightSource_abs_le pMod shift C c w.2.2 S)
    hstoredL hstoredR hstoredBox hd
  rw [hLc,hRc,hQc] at hc
  exact hc.mono le_rfl (fun r μ' ⟨hr,hkeep⟩ =>
    ⟨hr.trans (queryValue_eq_prefixQuery pMod shift A B C a b c w pre hk hp hkey),hkeep⟩)

theorem program_meets     {μ : ℕ → ℤ} {h J k t baseL baseR boxCut boxBase maskBase work depth : ℕ}
    (pMod shift : ℤ) (A : Finset α) (B : Finset β) (C : Finset γ)
    (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) (w : Wanted h J α)
    (pre : List (Finset (Fin (512*h)))) (hk : k ≤ J) (hp : ValidPrefix w.2.2 k pre)
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % pMod + lift w.2.1*pMod + shift)-globalKey w.2.2)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdataL : baseL+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ maskBase)
    (hdataR : baseR+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ maskBase)
    (hdataBox : boxBase+(width h J+1)*downsetCap (width h J) boxCut ≤ maskBase)
    (hmasks : maskBase+LightSparseQuery.queryItems (residualSize h J k) t ≤ work)
    (hspace : work+tableSize (width h J)+(width h J+1) ≤ lim.space)
    (hword : (((width h J+1)*2^(width h J+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : (LightSparseQuery.magnitudeBound (width h J) (suffixStage J (512*h) k)
      (residualSize h J k) t B.card C.card : ℤ) ≤ lim.word)
    (ht : t ≤ residualSize h J k+1) (hboxCut : boxCut ≤ residualSize h J k)
    (hflags : residualSize h J k-t ≤ boxCut)
    (hstoredL : LightZetaStages.StoredThrough μ baseL (sourceCut h J)
      (leftSource pMod B b w.2.2) (width h J))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (sourceCut h J)
      (rightSource pMod shift C c w.2.2) (width h J))
    (hstoredBox : LightBoxStages.StoredThrough μ boxBase boxCut
      (SignedLeaf.value (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
        (suffixStage J (512*h) k) (leftPrefix k (prefixRows (J := J) pre))
        (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre))) (width h J))
    (hd : depth+width h J+9 ≤ lim.depth) :
    Meets lim LightSparseQuery.program 0 depth
      [width h J,sourceCut h J,suffixStage J (512*h) k,k*h,
        subsetMask (leftPrefix k (prefixRows (J := J) pre)),k*h,
        subsetMask (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre)),residualSize h J k,
        subsetMask (querySet k (outputRows w.2.2)),t,baseL,baseR,boxCut,boxBase,maskBase,work]
      μ (LightSparseQuery.time (width h J) (residualSize h J k) t)
      (fun r μ' =>
        r = ((prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k pre : ℕ) : ℤ) ∧
        KeptBut μ μ' work maskBase (LightSparseQuery.queryItems (residualSize h J k) t)) :=
  meets rfl rfl rfl rfl LightSparseQuery.explicitProcs LightSparseQuery.boxProcs
    pMod shift A B C a b c w pre hk hp hkey hw hdataL hdataR hdataBox hmasks
    hspace hword hvalueWord ht hboxCut hflags hstoredL hstoredR hstoredBox hd

end OriginalIndices

end ThreeSum.LightBlockQuery
end

section
/-! unit: Submission.ThreeSum.LightBlockBoxes (from Submission/Submission/ThreeSum/LightBlockBoxes.lean) -/

/-! # Concrete block-prefix box preprocessing with every algebraic side condition discharged -/

namespace ThreeSum.LightBlockBoxes

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds LightBlockQuery

variable {lim : Limits}
variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]

def leafWeight {h J : ℕ} (pMod shift : ℤ) (B : Finset β) (C : Finset γ)
    (b : β → ℤ) (c : γ → ℤ) (q : GlobalOutput h J) (k : ℕ)
    (pre : List (Finset (Fin (512*h)))) : Finset (Fin (width h J)) → ℤ :=
  SignedLeaf.value (leftSource pMod B b q) (rightSource pMod shift C c q)
    (suffixStage J (512*h) k) (leftPrefix k (prefixRows (J := J) pre))
    (rightPrefix k (outputRows q) (prefixRows (J := J) pre))

theorem program_meets {μ : ℕ → ℤ} {h J k baseL baseR boxCut boxBase maskBase work depth : ℕ}
    (pMod shift : ℤ) (B : Finset β) (C : Finset γ)
    (b : β → ℤ) (c : γ → ℤ) (q : GlobalOutput h J)
    (pre : List (Finset (Fin (512*h)))) (hk : k ≤ J) (hp : ValidPrefix q k pre)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdataL : baseL+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ boxBase)
    (hdataR : baseR+(width h J+1)*downsetCap (width h J) (sourceCut h J) ≤ boxBase)
    (hbox : boxBase+(width h J+1)*downsetCap (width h J) boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap (width h J) boxCut ≤ work)
    (hspace : work+1+tableSize (width h J)+(width h J+1) ≤ lim.space)
    (hword : (((width h J+1)*2^(width h J+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^(width h J)*
      ((2^(suffixStage J (512*h) k)*B.card)*(2^(suffixStage J (512*h) k)*C.card)) : ℕ) : ℤ) ≤ lim.word)
    (hboxCut : boxCut ≤ residualSize h J k)
    (hstoredL : LightZetaStages.StoredThrough μ baseL (sourceCut h J)
      (leftSource pMod B b q) (width h J))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (sourceCut h J)
      (rightSource pMod shift C c q) (width h J))
    (hd : depth+width h J+10 ≤ lim.depth) :
    Meets lim LightSignedBoxSetup.program 0 depth
      [width h J,sourceCut h J,boxCut,suffixStage J (512*h) k,k*h,
        subsetMask (leftPrefix k (prefixRows (J := J) pre)),k*h,
        subsetMask (rightPrefix k (outputRows q) (prefixRows (J := J) pre)),
        baseL,baseR,boxBase,maskBase,work] μ (LightSignedBoxSetup.time (width h J) boxCut)
      (fun _ μ' =>
        LightBoxStages.StoredThrough μ' boxBase boxCut (leafWeight pMod shift B C b c q k pre) (width h J) ∧
        LightZetaStages.StoredThrough μ' baseL (sourceCut h J) (leftSource pMod B b q) (width h J) ∧
        LightZetaStages.StoredThrough μ' baseR (sourceCut h J) (rightSource pMod shift C c q) (width h J) ∧
        KeptBut μ μ' maskBase boxBase ((width h J+1)*downsetCap (width h J) boxCut)) := by
  have hQ : ∀ i, (outputRows q i).card = 2*h :=
    fun i => LayerCounts.mem_vertices.mp (q i).2.property
  have hu : ∀ i ∈ prefixIndices J k,
      prefixRows (J := J) pre i ⊆ outputRows q i ∧ (prefixRows (J := J) pre i).card = h := by
    intro i hi
    exact hp.2 i (mem_prefixIndices.mp hi)
  have hLc := leftPrefix_card hk (prefixRows (J := J) pre) (fun i hi => (hu i hi).2)
  have hRc := rightPrefix_card hk (outputRows q) (prefixRows (J := J) pre) hQ hu
  have hQc : (querySet k (outputRows q)).card = residualSize h J k := querySet_card hk _ hQ
  have hqueryBound : residualSize h J k ≤ width h J := by
    rw [← hQc]
    simpa using Finset.card_le_univ (querySet k (outputRows q))
  have hpreL : (leftPrefix k (prefixRows (J := J) pre)).card+boxCut ≤ sourceCut h J := by
    have hc := left_union_card_le hk (outputRows q) (prefixRows (J := J) pre) hQ (fun i hi => (hu i hi).2)
    rw [Finset.card_union_of_disjoint (leftPrefix_disjoint_query k _ _),hQc] at hc
    exact (Nat.add_le_add_left hboxCut _).trans hc
  have hpreR : (rightPrefix k (outputRows q) (prefixRows (J := J) pre)).card+boxCut ≤ sourceCut h J := by
    have hc := right_union_card_le hk (outputRows q) (prefixRows (J := J) pre) hQ hu
    rw [Finset.card_union_of_disjoint (rightPrefix_disjoint_query k _ _),hQc] at hc
    exact (Nat.add_le_add_left hboxCut _).trans hc
  have hm := LightSignedBoxSetup.program_meets (d := depth) (μ := μ) (sourceCut := sourceCut h J)
    (leftPrefix k (prefixRows (J := J) pre))
    (rightPrefix k (outputRows q) (prefixRows (J := J) pre))
    (leftSource pMod B b q) (rightSource pMod shift C c q)
    hw (sourceCut_le_width h J) (hboxCut.trans hqueryBound) (suffixStage_le J (512*h) k)
    hdataL hdataR hbox hmasks hspace hword hvalueWord hpreL hpreR
    (fun S _ => leftSource_abs_le pMod B b q S)
    (fun S _ => rightSource_abs_le pMod shift C c q S) hstoredL hstoredR hd
  rw [hLc,hRc] at hm
  exact hm

end ThreeSum.LightBlockBoxes
end

section
/-! unit: Submission.ThreeSum.ReportingHostSuffix (from Submission/Submission/ThreeSum/ReportingHostSuffix.lean) -/

/-!
# Local suffix coordinates with exact global source semantics

The remaining ambient ground set has width V, whereas source transforms use
the original width W. A contiguous shift embeds local box masks into global
source masks. Enumeration and box-table addresses can therefore use V without
changing the original raw-incidence query.
-/

namespace ThreeSum.ReportingHostSuffix

open Finset ThreeSum.SubsetAddress BlockIndexedQuery BlockRows BlockIndex BlockForced
open GlobalEncoding LocalCoverBounds StoredReporting LightBlockQuery
open scoped BigOperators

def shiftEmbedding {W V : ℕ} (offset : ℕ) (hfit : offset+V ≤ W) : Fin V ↪ Fin W where
  toFun i := ⟨offset+i.val,(Nat.add_lt_add_left i.isLt offset).trans_le hfit⟩
  inj' := by intro i j he; apply Fin.ext; have := congrArg Fin.val he; simp only at this; omega

@[simp] theorem shiftEmbedding_val {W V offset : ℕ} (hfit : offset+V ≤ W) (i : Fin V) :
    (shiftEmbedding offset hfit i).val = offset+i.val := rfl

def liftSet {W V offset : ℕ} (hfit : offset+V ≤ W) (S : Finset (Fin V)) : Finset (Fin W) :=
  S.map (shiftEmbedding offset hfit)

@[simp] theorem liftSet_card {W V offset : ℕ} (hfit : offset+V ≤ W) (S : Finset (Fin V)) :
    (liftSet hfit S).card = S.card := Finset.card_map _

@[simp] theorem liftSet_empty {W V offset : ℕ} (hfit : offset+V ≤ W) :
    liftSet hfit ∅ = ∅ := Finset.map_empty _

theorem liftSet_injective {W V offset : ℕ} (hfit : offset+V ≤ W) :
    Function.Injective (liftSet hfit) := Finset.map_injective _

theorem liftSet_subset {W V offset : ℕ} (hfit : offset+V ≤ W) (S T : Finset (Fin V)) :
    liftSet hfit S ⊆ liftSet hfit T ↔ S ⊆ T := Finset.map_subset_map

theorem liftSet_mask {W V offset : ℕ} (hfit : offset+V ≤ W) (S : Finset (Fin V)) :
    subsetMask (liftSet hfit S) = 2^offset*subsetMask S := by
  simp only [MaskDifference.subsetMask_sum,liftSet,Finset.sum_map,shiftEmbedding_val,
    pow_add,Finset.mul_sum]

theorem liftSet_mask_int {W V offset : ℕ} (hfit : offset+V ≤ W) (S : Finset (Fin V)) :
    (subsetMask (liftSet hfit S) : ℤ) = (2^offset : ℕ)*(subsetMask S : ℤ) := by
  rw [liftSet_mask]
  push_cast
  rfl

def lowerSet {W V offset : ℕ} (hfit : offset+V ≤ W) (Q : Finset (Fin W)) : Finset (Fin V) :=
  univ.filter fun i => shiftEmbedding offset hfit i ∈ Q

@[simp] theorem mem_lowerSet {W V offset : ℕ} (hfit : offset+V ≤ W) (Q : Finset (Fin W))
    (i : Fin V) : i ∈ lowerSet hfit Q ↔ shiftEmbedding offset hfit i ∈ Q := by
  simp [lowerSet]

theorem lift_lowerSet {W V offset : ℕ} (hfit : offset+V ≤ W) (Q : Finset (Fin W))
    (hQ : ∀ i ∈ Q, offset ≤ i.val ∧ i.val < offset+V) : liftSet hfit (lowerSet hfit Q) = Q := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact (mem_lowerSet hfit Q j).mp hj
  · intro hi
    have hb := hQ i hi
    let j : Fin V := ⟨i.val-offset,by omega⟩
    have he : shiftEmbedding offset hfit j = i := by apply Fin.ext; simp [j]; omega
    exact Finset.mem_map.mpr ⟨j,(mem_lowerSet hfit Q j).mpr (he.symm ▸ hi),he⟩

theorem sum_powerset_lift {W V offset : ℕ} (hfit : offset+V ≤ W) (Q : Finset (Fin V))
    (f : Finset (Fin W) → ℤ) :
    (∑ S ∈ (liftSet hfit Q).powerset, f S) = ∑ S ∈ Q.powerset, f (liftSet hfit S) := by
  simp only [liftSet,Finset.map_eq_image]
  rw [Finset.powerset_image,Finset.sum_image]
  intro A _ B _ he
  exact (Finset.image_inj (shiftEmbedding offset hfit).injective).mp he

theorem mobius_lift {W V offset : ℕ} (hfit : offset+V ≤ W) (Q : Finset (Fin V))
    (f : Finset (Fin W) → ℤ) :
    Subset.mobius f (liftSet hfit Q) = Subset.mobius (fun S => f (liftSet hfit S)) Q := by
  unfold Subset.mobius
  rw [sum_powerset_lift]
  simp only [liftSet_card]

def leafWeight {W V offset : ℕ} (hfit : offset+V ≤ W)
    (f g : Finset (Fin W) → ℤ) (stage : ℕ) (preL preR : Finset (Fin W))
    (S : Finset (Fin V)) : ℤ := SignedLeaf.value f g stage preL preR (liftSet hfit S)

theorem leafWeight_abs_le {W V offset sourceCut stage B D : ℕ} (hfit : offset+V ≤ W)
    (f g : Finset (Fin W) → ℤ) (preL preR : Finset (Fin W)) (S : Finset (Fin V))
    (hstage : stage ≤ W) (hL : (preL ∪ liftSet hfit S).card ≤ sourceCut)
    (hR : (preR ∪ liftSet hfit S).card ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D) :
    |leafWeight hfit f g stage preL preR S| ≤ (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) :=
  SignedLeaf.abs_value_le f g stage preL preR _ hstage hL hR hf hg

theorem query_eq_local_signed_sum {W V offset : ℕ} (hfit : offset+V ≤ W)
    (f g : Finset (Fin W) → ℤ) (stage : ℕ) (preL preR : Finset (Fin W)) (Q : Finset (Fin V)) :
    Subset.mobius (fun S => SubsetStages.stageValue f stage (preL ∪ S)*
      SubsetStages.stageValue g stage (preR ∪ S)) (liftSet hfit Q) =
        (-1 : ℤ)^Q.card * ∑ S ∈ Q.powerset, leafWeight hfit f g stage preL preR S := by
  rw [SignedLeaf.mobius_eq_signed_sum,sum_powerset_lift,liftSet_card]
  rfl

theorem block_fit {J L k : ℕ} (hk : k ≤ J) : k*L+(J-k)*L ≤ J*L := by
  rw [← Nat.add_mul,Nat.add_sub_of_le hk]

theorem block_query_in_range {J L k : ℕ} (hk : k ≤ J) (Q : Fin J → Finset (Fin L))
    (i : Fin (J*L)) (hi : i ∈ querySet k Q) : k*L ≤ i.val ∧ i.val < k*L+(J-k)*L := by
  have hs := (SubsetStages.mem_suffix i).mp (querySet_subset_suffix hk Q hi)
  have he : J*L-(J-k)*L = k*L := by rw [← Nat.sub_mul,Nat.sub_sub_self hk]
  constructor
  · simpa only [suffixStage,he] using hs
  · rw [← Nat.add_mul,Nat.add_sub_of_le hk]
    exact i.isLt

def localQuery {J L k : ℕ} (hk : k ≤ J) (Q : Fin J → Finset (Fin L)) :
    Finset (Fin ((J-k)*L)) := lowerSet (block_fit hk) (querySet k Q)

theorem lift_localQuery {J L k : ℕ} (hk : k ≤ J) (Q : Fin J → Finset (Fin L)) :
    liftSet (block_fit hk) (localQuery hk Q) = querySet k Q :=
  lift_lowerSet (block_fit hk) _ (block_query_in_range hk Q)

theorem localQuery_card {J L h k : ℕ} (hk : k ≤ J) (Q : Fin J → Finset (Fin L))
    (hQ : ∀ i, (Q i).card = 2*h) : (localQuery hk Q).card = (J-k)*(2*h) := by
  rw [← liftSet_card (block_fit hk),lift_localQuery,querySet_card hk Q hQ]

section Original

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
open RawIncidences RawReporting RawPrefixCounts

theorem original_query_local {h J k : ℕ} (pMod shift : ℤ)
    (A : Finset α) (B : Finset β) (C : Finset γ) (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ)
    (w : Wanted h J α) (pre : List (Finset (Fin (512*h)))) (hk : k ≤ J)
    (hp : ValidPrefix w.2.2 k pre)
    (hkey : w.1 ∈ A ∧ globalModulus h J ∣
      (a w.1 % pMod+lift w.2.1*pMod+shift)-globalKey w.2.2) :
    (-1 : ℤ)^(localQuery hk (outputRows w.2.2)).card *
      ∑ S ∈ (localQuery hk (outputRows w.2.2)).powerset,
        leafWeight (block_fit hk) (leftSource pMod B b w.2.2) (rightSource pMod shift C c w.2.2)
          (suffixStage J (512*h) k) (leftPrefix k (prefixRows (J := J) pre))
          (rightPrefix k (outputRows w.2.2) (prefixRows (J := J) pre)) S =
      (prefixQuery (rawOn h J pMod shift (A ×ˢ (B ×ˢ C)) a b c) w k pre : ℤ) := by
  rw [← query_eq_local_signed_sum,lift_localQuery]
  exact queryValue_eq_prefixQuery pMod shift A B C a b c w pre hk hp hkey

end Original
end ThreeSum.ReportingHostSuffix
end

section
/-! unit: Submission.ThreeSum.LightReportingSuffixCell (from Submission/Submission/ThreeSum/LightReportingSuffixCell.lean) -/

/-!
# A concrete box-leaf cell with global source and local box addresses

Multiplication lifts the local mask into the global suffix. The actual source
reader uses width W; a second actual compact-address computation uses width V.
Only the local compact box cell and polynomial scratch are modified.
-/

namespace ThreeSum.LightReportingSuffixCell

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open LightZetaCell ReportingHostSuffix

variable {lim : Limits} {P : Program}

def body (pLeaf pAddress : ℕ) : Stmt :=
  (Stmt.seq (
  .set 15 ((Expr.op Op.mul (v 9 ) ( v 10))) ) (Stmt.seq (
  .call pLeaf [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 8,v 15,v 11,v 12,v 14] 16 ) (Stmt.seq (
  .call pAddress [v 7,v 8,v 9,v 14] 17 ) (
  .store ((Expr.op Op.add (v 13 ) ( v 17))) (v 16)
))))

def time (W V : ℕ) : ℕ := LightSignedLeafGeneral.time W+LightDownsetAddress.time V+90

theorem small_word {W V : ℕ} (hV : V ≤ W)
    (hw : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word) :
    (((V+1)*2^(V+1) : ℕ) : ℤ) ≤ lim.word := by
  have hm := Nat.mul_le_mul (Nat.succ_le_succ hV)
    (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (Nat.succ_le_succ hV))
  exact (by exact_mod_cast hm : (((V+1)*2^(V+1) : ℕ) : ℤ) ≤
    (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hw

theorem small_space {W V work : ℕ} (hV : V ≤ W)
    (hs : work+1+tableSize W+(W+1) ≤ lim.space) :
    work+tableSize V+(V+1) ≤ lim.space := by
  have hp := Nat.pow_le_pow_left (Nat.succ_le_succ hV) 2
  change (V+1)^2 ≤ (W+1)^2 at hp
  unfold tableSize at *
  omega

theorem meets {pMain pLeaf pAddress : ℕ}
    (hmain : P[pMain]? = some (body pLeaf pAddress)) (C : LightSignedLeafCell.Procs P pLeaf pAddress)
    {μ : ℕ → ℤ} {W V offset sourceCut boxCut stage baseL baseR dst work B D d : ℕ}
    (hfit : offset+V ≤ W) (preL preR : Finset (Fin W)) (S : Finset (Fin V))
    (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ work)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ work)
    (hdst : dst+downsetCap V boxCut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (hS : S.card ≤ boxCut)
    (hcardL : (preL ∪ liftSet hfit S).card ≤ sourceCut)
    (hcardR : (preR ∪ liftSet hfit S).card ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hd : d+W+7 ≤ lim.depth) :
    Meets lim P pMain d
      [W,sourceCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        V,S.card,subsetMask S,2^offset,baseL,baseR,dst,work] μ (time W V)
      (fun _ μ' => μ' (dst+subsetRank S) = leafWeight hfit f g stage preL preR S ∧
        KeptExcept μ μ' work (dst+subsetRank S)) := by
  have hV : V ≤ W := by omega
  have hr := subsetRank_lt hS
  have hv : |leafWeight hfit f g stage preL preR S| ≤ lim.word :=
    (leafWeight_abs_le hfit f g preL preR S hstage hcardL hcardR hf hg).trans hproductWord
  have hvBounds := abs_le.mp hv
  have hmaskWord : ((subsetMask (liftSet hfit S) : ℕ) : ℤ) ≤ lim.word := by
    have hm : subsetMask (liftSet hfit S) ≤ (W+1)*2^(W+1) :=
      (Nat.le_of_lt (subsetMask_isMask _).1).trans
        ((Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by omega)).trans
          (Nat.le_mul_of_pos_left _ (by omega)))
    exact (by exact_mod_cast hm : (subsetMask (liftSet hfit S) : ℤ) ≤
      (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  have hmaskInt : (subsetMask S : ℤ)*(2^offset : ℕ) = (subsetMask (liftSet hfit S) : ℤ) := by
    rw [liftSet_mask_int,mul_comm]
  have hmaskInt' := hmaskInt
  push_cast at hmaskInt'
  have hprodBounds : -lim.word ≤ (subsetMask S : ℤ)*(2 : ℤ)^offset ∧
      (subsetMask S : ℤ)*(2 : ℤ)^offset ≤ lim.word := by
    rw [hmaskInt']
    have hn := Int.natCast_nonneg (subsetMask (liftSet hfit S))
    omega
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (liftSet hfit S) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmaskInt, hmaskInt', LightSignedLeafGeneral.time, LightDownsetAddress.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmaskInt, hmaskInt', LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmaskInt, hmaskInt', LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hl := LightSignedLeafGeneral.meets (d := d+1) (μ := μ)
    C.leaf C.union C.lookup C.sign C.size C.address C.setup C.offset C.erase
    preL preR (liftSet hfit S) f g hw hcut hstage hdataL hdataR hspace hword hproductWord
    hcardL hcardR hf hg hstoredL hstoredR (by omega)
  rw [liftSet_card] at hl
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSignedLeafGeneral.time, LightDownsetAddress.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> omega)
      on_goal -1 => (rintro value μ₁ ⟨hvalue,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have ha := LightDownsetAddress.meets (d := d+1) (μ := μ₁) (work := work)
    C.address C.setup C.offset hw (small_space hV hspace) (small_word hV hword)
    (subsetMask_isMask S) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (ha _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen ha ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSignedLeafGeneral.time, LightDownsetAddress.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> omega)
      on_goal -1 => (rintro rank μ₂ ⟨hrank,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hrankS : rank = (subsetRank S : ℤ) := hrank
  have hvalue' : value = leafWeight hfit f g stage preL preR S := hvalue
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+subsetRank S) (leafWeight hfit f g stage preL preR S) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrankS, hvalue', LightSignedLeafGeneral.time, LightDownsetAddress.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrankS, hvalue', LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrankS, hvalue', LightSignedLeafGeneral.time, LightDownsetAddress.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp,?_⟩
  intro i hi hne
  change Function.update μ₂ (dst+subsetRank S) (leafWeight hfit f g stage preL preR S) i = _
  rw [Function.update_of_ne hne]
  exact (hkeep₂ i hi).trans (hkeep₁ i hi)

def program : Program := LightSignedLeafCell.program ++ [body 1 5]

def procs : LightSignedLeafCell.Procs program 1 5 where
  pUnion := 2
  pLookup := 3
  pSign := 15
  pSize := 4
  pSetup := 6
  pBuild := 7
  pFill := 8
  pRow := 9
  pLinear := 10
  pPowers := 11
  pRank := 12
  pOffset := 13
  pErase := 14
  leaf := rfl
  union := rfl
  lookup := rfl
  sign := rfl
  size := rfl
  address := rfl
  setup := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl
  erase := rfl

theorem time_bound {W V : ℕ} (hV : V ≤ W) : time W V ≤ 9300*(W+1)^2 := by
  have hl := LightSignedLeafGeneral.time_bound W
  have ha := LightDownsetAddress.time_bound V
  have hp := Nat.pow_le_pow_left (Nat.succ_le_succ hV) 2
  have hpos : 1 ≤ (W+1)^2 := Nat.one_le_pow' 2 W
  unfold time
  nlinarith

end ThreeSum.LightReportingSuffixCell
end

section
/-! unit: Submission.ThreeSum.LightReportingSuffixBatch (from Submission/Submission/ThreeSum/LightReportingSuffixBatch.lean) -/

/-! # Evaluating one locally enumerated suffix layer against global source tables -/

namespace ThreeSum.LightReportingSuffixBatch

open Light ThreeSum.SubsetAddress ThreeSum.LightZetaCell ThreeSum.MaskDecode
open ReportingHostSuffix

variable {lim : Limits} {P : Program}

def body (pCell : ℕ) : Stmt :=
  .for 16 (v 10)
    (.call pCell [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 9,M ((Expr.op Op.add (v 11 ) ( v 16))),
      v 8,v 12,v 13,v 14,v 15] 17)

def time (W V n : ℕ) : ℕ := n*(LightReportingSuffixCell.time W V+65)+20

def Inv {W V offset : ℕ} (hfit : offset+V ≤ W) (μ : ℕ → ℤ)
    (sourceCut boxCut stage cardinal maskBase baseL baseR dst work : ℕ)
    (masks : List ℕ) (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,sourceCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      V,2^offset,cardinal,masks.length,maskBase,baseL,baseR,dst,work,j,r],μ'⟩ ∧
    KeptBut μ μ' work dst (downsetCap V boxCut) ∧
    TableAt μ' dst boxCut
      (LightSignedLeafBatch.values μ dst (masks.take j) (leafWeight hfit f g stage preL preR))

theorem meets {pMain pCell pLeaf pAddress : ℕ}
    (hmain : P[pMain]? = some (body pCell))
    (hcell : P[pCell]? = some (LightReportingSuffixCell.body pLeaf pAddress))
    (C : LightSignedLeafCell.Procs P pLeaf pAddress)
    {μ : ℕ → ℤ} {W V offset sourceCut boxCut stage cardinal maskBase baseL baseR dst work B D d : ℕ}
    (hfit : offset+V ≤ W) (masks : List ℕ) (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ work)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ work)
    (hdst : dst+downsetCap V boxCut ≤ work) (hmasks : maskBase+masks.length ≤ work)
    (hsepL : Apart baseL ((W+1)*downsetCap W sourceCut) dst (downsetCap V boxCut))
    (hsepR : Apart baseR ((W+1)*downsetCap W sourceCut) dst (downsetCap V boxCut))
    (hsepMasks : Apart maskBase masks.length dst (downsetCap V boxCut))
    (hspace : work+1+LightPascal.tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (hpreL : preL.card+boxCut ≤ sourceCut) (hpreR : preR.card+boxCut ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hseg : SegN μ maskBase masks)
    (hvalid : ∀ m ∈ masks, IsMask V cardinal m) (hcardinal : cardinal ≤ boxCut)
    (hd : d+W+8 ≤ lim.depth) :
    Meets lim P pMain d
      [W,sourceCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        V,2^offset,cardinal,masks.length,maskBase,baseL,baseR,dst,work] μ (time W V masks.length)
      (fun _ μ' => TableAt μ' dst boxCut
        (LightSignedLeafBatch.values μ dst masks (leafWeight hfit f g stage preL preR)) ∧
        KeptBut μ μ' work dst (downsetCap V boxCut)) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv hfit μ sourceCut boxCut stage cardinal maskBase baseL baseR dst work masks preL preR f g)
    masks.length (LightReportingSuffixCell.time W V+50) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,μ,?_,SameOn.refl,?_⟩
    · simp [update_frame_setLocal]
      change frame [(W : ℤ),sourceCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        V,2^offset,cardinal,masks.length,maskBase,baseL,baseR,dst,work,0] =
        frame ([(W : ℤ),sourceCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
          V,2^offset,cardinal,masks.length,maskBase,baseL,baseR,dst,work,0] ++ [0])
      exact (frame_append_zeros _ 1).symm
    · intro S hS
      simp [LightSignedLeafBatch.values]
  case round =>
    rintro j _ hj _ ⟨r,μ',rfl,hkept,hout⟩
    let m := masks[j]
    have hm : IsMask V cardinal m := hvalid m (List.getElem_mem hj)
    let S := decode V m
    have hScard : S.card = cardinal := by
      dsimp only [S]
      rw [decode_card hm.1,hm.2]
    have hSmask : subsetMask S = m := subsetMask_decode hm.1
    have hS : S.card ≤ boxCut := hScard.trans_le hcardinal
    have hrS := subsetRank_lt hS
    have hL : (preL ∪ liftSet hfit S).card ≤ sourceCut := by
      have he := Finset.card_union_le preL (liftSet hfit S)
      rw [liftSet_card] at he
      exact he.trans ((Nat.add_le_add_left hS _).trans hpreL)
    have hR : (preR ∪ liftSet hfit S).card ≤ sourceCut := by
      have he := Finset.card_union_le preR (liftSet hfit S)
      rw [liftSet_card] at he
      exact he.trans ((Nat.add_le_add_left hS _).trans hpreR)
    have hsourceL : LightZetaStages.StoredThrough μ' baseL sourceCut f W :=
      LightSignedLeafBatch.storedThrough_of_on hstoredL (by
        intro i hi₀ hi₁
        exact hkept i ⟨by omega,by omega⟩)
    have hsourceR : LightZetaStages.StoredThrough μ' baseR sourceCut g W :=
      LightSignedLeafBatch.storedThrough_of_on hstoredR (by
        intro i hi₀ hi₁
        exact hkept i ⟨by omega,by omega⟩)
    have hmaskread : μ' (maskBase+j) = (m : ℤ) :=
      (hkept _ ⟨by omega,by omega⟩).trans (hseg.getElem hj)
    have hc := LightReportingSuffixCell.meets (d := d+1) hcell C hfit preL preR S f g
      hw hcut hstage hdataL hdataR hdst hspace hword hproductWord hS hL hR
      hf hg hsourceL hsourceR (by omega)
    rw [hScard,hSmask] at hc
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmaskread, LightReportingSuffixCell.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmaskread, LightReportingSuffixCell.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmaskread, LightReportingSuffixCell.time] <;> omega)
      on_goal -1 => (rintro res μ'' ⟨hnew,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,res,μ'',?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      exact (hkeep i hi.1 (by omega)).trans (hkept i hi)
    · intro T hT
      have hrT := subsetRank_lt hT
      have htake : masks.take (j+1) = masks.take j ++ [m] := by
        simpa only [m] using List.take_succ_eq_append_getElem (l := masks) hj
      by_cases heq : T = S
      · subst T
        rw [hnew]
        simp [LightSignedLeafBatch.values,htake,hSmask]
      · have hrne : dst+subsetRank T ≠ dst+subsetRank S := by
          intro hh
          exact heq (subsetRank_injective V (Nat.add_left_cancel hh))
        have hmne : subsetMask T ≠ m := by
          intro hh
          exact heq (subsetMask_injective V (hh.trans hSmask.symm))
        rw [hkeep _ (by omega) hrne,hout T hT]
        simp only [LightSignedLeafBatch.values,htake,List.mem_append,List.mem_singleton,hmne,or_false]
  case done =>
    rintro _ _ ⟨r,μ',rfl,hkept,hout⟩
    exact ⟨by simpa only [List.take_length] using hout,hkept⟩
  case bound =>
    rintro j _ hj _ ⟨r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

theorem time_bound {W V : ℕ} (hV : V ≤ W) (n : ℕ) :
    time W V n ≤ 9400*(W+1)^2*(n+1) := by
  have h := LightReportingSuffixCell.time_bound hV
  have hmul := Nat.mul_le_mul_left n h
  have hpoly : 1 ≤ (W+1)^2 := Nat.one_le_pow' 2 W
  have hsmall := Nat.mul_le_mul_left n (show 65 ≤ 100*(W+1)^2 by omega)
  unfold time
  nlinarith

end ThreeSum.LightReportingSuffixBatch
end


