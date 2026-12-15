-- Prove2me | Definitions.hex_c1.hex_6f.Def_WSubmissionWeightedGlobalTernaryArenaPostMemory
-- name    : WSubmissionWeightedGlobalTernaryArenaPostMemory
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T23:00:31.5514+00:00
-- url     : https://prove2.me/theorems/c16f3061-9859-5140-8a86-ba31be94a407
-- title:
--   W module Submission.Weighted.Global.TernaryArenaPostMemory
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_f0.hex_4b.Def_WSubmissionWeightedGlobalTernaryArenaPostSelection
import Definitions.hex_72.hex_6f.Def_WSubmissionWeightedGlobalTernaryArenaCleanupLayout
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
namespace ThreeSum.WeightedGlobalArenaPostMemory
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaPostSelection
open LightOriginalSurvivors LightOriginalSurvivorPair TernaryExtensionEncoding
open WeightedGlobalCoverGoodMaps
set_option maxHeartbeats 4000000
variable {p m F r J : ℕ} [Fact p.Prime]

/-- Literal bank and query arrays retained from the executed selected prefix. -/
structure Metadata (maps : Fin F→Weight m p) (τ : ℕ) (I : Input) (μ : ℕ→ℤ) : Prop where
  codes : Seg μ I.prefixFree ((bankCodes m r).map (fun c => (c : ℤ)))
  powers : LightSubsetAddress.Powers μ (I.prefixFree+4^(N m r)) (2*N m r)
  wanted : Seg μ (addr I.free I.capacity 19) (TernaryWantedBatchIndex.cells (entries (r := r) maps τ I))

theorem Metadata.after_cleanup {maps : Fin F→Weight m p} {τ : ℕ} {I : Input}
    {aBase nA bBase nB cBase nC q L : ℕ} {keysB keysC : ℕ→ℕ} {μ ν : ℕ→ℤ}
    (M : Metadata (r := r) maps τ I μ)
    (hB : nB≤I.capacity) (hC : nC≤I.capacity)
    (hcounts : nB+3*nC+1≤I.capacity) (hCc : nC+1≤I.capacity)
    (hlo : addr I.free I.capacity 11≤I.prefixFree)
    (hbank : I.prefixFree+nb m r≤addr I.free I.capacity 16)
    (hpowers : I.prefixFree+4^(N m r)+(2*N m r+1)≤addr I.free I.capacity 16)
    (h : (WeightedGlobalArenaCleanupLayout.layout I.free I.capacity aBase nA bBase nB cBase nC q L).Unchanged keysB keysC μ ν) :
    Metadata (r := r) maps τ I ν := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [WeightedGlobalArenaCleanupLayout.unchanged_bank hB hC h
      (by omega) (by simpa only [List.length_map,nb] using (show I.prefixFree+i<addr I.free I.capacity 16 by
        have hi' : i<nb m r := by simpa [nb] using hi
        omega))]
    exact M.codes i hi
  · intro i hi
    rw [WeightedGlobalArenaCleanupLayout.unchanged_bank hB hC h (hlo.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) (by omega : I.prefixFree+4^(N m r)+i<addr I.free I.capacity 16)]
    exact M.powers i hi
  · intro i hi
    rw [WeightedGlobalArenaCleanupLayout.unchanged_high hcounts hCc h
      (show addr I.free I.capacity 18≤addr I.free I.capacity 19+i by unfold addr; omega)]
    exact M.wanted i hi

theorem Metadata.after_preparation {maps : Fin F→Weight m p} {τ : ℕ} {I : Input}
    {L q : ℕ} {μ ν : ℕ→ℤ} (M : Metadata (r := r) maps τ I μ)
    (hL : L+1≤I.capacity) (hq : q≤I.capacity)
    (hlo : addr I.free I.capacity 9≤I.prefixFree)
    (h : ∀x, LightTernaryFinalPreparation.Unwritten (addr I.free I.capacity 6) L
      (addr I.free I.capacity 7) (addr I.free I.capacity 8) q x→ν x=μ x) :
    Metadata (r := r) maps τ I ν := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [WeightedGlobalArenaCleanupLayout.preparation_bank hL hq h (by omega)]
    exact M.codes i hi
  · intro i hi
    rw [WeightedGlobalArenaCleanupLayout.preparation_bank hL hq h (hlo.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))]
    exact M.powers i hi
  · intro i hi
    rw [WeightedGlobalArenaCleanupLayout.preparation_bank hL hq h
      (show addr I.free I.capacity 9≤addr I.free I.capacity 19+i by unfold addr; omega)]
    exact M.wanted i hi

theorem input_bound (v : Fin r→ZMod p) :
    |(coefficientCode v : ℤ)|≤(p*(p+1)^r : ℕ) := by
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  apply Int.ofNat_le.mpr
  have hp : 1≤p := (Fact.out : p.Prime).one_lt.le
  exact (coefficientCode_lt v).le.trans
    ((Nat.pow_le_pow_left (by omega : p≤p+1) r).trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem reads {maps : Fin F→Weight m p} {τ cap : ℕ}
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (U radix nA aBase bBase cBase q L : ℕ)
    (H : (TernarySignedReduction.Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p))
    (A B C : ℕ→ℤ) (keysB keysC : ℕ→ℕ) (μ ν : ℕ→ℤ)
    (M : Metadata (r := r) maps τ (selectedInput I U radix nA H A B C keysB keysC) μ)
    (hcounts : I.nB+3*I.nC+1≤I.capacity) (hCc : I.nC+1≤I.capacity)
    (hlo : addr I.free I.capacity 11≤I.prefixFree)
    (hbank : I.prefixFree+nb m r≤addr I.free I.capacity 16)
    (hpowers : I.prefixFree+4^(N m r)+(2*N m r+1)≤addr I.free I.capacity 16)
    (h : (WeightedGlobalArenaCleanupLayout.layout I.free I.capacity aBase nA bBase I.nB cBase I.nC q L).Unchanged keysB keysC μ ν)
    (hOutB : Output ν keysB B I.nB (addr I.free I.capacity 9) (addr I.free I.capacity 10)
      (addr I.free I.capacity 16) (addr I.free I.capacity 16+I.nB))
    (hOutC : Output ν keysC C I.nC (addr I.free I.capacity 16+I.nB+1)
      (addr I.free I.capacity 16+I.nB+1+2*I.nC)
      (addr I.free I.capacity 17) (addr I.free I.capacity 17+I.nC))
    (hkB : ∀j<I.nB,keysB j=coefficientCode (WeightedGlobalNativeRequesterCoverage.sourceLeft H U radix (B j)))
    (hkC : ∀j<I.nC,keysC j=coefficientCode (WeightedGlobalNativeRequesterCoverage.sourceRight H U radix (C j))) :
    WeightedGlobalArenaSourceCountSeed.Reads (r := r) maps τ (selectedInput I U radix nA H A B C keysB keysC) ν := by
  have M' := M.after_cleanup (by dsimp [selectedInput,compactInput,WeightedGlobalArenaNativeComplete.input]; omega)
    (by dsimp [selectedInput,compactInput,WeightedGlobalArenaNativeComplete.input]; omega) hcounts hCc hlo hbank hpowers h
  refine ⟨?_,?_,?_,?_,M'.codes,M'.powers,M'.wanted⟩
  · intro i hi
    change ν (addr I.free I.capacity 16+i)=_
    rw [hOutB.2.2.2 i hi,hkB _ (index_lt hi)]
    rfl
  · intro i hi
    change ν (addr I.free I.capacity 17+i)=_
    rw [hOutC.2.2.2 i hi,hkC _ (index_lt hi)]
    rfl
  · intro i hi
    exact input_bound _
  · intro i hi
    exact input_bound _

end ThreeSum.WeightedGlobalArenaPostMemory
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


