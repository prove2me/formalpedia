-- Prove2me | Definitions.hex_2f.hex_95.Def_WSubmissionWeightedGlobalTernaryCompactPairedSupport
-- name    : WSubmissionWeightedGlobalTernaryCompactPairedSupport
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:44:39.617665+00:00
-- url     : https://prove2.me/theorems/2f95c185-73be-584d-ba8f-4526007263f7
-- title:
--   W module Submission.Weighted.Global.TernaryCompactPairedSupport
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_43.hex_6a.Def_WSubmissionThreeSumLightOriginalSurvivors
import Definitions.hex_b9.hex_20.Def_WSubmissionWeightedGlobalTernaryPairedSelectedChain
import Definitions.hex_d1.hex_b4.Def_WSubmissionWeightedGlobalTernaryNativePairMoments
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! The literal singleton-source cleanup discharges the paired support cap. -/
noncomputable section
namespace ThreeSum.WeightedGlobalCompactPairedSupport
open LightOriginalSurvivors LightOriginalCollisionCleanup LightOriginalBucketFilter
open TernaryPairedSupportConcrete TernaryPairedPotential
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem index_not_deleted {W : Type*} [DecidableEq W] {keys : ℕ → ℕ} {n j : ℕ}
    (hash : Fin n → W) (hj : j < (indices keys n).length)
    (heq : ∀ a b : Fin n, hash a = hash b → keys a.val = keys b.val) :
    (⟨index keys n j,index_lt hj⟩ : Fin n) ∉ TernaryOriginalCollisions.deleted hash := by
  intro hh
  have hh' : ∃ b, (⟨index keys n j,index_lt hj⟩ : Fin n) ≠ b ∧
      hash ⟨index keys n j,index_lt hj⟩ = hash b := by
    simpa only [TernaryOriginalCollisions.deleted,Finset.mem_filter,Finset.mem_univ,true_and] using hh
  obtain ⟨b,hne,he⟩ := hh'
  have hi := index_mem hj
  have hc : counts keys n (keys (index keys n j)) = 1 :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  have hn : b.val ≠ index keys n j := by
    intro h
    apply hne
    exact Fin.ext h.symm
  exact ((count_self_ne_one_iff (index_lt hj)).mpr
    ⟨b.val,b.isLt,hn,(heq _ _ he).symm⟩) hc

/-- The positions in this theorem are the physical compact-source positions,
not zero-weight placeholders for deleted original records. -/
theorem support {F W G : Type*} [Field F] [Fintype F]
    [AddCommGroup W] [Module F W] [Fintype W] [Fintype G] [DecidableEq W]
    {nB nC J K total : ℕ} (keysB keysC : ℕ → ℕ) (B C : ℕ → ℤ)
    (L : Fin nB → Fin J → ℤ) (R : Fin nC → Fin J → ℤ)
    (H : (Fin J → F) →ₗ[F] W) (P : G → Type*) [∀ g, Fintype (P g)]
    (left : ∀ g, P g → Fin (indices keysB nB).length)
    (right : ∀ g, P g → Fin (indices keysC nC).length)
    (root : G → W)
    (hhashB : ∀ a b : Fin nB,
      H (fun j => (L a j : F)) = H (fun j => (L b j : F)) → keysB a.val = keysB b.val)
    (hhashC : ∀ a b : Fin nC,
      H (fun j => (R a j : F)) = H (fun j => (R b j : F)) → keysC a.val = keysC b.val)
    (hroot : ∀ g a,
      H ((fun j => (L ⟨index keysB nB (left g a).val,index_lt (left g a).isLt⟩ j : F))+
         (fun j => (R ⟨index keysC nC (right g a).val,index_lt (right g a).isLt⟩ j : F))) = root g)
    (hraw : ∀ g a b,
      (fun j => (L ⟨index keysB nB (left g a).val,index_lt (left g a).isLt⟩ j : F))+
        (fun j => (R ⟨index keysC nC (right g a).val,index_lt (right g a).isLt⟩ j : F)) =
      (fun j => (L ⟨index keysB nB (left g b).val,index_lt (left g b).isLt⟩ j : F))+
        (fun j => (R ⟨index keysC nC (right g b).val,index_lt (right g b).isLt⟩ j : F)) →
      C (index keysC nC (right g a).val)-B (index keysB nB (left g a).val) =
      C (index keysC nC (right g b).val)-B (index keysB nB (left g b).val))
    (hpotential : (∑ g : G, ∑ e : Fin K → P g,
      rowWeight (tupleMatrix
        (fun a => L ⟨index keysB nB (left g a).val,index_lt (left g a).isLt⟩)
        (fun a => R ⟨index keysC nC (right g a).val,index_lt (right g a).isLt⟩) e)) ≤ total)
    (hzero : total = 0) :
    ∀ g, (TernaryPairedSupport.physicalSupport (fun a : P g =>
      C (index keysC nC (right g a).val)-B (index keysB nB (left g a).val))).card ≤
        2*Fintype.card F^K := by
  let left' (g : G) (a : P g) :
      {b : Fin nB // b ∉ TernaryOriginalCollisions.deleted (fun b => H (fun j => (L b j : F)))} :=
    ⟨⟨index keysB nB (left g a).val,index_lt (left g a).isLt⟩,
      index_not_deleted _ (left g a).isLt hhashB⟩
  let right' (g : G) (a : P g) :
      {c : Fin nC // c ∉ TernaryOriginalCollisions.deleted (fun c => H (fun j => (R c j : F)))} :=
    ⟨⟨index keysC nC (right g a).val,index_lt (right g a).isLt⟩,
      index_not_deleted _ (right g a).isLt hhashC⟩
  apply WeightedGlobalPairedSelectedChain.surviving_groups_support J K total L R H P left' right' root
    (fun g a => C (index keysC nC (right g a).val)-B (index keysB nB (left g a).val))
    hroot hraw ?_ hpotential hzero
  intro g a b hl hr
  have hl' : index keysB nB (left g a).val = index keysB nB (left g b).val :=
    congrArg (fun x => x.val.val) hl
  have hr' : index keysC nC (right g a).val = index keysC nC (right g b).val :=
    congrArg (fun x => x.val.val) hr
  rw [hl',hr']

theorem native_left_lt {N : ℕ} {S : WeightedSourceCountExecutionFactory.Setup N} {i : ℕ}
    (p : WeightedGlobalNativePairMoments.Pair S i) : p.val.1.1 < S.left.NL := by
  have hp := p.property
  simp only [WeightedGlobalNativePairMoments.pairs,TernaryPhysicalTensorChannels.records,
    WeightedGlobalNativePairMoments.leftSet,WeightedGlobalNativePairMoments.rightSet,
    TernarySourceHostModel.channel,Finset.mem_filter,Finset.mem_product] at hp
  exact (TernarySourceHostModel.mem_records _ _ _ _ _ _).mp hp.1.1.1 |>.1

theorem native_right_lt {N : ℕ} {S : WeightedSourceCountExecutionFactory.Setup N} {i : ℕ}
    (p : WeightedGlobalNativePairMoments.Pair S i) : p.val.2.1 < S.right.NL := by
  have hp := p.property
  simp only [WeightedGlobalNativePairMoments.pairs,TernaryPhysicalTensorChannels.records,
    WeightedGlobalNativePairMoments.leftSet,WeightedGlobalNativePairMoments.rightSet,
    TernarySourceHostModel.channel,Finset.mem_filter,Finset.mem_product] at hp
  exact (TernarySourceHostModel.mem_records _ _ _ _ _ _).mp hp.1.2.1 |>.1

end ThreeSum.WeightedGlobalCompactPairedSupport
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


