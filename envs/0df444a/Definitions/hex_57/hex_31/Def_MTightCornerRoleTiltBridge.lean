-- Prove2me | Definitions.hex_57.hex_31.Def_MTightCornerRoleTiltBridge
-- name    : MTightCornerRoleTiltBridge
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:57:32.355685+00:00
-- url     : https://prove2.me/theorems/57316935-1504-5497-a7c7-b4aab487676a
-- title:
--   Matroid prophet module Submission.TightCorner.RoleTiltBridge
-- statement:
--   Module `Submission.TightCorner.RoleTiltBridge` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/RoleTiltBridge.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_46.hex_af.Def_MTightCornerRecordRoleProbability
import Definitions.hex_15.hex_ae.Def_MTightCornerRoleTilt

namespace TightCorner

def recordSixRoleFlatten {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) :
    Finset ((ι → Fin 6) × Finset ι) :=
  Finset.univ.biUnion (fun f => (F f).image (fun R => (f, R)))

theorem recordSixRole_sum_flatten {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) (g : (ι → Fin 6) × Finset ι → ℝ) :
    (∑ q ∈ recordSixRoleFlatten F, g q) =
      ∑ f, ∑ R ∈ F f, g (f, R) := by
  classical
  have hp : ((↑(Finset.univ : Finset (ι → Fin 6)) : Set (ι → Fin 6))).PairwiseDisjoint
      (fun f => (F f).image (fun R => (f, R))) := by
    rw [Finset.pairwiseDisjoint_iff]
    intro f hf f' hf' hnon
    obtain ⟨q, hq⟩ := hnon
    have hqf : q.1 = f := by
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hq).1 with ⟨R, hR, heq⟩
      exact (congrArg Prod.fst heq).symm
    have hqf' : q.1 = f' := by
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hq).2 with ⟨R, hR, heq⟩
      exact (congrArg Prod.fst heq).symm
    exact hqf.symm.trans hqf'
  change (∑ q ∈ Finset.univ.biUnion (fun f => (F f).image (fun R => (f, R))), g q) = _
  rw [Finset.sum_biUnion hp]
  apply Finset.sum_congr rfl
  intro f hf
  have hinj : Set.InjOn (fun R => (f, R)) ((F f : Finset (Finset ι)) : Set (Finset ι)) := by
    intro R hR R' hR' heq
    exact congrArg Prod.snd heq
  rw [Finset.sum_image hinj]

end TightCorner


