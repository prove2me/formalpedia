-- Prove2me | Definitions.hex_aa.hex_6d.Def_MTightCornerChenFocalMasks
-- name    : MTightCornerChenFocalMasks
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:36:00.904252+00:00
-- url     : https://prove2.me/theorems/aa6d125f-5376-5d27-9a16-c51f3b0f878a
-- title:
--   Matroid prophet module Submission.TightCorner.ChenFocalMasks
-- statement:
--   Module `Submission.TightCorner.ChenFocalMasks` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenFocalMasks.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_5f.hex_31.Def_MTightCornerChenFocalLaw
import Definitions.hex_cb.hex_0c.Def_MTightCornerChenPolicy
import Definitions.hex_f9.hex_06.Def_MOAIProbabilityMatroidProphetGroupConditioning

namespace TightCorner.ChenPolicy
open OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm Finset

/-- The observed H, parity, and raw T masks are fixed on a D/C slice. -/
theorem chen_focal_masks_fixed {n : ℕ} (s : ChenDCTop n) (U : Finset (Fin n))
    (o : {i // i ∉ U} → ChenDCSeed) (b b' : Fin U.card → ChenDCSeed) :
    let d := masks (chenFocalSeed s U o b)
    let d' := masks (chenFocalSeed s U o b')
    d.H = d'.H ∧ liveT (chenFocalSeed s U o b) = liveT (chenFocalSeed s U o b') ∧
      d.odd = d'.odd := by
  dsimp only [masks]
  exact ⟨rfl, rfl, rfl⟩

theorem chen_focal_trueGroup_fixed {n : ℕ} (M : Matroid (Fin n))
    (w : Fin n → Option ℤ) (i : ℤ) (s : ChenDCTop n) (U : Finset (Fin n))
    (o : {i // i ∉ U} → ChenDCSeed) (b b' : Fin U.card → ChenDCSeed) :
    trueGroup M (masks (chenFocalSeed s U o b)) w i =
      trueGroup M (masks (chenFocalSeed s U o b')) w i := by
  ext e
  simp only [mem_trueGroup, candidate, (chen_focal_masks_fixed s U o b b').1]

/-- Express an actual resampled slice in the upstream focal-replacement form. -/
theorem chen_focal_masks_replace {n : ℕ} (s : ChenDCTop n) (U : Finset (Fin n))
    (o : {i // i ∉ U} → ChenDCSeed) (b b' : Fin U.card → ChenDCSeed) :
    let d := masks (chenFocalSeed s U o b)
    let d' := masks (chenFocalSeed s U o b')
    d = focalMasks d' U (d.D ∩ U) (d.C ∩ U) (d.T ∩ U) := by
  classical
  intro d d'
  have hD : d.D \ U = d'.D \ U := by
    ext e
    by_cases he : e ∈ U
    · simp [he]
    · have ho := (chenFocalSeed_outside s U o b e he).trans (chenFocalSeed_outside s U o b' e he).symm
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      change (e ∈ recordDMask (chenFocalSeed s U o b) ∧ _) ↔
        (e ∈ recordDMask (chenFocalSeed s U o b') ∧ _)
      unfold recordDMask
      rw [Finset.mem_filter, Finset.mem_filter]
      have hbits : recordDBits (chenFocalSeed s U o b) e = recordDBits (chenFocalSeed s U o b') e :=
        congrArg (fun l => l.2.2.1) ho
      rw [hbits]
  have hCraw : liveC (chenFocalSeed s U o b) \ U = liveC (chenFocalSeed s U o b') \ U := by
    ext e
    by_cases he : e ∈ U
    · simp [he]
    · have ho := (chenFocalSeed_outside s U o b e he).trans (chenFocalSeed_outside s U o b' e he).symm
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      change (e ∈ liveC (chenFocalSeed s U o b) ∧ _) ↔
        (e ∈ liveC (chenFocalSeed s U o b') ∧ _)
      unfold liveC
      rw [Finset.mem_filter, Finset.mem_filter]
      have hbits : recordCBits (chenFocalSeed s U o b) e = recordCBits (chenFocalSeed s U o b') e :=
        congrArg (fun l => l.2.2.2.1) ho
      rw [hbits]
  obtain ⟨hH, hTraw, hodd⟩ := chen_focal_masks_fixed s U o b b'
  have drop (A B : Finset (Fin n)) (hAB : A \ U = B \ U) :
      (A \ d.D) \ U = (B \ d'.D) \ U := by
    have eq (X Y : Finset (Fin n)) : (X \ Y) \ U = (X \ U) \ (Y \ U) := by
      ext e
      simp only [mem_sdiff]
      tauto
    rw [eq, eq B, hAB, hD]
  have hC : d.C \ U = d'.C \ U := drop _ _ hCraw
  have hT : d.T \ U = d'.T \ U := drop _ _ (congrArg (· \ U) hTraw)
  have hsplit (S : Finset (Fin n)) : (S \ U) ∪ (S ∩ U) = S := by
    ext e
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  change d = ⟨d'.H, (d'.D \ U) ∪ (d.D ∩ U), (d'.C \ U) ∪ (d.C ∩ U),
    (d'.T \ U) ∪ (d.T ∩ U), d'.odd⟩
  rw [← hH, ← hD, ← hC, ← hT, ← hodd, hsplit, hsplit, hsplit]

end TightCorner.ChenPolicy


