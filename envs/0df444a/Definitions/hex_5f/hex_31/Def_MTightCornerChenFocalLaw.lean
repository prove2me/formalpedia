-- Prove2me | Definitions.hex_5f.hex_31.Def_MTightCornerChenFocalLaw
-- name    : MTightCornerChenFocalLaw
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:34:54.14733+00:00
-- url     : https://prove2.me/theorems/5f31e906-0d26-52de-aaae-2eb0249eadf3
-- title:
--   Matroid prophet module Submission.TightCorner.ChenFocalLaw
-- statement:
--   Module `Submission.TightCorner.ChenFocalLaw` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenFocalLaw.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_d3.hex_d6.Def_MTightCornerFocalAverage
import Definitions.hex_76.hex_a1.Def_MTightCornerRecordSeed

/-! The focal resampling law is a transpose of the actual fair seed. In
particular it fixes H everywhere, not just outside the focal set: a true group
is selected using H, so resampling the whole local block would not be valid. -/

namespace TightCorner
open MeasureTheory

abbrev ChenDCSeed := (Fin 8 → Bool) × (Fin 18 → Bool)
abbrev ChenDCTop (n : ℕ) := (Fin n → RecordLocalDCTail) × RecordSharedSeed

def recordLocalDCBlockEquiv : RecordLocalSeed ≃ ChenDCSeed × RecordLocalDCTail :=
  recordLocalDCTranspose.trans (Equiv.prodAssoc _ _ _).symm

/-- Transpose all the D/C coordinates, independent of the subsequent choice of group. -/
def recordDCLayoutEquiv (n : ℕ) : RecordSeed n ≃ (Fin n → ChenDCSeed) × ChenDCTop n where
  toFun r := (fun e => (recordLocalDCBlockEquiv (r.1 e)).1,
    (fun e => (recordLocalDCBlockEquiv (r.1 e)).2, r.2))
  invFun z := (fun e => recordLocalDCBlockEquiv.symm (z.1 e, z.2.1 e), z.2.2)
  left_inv r := Prod.ext (funext fun e => recordLocalDCBlockEquiv.symm_apply_apply (r.1 e)) rfl
  right_inv z := Prod.ext
    (funext fun e => congrArg Prod.fst (recordLocalDCBlockEquiv.apply_symm_apply (z.1 e, z.2.1 e)))
    (Prod.ext
      (funext fun e => congrArg Prod.snd (recordLocalDCBlockEquiv.apply_symm_apply (z.1 e, z.2.1 e)))
      rfl)

@[simp] theorem recordDCLayoutEquiv_max {n : ℕ} (x : Fin n → ChenDCSeed) (s : ChenDCTop n)
    (e : Fin n) : recordMaxBit ((recordDCLayoutEquiv n).symm (x, s)) e = (s.1 e).1 := rfl

@[simp] theorem recordDCLayoutEquiv_h {n : ℕ} (x : Fin n → ChenDCSeed) (s : ChenDCTop n)
    (e : Fin n) : recordHBits ((recordDCLayoutEquiv n).symm (x, s)) e = (s.1 e).2.1 := rfl

@[simp] theorem recordDCLayoutEquiv_t {n : ℕ} (x : Fin n → ChenDCSeed) (s : ChenDCTop n)
    (e : Fin n) : recordTBits ((recordDCLayoutEquiv n).symm (x, s)) e = (s.1 e).2.2 := rfl

@[simp] theorem recordDCLayoutEquiv_shared {n : ℕ} (x : Fin n → ChenDCSeed) (s : ChenDCTop n) :
    ((recordDCLayoutEquiv n).symm (x, s)).2 = s.2 := rfl

@[simp] theorem recordDCLayoutEquiv_d {n : ℕ} (x : Fin n → ChenDCSeed) (s : ChenDCTop n)
    (e : Fin n) : recordDBits ((recordDCLayoutEquiv n).symm (x, s)) e = (x e).1 := rfl

@[simp] theorem recordDCLayoutEquiv_c {n : ℕ} (x : Fin n → ChenDCSeed) (s : ChenDCTop n)
    (e : Fin n) : recordCBits ((recordDCLayoutEquiv n).symm (x, s)) e = (x e).2 := rfl

/-- Build a real seed layout from a frozen base and the remaining focal D/C bits. -/
noncomputable def chenFocalSeed {n : ℕ} (s : ChenDCTop n) (U : Finset (Fin n))
    (o : {i // i ∉ U} → ChenDCSeed) (u : Fin U.card → ChenDCSeed) : RecordSeed n :=
  (recordDCLayoutEquiv n).symm ((focalCoordinates U).symm (u, o), s)

/-- The whole local block outside the focal group is fixed. -/
theorem chenFocalSeed_outside {n : ℕ} (s : ChenDCTop n) (U : Finset (Fin n))
    (o : {i // i ∉ U} → ChenDCSeed) (u : Fin U.card → ChenDCSeed)
    (e : Fin n) (he : e ∉ U) :
    (chenFocalSeed s U o u).1 e = recordLocalDCBlockEquiv.symm (o ⟨e, he⟩, s.1 e) := by
  change recordLocalDCBlockEquiv.symm ((focalCoordinates U).symm (u, o) e, s.1 e) = _
  rw [focalCoordinates_outside U u o e he]

/-- Within the group, the two masks use precisely the indexed focal coordinates. -/
theorem chenFocalSeed_dc_inside {n : ℕ} (s : ChenDCTop n) (U : Finset (Fin n))
    (o : {i // i ∉ U} → ChenDCSeed) (u : Fin U.card → ChenDCSeed)
    (e : Fin n) (he : e ∈ U) :
    (recordDBits (chenFocalSeed s U o u) e, recordCBits (chenFocalSeed s U o u) e) =
      u (Fintype.equivFinOfCardEq (Fintype.card_coe U) ⟨e, he⟩) := by
  change (focalCoordinates U).symm (u, o) e = _
  exact focalCoordinates_inside U u o e he

/-- No condition on whether the group is listed is imposed on the uniform law. -/
theorem recordFairSeed_integral_focal_le {n : ℕ} (U : ChenDCTop n → Finset (Fin n))
    (f : RecordSeed n → ℝ) (bound : ChenDCTop n → ℝ)
    (h : ∀ s (o : {i // i ∉ U s} → ChenDCSeed),
      uniformAverage (fun u => f (chenFocalSeed s (U s) o u)) ≤ bound s) :
    (∫ r, f (recordSeedEquiv n r) ∂recordFairSeedMeasure n) ≤ uniformAverage bound := by
  rw [recordFairSeed_integral_uniform_layout]
  change uniformAverage f ≤ uniformAverage bound
  rw [← uniformAverage_congr_equiv (recordDCLayoutEquiv n).symm f]
  exact uniformAverage_adaptive_focal_bound U
    (fun x s => f ((recordDCLayoutEquiv n).symm (x, s))) bound h

/-- Events depending only on a block of `k` D/C pairs have the same average
under the isolated product law and under the `k`-label record fair-seed law. -/
theorem uniformAverage_dc_eq_recordFairSeed {k : ℕ} (f : (Fin k → ChenDCSeed) → ℝ) :
    uniformAverage f =
      ∫ b, f (recordDCLayoutEquiv k (recordSeedEquiv k b)).1 ∂recordFairSeedMeasure k := by
  rw [recordFairSeed_integral_uniform_layout k (fun r => f (recordDCLayoutEquiv k r).1)]
  change _ = uniformAverage (fun r => f (recordDCLayoutEquiv k r).1)
  rw [← uniformAverage_congr_equiv (recordDCLayoutEquiv k).symm
    (fun r => f (recordDCLayoutEquiv k r).1)]
  have hcomp : (fun r => f (recordDCLayoutEquiv k r).1) ∘ (recordDCLayoutEquiv k).symm =
      (fun z => f z.1) := by
    funext z
    simp
  rw [hcomp, uniformAverage_prod_right (fun a : Fin k → ChenDCSeed => fun _ : ChenDCTop k => f a)]
  simp only [uniformAverage_const]

end TightCorner


