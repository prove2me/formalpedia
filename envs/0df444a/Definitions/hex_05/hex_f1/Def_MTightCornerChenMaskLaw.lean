-- Prove2me | Definitions.hex_05.hex_f1.Def_MTightCornerChenMaskLaw
-- name    : MTightCornerChenMaskLaw
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:25:17.294386+00:00
-- url     : https://prove2.me/theorems/05f118f5-fc9b-5faa-9e1a-6e535e699651
-- title:
--   Matroid prophet module Submission.TightCorner.ChenMaskLaw
-- statement:
--   Module `Submission.TightCorner.ChenMaskLaw` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenMaskLaw.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_9d.hex_88.Def_MTightCornerMaskAverage
import Definitions.hex_76.hex_a1.Def_MTightCornerRecordSeed
import Definitions.hex_67.hex_9f.Def_MTightCornerParameters

namespace TightCorner
open Finset OAI.MatroidProphet

/-- An actual seed written as the independent H, D, C, T, parity, max,
phase, and branch blocks. Every bit is accounted for in this equivalence. -/
abbrev ChenBlockSeed (n : ℕ) := (Fin n → Fin 8 → Bool) ×
  ((Fin n → Fin 8 → Bool) × ((Fin n → Fin 18 → Bool) × ((Fin n → Fin 18 → Bool) ×
    (Bool × ((Fin n → Bool) × ((Fin 25 → Bool) × (Fin 1 → Bool)))))))

def chenBlockEquiv (n : ℕ) : ChenBlockSeed n ≃ RecordSeed n where
  toFun x := (fun i => (x.2.2.2.2.2.1 i, (x.1 i, (x.2.1 i, (x.2.2.1 i, x.2.2.2.1 i)))),
    (x.2.2.2.2.2.2.1, (x.2.2.2.2.2.2.2, x.2.2.2.2.1)))
  invFun r := (recordHBits r, (recordDBits r, (recordCBits r, (recordTBits r,
    (recordParityBit r, (recordMaxBit r, (r.2.1, r.2.2.1)))))))
  left_inv x := by
    rcases x with ⟨a, b, c, d, p, m, u, v⟩
    rfl
  right_inv r := by
    rcases r with ⟨a, p, b, o⟩
    rfl

theorem threshold_frequency (k m : ℕ) (hm : m ≤ 2 ^ k) :
    localFrequency (fun b : Fin k → Bool => recordBitCode b < m) = (m : ℝ) / (2 ^ k) := by
  classical
  unfold localFrequency
  rw [Fintype.card_subtype, recordBitCode_lt_card k m hm]
  simp [Fintype.card_fun]

private theorem h_frequency :
    localFrequency (fun b : Fin 8 → Bool => recordBitCode b < 33) = (h : ℝ) := by
  classical
  unfold localFrequency
  rw [Fintype.card_subtype, record_h_block_count]
  norm_num [Fintype.card_fun, h]

theorem uniformAverage_parity (f : Bool → ℝ) : uniformAverage f = (f false + f true) / 2 := by
  simp [uniformAverage, Fintype.sum_bool, add_comm]

private theorem group_nested_masks {n : ℕ}
    (g : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ) :
    uniformAverage (fun d : Fin n → Fin 8 → Bool =>
      uniformAverage (fun c : Fin n → Fin 18 → Bool =>
        uniformAverage (fun r : Fin n → Fin 18 → Bool =>
          g (localMask (fun _ b => recordBitCode b < 131) d)
            (localMask (fun _ b => recordBitCode b < 1080) c)
            (localMask (fun _ b => recordBitCode b < 1080) r)))) =
    bitsExpectation (fun _ => (rho : ℝ)) univ (fun D =>
      bitsExpectation (fun _ => (tau : ℝ)) univ (fun C =>
        bitsExpectation (fun _ => (tau : ℝ)) univ (g D C))) := by
  have hd (f : Finset (Fin n) → ℝ) :
      uniformAverage (fun d : Fin n → Fin 8 → Bool => f (localMask (fun _ b => recordBitCode b < 131) d)) =
        bitsExpectation (fun _ => (rho : ℝ)) univ f := by
    refine (uniformAverage_localMask _ f).trans ?_
    congr 1
    funext i
    exact (threshold_frequency 8 131 (by norm_num)).trans (by norm_num [rho])
  have ht (f : Finset (Fin n) → ℝ) :
      uniformAverage (fun d : Fin n → Fin 18 → Bool => f (localMask (fun _ b => recordBitCode b < 1080) d)) =
        bitsExpectation (fun _ => (tau : ℝ)) univ f := by
    refine (uniformAverage_localMask _ f).trans ?_
    congr 1
    funext i
    exact (threshold_frequency 18 1080 (by norm_num)).trans (by norm_num [tau])
  refine Eq.trans ?_ (hd _)
  apply congrArg (fun f => uniformAverage f)
  funext d
  refine Eq.trans ?_ (ht _)
  apply congrArg (fun f => uniformAverage f)
  funext c
  exact ht _

theorem filter_eq_of_iff {α : Type*} (V : Finset α) (p q : α → Prop)
    (hp : DecidablePred p) (hq : DecidablePred q) (h : ∀ e, p e ↔ q e) :
    @Finset.filter α p hp V = @Finset.filter α q hq V := by
  apply Finset.ext
  intro e
  exact (@Finset.mem_filter α p hp V e).trans ((and_congr_right fun _ => h e).trans
    (@Finset.mem_filter α q hq V e).symm)

/-- The four masks and parity have their exact product marginals. This formula
is only for functions that ignore phase, branch and max after those are fixed;
it makes no claim that the adversary is limited to seeing these projections. -/
theorem record_mask_average {n : ℕ}
    (f : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool → ℝ) :
    uniformAverage (fun r : RecordSeed n => f (recordHMask r) (recordDMask r)
      (liveC r) (liveT r) (recordParityBit r)) =
    bitsExpectation (fun _ => (h : ℝ)) univ (fun H =>
      bitsExpectation (fun _ => (rho : ℝ)) univ (fun D =>
        bitsExpectation (fun _ => (tau : ℝ)) univ (fun C =>
          bitsExpectation (fun _ => (tau : ℝ)) univ (fun T =>
            (f H D C T false + f H D C T true) / 2)))) := by
  classical
  rw [← uniformAverage_congr_equiv (chenBlockEquiv n)]
  have h (x : ChenBlockSeed n) : recordHMask (chenBlockEquiv n x) =
        localMask (fun _ b => recordBitCode b < 33) x.1 := by
    unfold recordHMask localMask
    refine filter_eq_of_iff univ _ _ _ _ (fun _ => Iff.rfl)
  have hd (x : ChenBlockSeed n) : recordDMask (chenBlockEquiv n x) =
        localMask (fun _ b => recordBitCode b < 131) x.2.1 := by
    unfold recordDMask localMask
    refine filter_eq_of_iff univ _ _ _ _ (fun _ => Iff.rfl)
  have hc (x : ChenBlockSeed n) : liveC (chenBlockEquiv n x) =
        localMask (fun _ b => recordBitCode b < 1080) x.2.2.1 := by
    unfold liveC localMask
    refine filter_eq_of_iff univ _ _ _ _ (fun _ => Iff.rfl)
  have ht (x : ChenBlockSeed n) : liveT (chenBlockEquiv n x) =
        localMask (fun _ b => recordBitCode b < 1080) x.2.2.2.1 := by
    unfold liveT localMask
    refine filter_eq_of_iff univ _ _ _ _ (fun _ => Iff.rfl)
  have hp (x : ChenBlockSeed n) : recordParityBit (chenBlockEquiv n x) = x.2.2.2.2.1 := rfl
  have hrewrite : (fun x : ChenBlockSeed n => f (recordHMask (chenBlockEquiv n x))
      (recordDMask (chenBlockEquiv n x)) (liveC (chenBlockEquiv n x))
      (liveT (chenBlockEquiv n x)) (recordParityBit (chenBlockEquiv n x))) =
      fun x => f (localMask (fun _ b => recordBitCode b < 33) x.1)
        (localMask (fun _ b => recordBitCode b < 131) x.2.1)
        (localMask (fun _ b => recordBitCode b < 1080) x.2.2.1)
        (localMask (fun _ b => recordBitCode b < 1080) x.2.2.2.1) x.2.2.2.2.1 := by
    funext x
    rw [h, hd, hc, ht, hp]
  change uniformAverage (fun x : ChenBlockSeed n => f (recordHMask (chenBlockEquiv n x))
      (recordDMask (chenBlockEquiv n x)) (liveC (chenBlockEquiv n x))
      (liveT (chenBlockEquiv n x)) (recordParityBit (chenBlockEquiv n x))) = _
  rw [hrewrite]
  simp_rw [uniformAverage_prod_left']
  simp only [uniformAverage_const, uniformAverage_parity]
  let G (H : Finset (Fin n)) := bitsExpectation (fun _ => (rho : ℝ)) univ (fun D =>
    bitsExpectation (fun _ => (tau : ℝ)) univ (fun C =>
      bitsExpectation (fun _ => (tau : ℝ)) univ (fun T =>
        (f H D C T false + f H D C T true) / 2)))
  have hm := uniformAverage_localMask (fun (_ : Fin n) (b : Fin 8 → Bool) => recordBitCode b < 33) G
  refine Eq.trans ?_ (hm.trans ?_)
  · apply congrArg (fun f => uniformAverage f)
    funext b
    exact group_nested_masks (fun D C T => (f _ D C T false + f _ D C T true) / 2)
  · congr 1
    funext i
    exact h_frequency

abbrev ChenGroupDraw (n : ℕ) := (Fin n → (Fin 8 → Bool) × (Fin 18 → Bool)) ×
  ((Fin n → Fin 18 → Bool) × Bool)

/-- D, C, T and parity at fixed observed mask. The explicit splitting allows the
D/C block to be re-enumerated by any true group, before the T block is averaged. -/
theorem record_group_draw_average {n : ℕ}
    (f : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool → ℝ) :
    uniformAverage (fun x : ChenGroupDraw n =>
      f (localMask (fun _ b => recordBitCode b < 131) (fun i => (x.1 i).1))
        (localMask (fun _ b => recordBitCode b < 1080) (fun i => (x.1 i).2))
        (localMask (fun _ b => recordBitCode b < 1080) x.2.1) x.2.2) =
    bitsExpectation (fun _ => (rho : ℝ)) univ (fun D =>
      bitsExpectation (fun _ => (tau : ℝ)) univ (fun C =>
        bitsExpectation (fun _ => (tau : ℝ)) univ (fun T =>
          (f D C T false + f D C T true) / 2))) := by
  let e := (Equiv.prodCongr (Equiv.arrowProdEquivProdArrow (Fin n)
    (fun _ => Fin 8 → Bool) (fun _ => Fin 18 → Bool)).symm
      (Equiv.refl ((Fin n → Fin 18 → Bool) × Bool)))
  rw [← uniformAverage_congr_equiv e]
  change uniformAverage (fun x : ((Fin n → Fin 8 → Bool) × (Fin n → Fin 18 → Bool)) ×
      ((Fin n → Fin 18 → Bool) × Bool) =>
    f (localMask (fun _ b => recordBitCode b < 131) x.1.1)
      (localMask (fun _ b => recordBitCode b < 1080) x.1.2)
      (localMask (fun _ b => recordBitCode b < 1080) x.2.1) x.2.2) = _
  simp_rw [uniformAverage_prod_left']
  simp only [uniformAverage_parity]
  exact group_nested_masks (fun D C T => (f D C T false + f D C T true) / 2)

end TightCorner


