-- Prove2me | Definitions.hex_b0.hex_39.Def_MTightCornerGhostLaw
-- name    : MTightCornerGhostLaw
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:46:42.09786+00:00
-- url     : https://prove2.me/theorems/b0398c41-07a9-59d0-a71b-64de9ad8e95a
-- title:
--   Matroid prophet module Submission.TightCorner.GhostLaw
-- statement:
--   Module `Submission.TightCorner.GhostLaw` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/GhostLaw.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_c1.hex_bf.Def_MTightCornerChenFocalEvent
import Definitions.hex_05.hex_f1.Def_MTightCornerChenMaskLaw
import Definitions.hex_38.hex_de.Def_MOAIProbabilityMatroidProphetAdaptiveResampling
import Definitions.hex_77.hex_56.Def_MOAIProbabilityMatroidProphetProductRestriction

namespace TightCorner
open OAI.MatroidProphet Finset
noncomputable section
variable {k : ℕ}

def packGhost (a : Fin k → Fin 8 → Bool) (B : Finset (Fin k)) : Fin k → ChenDCSeed :=
  fun i => (a i, (recordBitCodeEquiv 18).symm (if i ∈ B then ⟨0, by norm_num⟩ else ⟨31840, by norm_num⟩))

theorem pack_code (a : Fin k → Fin 8 → Bool) (B : Finset (Fin k)) (i : Fin k) :
    recordBitCode (packGhost a B i).2 < 31840 ↔ i ∈ B := by
  by_cases h : i ∈ B <;> simp [recordBitCode, packGhost, h]

def aug (b : Fin k → ChenDCSeed) (F : Finset (Fin k)) : Fin k → ChenDCSeed :=
  packGhost (fun i => (b i).1) (localMask (fun _ c => recordBitCode c < 1080) (fun i => (b i).2) ∪ F)

theorem aug_code (b : Fin k → ChenDCSeed) (F : Finset (Fin k)) (i : Fin k) :
    recordBitCode (aug b F i).2 < 31840 ↔ recordBitCode (b i).2 < 1080 ∨ i ∈ F := by
  simp [aug, pack_code, localMask]

private theorem pack_event (b : Fin k → ChenDCSeed) :
    chenFocalRoleEvent (packGhost (fun i => (b i).1)
      (localMask (fun _ c => recordBitCode c < 31840) (fun i => (b i).2))) = chenFocalRoleEvent b := by
  let B := localMask (fun _ c => recordBitCode c < 31840) (fun i => (b i).2)
  let z := packGhost (fun i => (b i).1) B
  funext f R
  apply propext
  unfold chenFocalRoleEvent
  apply forall_congr'
  intro i
  have hc : roleC (recordLocalDCBlockEquiv.symm (z i, (false, fun _ => false, fun _ => false))) ↔
      roleC (recordLocalDCBlockEquiv.symm (b i, (false, fun _ => false, fun _ => false))) := by
    change recordBitCode (z i).2 < 31840 ↔ recordBitCode (b i).2 < 31840
    simp [z, pack_code, B, localMask]
  change recordRoleConstraint _ _ _ _ (recordLocalDCBlockEquiv.symm (z i, _)) ↔ _
  unfold recordRoleConstraint
  rw [hc]
  rfl

private theorem union_bits (V : Finset (Fin k)) (f : Finset (Fin k) → ℝ) :
    bitsExpectation (fun _ => (tau : ℝ)) V (fun C =>
      bitsExpectation (fun _ => (ghostRate : ℝ)) V (fun F => f (C ∪ F))) =
    bitsExpectation (fun _ => (t : ℝ)) V f := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp
  | @insert e V he ih =>
    have h := ih (fun A => f (insert e A))
    simp only [bitsExpectation_insert _ V e he, insert_union, union_insert, insert_idem,
      bitsExpectation_add, bitsExpectation_mul_left]
    rw [ih f, h]
    norm_num [ghostRate, tau, t]
    <;> ring

private theorem threshold_avg (m : ℕ) (hm : m ≤ 2 ^ 18) (f : Finset (Fin k) → ℝ) :
    uniformAverage (fun c : Fin k → Fin 18 → Bool => f (localMask (fun _ b => recordBitCode b < m) c)) =
      bitsExpectation (fun _ => (m : ℝ) / 2 ^ 18) univ f := by
  refine (uniformAverage_localMask _ f).trans ?_
  congr 1
  funext i
  exact threshold_frequency 18 m hm

theorem ghost_average (w : (Fin k → Fin 8 → Bool) → ℝ)
    (f : ((Fin k → Fin 6) → Finset (Fin k) → Prop) → ℝ) :
    uniformAverage (fun b : Fin k → ChenDCSeed => w (fun i => (b i).1) * bitsExpectation (fun _ => (ghostRate : ℝ)) univ
      (fun F => f (chenFocalRoleEvent (aug b F)))) =
    uniformAverage (fun b : Fin k → ChenDCSeed => w (fun i => (b i).1) * f (chenFocalRoleEvent b)) := by
  let e := (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin 8 → Bool) (fun _ => Fin 18 → Bool)).symm
  rw [← uniformAverage_congr_equiv e, ← uniformAverage_congr_equiv e (fun b => w (fun i => (b i).1) * f (chenFocalRoleEvent b)),
    uniformAverage_prod_left', uniformAverage_prod_left']
  apply congrArg uniformAverage
  funext a
  let g := fun B => f (chenFocalRoleEvent (packGhost a B))
  let G := fun C => bitsExpectation (fun _ => (ghostRate : ℝ)) univ (fun F => g (C ∪ F))
  change uniformAverage (fun c : Fin k → Fin 18 → Bool => w a * G (localMask (fun _ x => recordBitCode x < 1080) c)) =
    uniformAverage (fun c => w a * f (chenFocalRoleEvent (e (a,c))))
  rw [uniformAverage_mul_left,uniformAverage_mul_left]
  apply congrArg (w a * ·)
  refine (threshold_avg 1080 (by norm_num) G).trans ?_
  refine Eq.trans ?_ (b := uniformAverage (fun c : Fin k → Fin 18 → Bool =>
    g (localMask (fun _ x => recordBitCode x < 31840) c))) ?_
  · rw [threshold_avg 31840 (by norm_num) g]
    simpa only [tau, t, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Nat.cast_ofNat] using union_bits univ g
  · apply congrArg uniformAverage
    funext c
    exact congrArg f (pack_event (e (a,c)))

theorem ghost_cover (P : Finset (Fin k)) :
    bitsExpectation (fun _ => (ghostRate : ℝ)) univ (fun F => if P ⊆ F then 1 else 0) =
      (ghostRate : ℝ) ^ P.card := by
  rw [bitsExpectation_restrict _ univ P (subset_univ _) _ (by
    intro S S' h
    have he : P ⊆ S ↔ P ⊆ S' := ⟨fun H i hi => (h i hi).mp (H hi), fun H i hi => (h i hi).mpr (H hi)⟩
    simp only [he])]
  induction P using Finset.induction_on with
  | empty => simp
  | @insert e V he ih =>
    rw [bitsExpectation_insert _ V e he, card_insert_of_notMem he, pow_succ']
    have h0 : bitsExpectation (fun _ => (ghostRate : ℝ)) V
        (fun F => if insert e V ⊆ F then 1 else 0) = 0 := by
      refine Eq.trans ?_ (bitsExpectation_const (fun _ => (ghostRate : ℝ)) V 0)
      apply bitsExpectation_congr
      intro S hS
      exact if_neg (fun h => he (hS (h (mem_insert_self ..))))
    rw [h0, mul_zero, zero_add, ← ih]
    congr 1
    apply bitsExpectation_congr
    intro S _
    have hh : insert e V ⊆ insert e S ↔ V ⊆ S := by
      refine ⟨fun h i hi => (mem_insert.mp (h (mem_insert_of_mem hi))).resolve_left ?_,
        fun h => insert_subset_insert e h⟩
      exact fun h => he (h ▸ hi)
    simp [hh]

end
end TightCorner


