-- Prove2me | solution 1 for GlobalTheory.Glue.SiegLoc.psi_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:16:16.780125+00:00
-- url     : https://prove2.me/submissions/ed996f2d-8433-49c7-b36a-ed6edb200e59

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDlog
import Definitions.hex_e6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDlogCoef
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_b4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficientsStatement
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_45.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpOfPow
import Definitions.hex_c2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogCoordsUnitValueTwoVariableIntegralExpansion
import Theorems.hex_f3.hex_46.Thm_GlobalTheory_Glue_EvTwist_part_coeff
import Theorems.hex_92.hex_58.Thm_GlobalTheory_Glue_IsExpIn_par
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_KumDlog_IsDer_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.SiegLoc
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.Glue.SiegLoc
theorem _root_.solution {T : GlobalTheory.K5.Tower p Ω} {n : ℕ} {ψ : O0 p →+* Ω} (hψ : IsReb T n ψ) (i : ℕ) (a : Lau p) :
    ∃ b : O0 p, ψ (algebraMap (Lau p) (O0 p) (EvTwist.part ((p ^ n : ℕ) : ℤ) (i : ℤ) a)) =
      T.qq n ^ i * algebraMap (O0 p) Ω b := by
  set c := EvTwist.part ((p ^ n : ℕ) : ℤ) (i : ℤ) a with hc
  set B : Lau p := HahnSeries.single (-(i : ℤ)) 1 * c with hB
  have hcB : c = HahnSeries.single (1 : ℤ) (1 : ℤ_[p]) ^ i * B := by
    rw [hB, ← mul_assoc, HahnSeries.single_pow, HahnSeries.single_mul_single]
    simp [HahnSeries.single_zero_one]
  have hBc : ∀ r : ℤ, B.coeff r = c.coeff (r + i) := fun r => by
    have := HahnSeries.coeff_single_mul_add (r := (1 : ℤ_[p])) (x := c) (a := r + i) (b := -(i : ℤ))
    rw [one_mul, add_neg_cancel_right] at this
    exact this
  have hpos : (0 : ℤ) < (p : ℤ) ^ n := pow_pos (by exact_mod_cast hp.out.pos) n
  have hs := hψ.sub (EvTwist.contr ((p : ℤ) ^ n) hpos B) B (fun _ => rfl) (fun r hr => by
    rw [hBc, hc, EvTwist.part_coeff, if_neg]
    intro h
    apply hr
    have := Int.emod_add_mul_ediv (r + i) ((p ^ n : ℕ) : ℤ)
    rw [h] at this
    push_cast at this
    exact ⟨(r + i) / (p : ℤ) ^ n, by linarith⟩)
  have hq : ψ (algebraMap (Lau p) (O0 p) (HahnSeries.single (1 : ℤ) (1 : ℤ_[p]))) = T.qq n := hψ.par
  exact ⟨_, by rw [hcB, map_mul, map_mul, map_pow, map_pow, hq, hs]⟩
end GlobalTheory.Glue.SiegLoc
