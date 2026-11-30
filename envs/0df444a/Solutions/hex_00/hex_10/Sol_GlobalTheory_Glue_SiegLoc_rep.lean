-- Prove2me | solution 1 for GlobalTheory.Glue.SiegLoc.rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:27:25.801129+00:00
-- url     : https://prove2.me/submissions/9affb748-d43f-44a1-8094-05766d7ed617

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
import Theorems.hex_3f.hex_5c.Thm_GlobalTheory_Glue_SiegLoc_isAlgZp_int
import Theorems.hex_3e.hex_ef.Thm_GlobalTheory_Glue_SiegLoc_zpow_emod
import Theorems.hex_2d.hex_59.Thm_GlobalTheory_Glue_SiegLoc_ofInt_coeff
import Theorems.hex_13.hex_db.Thm_GlobalTheory_Glue_SiegLoc_psi_part
import Theorems.hex_be.hex_87.Thm_GlobalTheory_Glue_EvInj_zp_eq
import Theorems.hex_d4.hex_89.Thm_GlobalTheory_Glue_EvRing_ev_of_fintype
import Theorems.hex_8d.hex_48.Thm_GlobalTheory_Glue_EvRing_isAlgZp_mul
import Theorems.hex_37.hex_4a.Thm_GlobalTheory_Glue_EvRing_zp_eq
import Theorems.hex_3a.hex_e4.Thm_GlobalTheory_Glue_EvTwist_isAlgZp_of_pow
import Theorems.hex_a4.hex_47.Thm_GlobalTheory_Glue_EvTwist_isInt_of_pow
import Theorems.hex_f3.hex_46.Thm_GlobalTheory_Glue_EvTwist_part_coeff
import Theorems.hex_a8.hex_c3.Thm_GlobalTheory_Glue_EvTwist_sum_ite
import Theorems.hex_ed.hex_51.Thm_GlobalTheory_K5_Basic_isInt_intCast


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
theorem _root_.solution {T : GlobalTheory.K5.Tower p Ω} {L : ℕ} {ψ : O0 p →+* Ω} (hψ : IsReb T L ψ) (g : ℤ) (θ : ℤ → ℤ → ℤ) (S : ℤ → Finset ℤ)
    (r0 : ℤ) (h0 : ∀ k r : ℤ, r < r0 → θ k r = 0) :
    ∃ a : Fin (p ^ L) → Fin (p ^ L) → O0 p, ∀ u : ℕ → ℕ → ℤ, ∃ y',
      Ev ψ (fun r => ∑ k ∈ S r, (u (g * k % ((p ^ L : ℕ) : ℤ)).toNat (r % ((p ^ L : ℕ) : ℤ)).toNat : Ω) * (θ k r : Ω) *
          T.ζ L ^ (g * k))
        (∑ m : Fin (p ^ L), ∑ j : Fin (p ^ L),
          (u m j : Ω) * algebraMap (O0 p) Ω (a m j) * T.ζ L ^ (m : ℕ) * T.qq L ^ (j : ℕ)) y' := by
  have hN : 0 < p ^ L := pow_pos hp.out.pos L
  have hζ : T.ζ L ^ p ^ L = 1 := (T.prim L).pow_eq_one
  have hz : ∀ i : ℕ, (T.ζ L ^ i) ^ p ^ L = 1 := fun i => by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  let b : Fin (p ^ L) → Lau p := fun m =>
    ofInt (fun r => ∑ k ∈ S r, if g * k % ((p ^ L : ℕ) : ℤ) = ((m : ℕ) : ℤ) then θ k r else 0) r0
      fun r hr => Finset.sum_eq_zero fun k _ => by simp [h0 k r hr]
  choose a ha using fun (m j : Fin (p ^ L)) => psi_part hψ j (b m)
  refine ⟨a, fun u => ⟨_, EvRing.ev_of_fintype (ι := Fin (p ^ L) × Fin (p ^ L)) ψ _ _ _
    (fun s => (u s.1 s.2 : Ω) * T.ζ L ^ (s.1 : ℕ)) (fun s => EvTwist.part ((p ^ L : ℕ) : ℤ) ((s.2 : ℕ) : ℤ) (b s.1))
    (fun s => ⟨IsIntegral.mul (Basic.isInt_intCast _) (EvTwist.isInt_of_pow hN (hz _)),
      EvRing.isAlgZp_mul (isAlgZp_int _) (EvTwist.isAlgZp_of_pow hN (hz _))⟩) (fun r => ?_) ?_ rfl⟩⟩
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ m j : Fin (p ^ L), (u m j : Ω) * T.ζ L ^ (m : ℕ) *
        zp Ω ((EvTwist.part ((p ^ L : ℕ) : ℤ) ((j : ℕ) : ℤ) (b m)).coeff r) =
        if r % ((p ^ L : ℕ) : ℤ) = ((j : ℕ) : ℤ) then (u m j : Ω) * T.ζ L ^ (m : ℕ) * zp Ω ((b m).coeff r) else 0 := fun m j => by
      rw [EvTwist.part_coeff]
      split_ifs
      · rfl
      · rw [EvRing.zp_eq, map_zero, mul_zero]
    have h2 : ∀ m : Fin (p ^ L), ∑ j : Fin (p ^ L), (u m j : Ω) * T.ζ L ^ (m : ℕ) *
        zp Ω ((EvTwist.part ((p ^ L : ℕ) : ℤ) ((j : ℕ) : ℤ) (b m)).coeff r) =
        ∑ k ∈ S r, if g * k % ((p ^ L : ℕ) : ℤ) = ((m : ℕ) : ℤ) then
          (u m (r % ((p ^ L : ℕ) : ℤ)).toNat : Ω) * (θ k r : Ω) * T.ζ L ^ (m : ℕ) else 0 := fun m => by
      simp only [h1]
      rw [EvTwist.sum_ite (p ^ L) hN r (fun j => (u m j : Ω) * T.ζ L ^ (m : ℕ) * zp Ω ((b m).coeff r)),
        ofInt_coeff, EvRing.zp_eq, map_intCast, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · ring
      · simp
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [EvTwist.sum_ite (p ^ L) hN (g * k)
      (fun m => (u m (r % ((p ^ L : ℕ) : ℤ)).toNat : Ω) * (θ k r : Ω) * T.ζ L ^ m), ← zpow_emod hN hζ]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ha]
    ring
end GlobalTheory.Glue.SiegLoc
