-- Prove2me | solution 2 for GlobalTheory.SstPer.Cob.texp_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:35.86371+00:00
-- url     : https://prove2.me/submissions/ee397ad9-a1d1-4a95-bf83-54b623d872b0

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_71.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EcoefQNormLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_a1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableExpCocycleCoboundaryModFil
import Theorems.hex_46.hex_1a.Thm_GlobalTheory_SstPer_Cob_texp_mul
import Theorems.hex_58.hex_17.Thm_GlobalTheory_SstPer_Cob_sum_eq_smul_texp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.SstPer GlobalTheory.SstPer.Cob
namespace GlobalTheory.SstPer.Cob
theorem _root_.solution {S : Type} [CommRing S] (ψ : ℚ →+* S) {d : ℕ} (N : Matrix (Fin d) (Fin d) S)
    (hN : N ^ d = 0) (A B q p v z Y : S) (hpv : p * v = q) :
    (∑ n ∈ Finset.range d, (A * ψ ((n.factorial : ℚ)⁻¹) * (q * z) ^ n) • N ^ n) *
      (∑ n ∈ Finset.range d, (B * ψ ((n.factorial : ℚ)⁻¹) * (-p * (Y + v * z)) ^ n) • N ^ n) =
    A • ∑ n ∈ Finset.range d, (B * ψ ((n.factorial : ℚ)⁻¹) * (-p * Y) ^ n) • N ^ n := by
  rw [sum_eq_smul_texp, sum_eq_smul_texp, sum_eq_smul_texp, Matrix.smul_mul, Matrix.mul_smul,
    texp_mul ψ N hN, smul_smul, smul_smul, mul_comm A B]
  congr 2
  linear_combination (-z) * hpv
end GlobalTheory.SstPer.Cob
