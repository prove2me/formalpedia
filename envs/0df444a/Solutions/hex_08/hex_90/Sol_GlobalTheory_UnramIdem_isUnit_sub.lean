-- Prove2me | solution 1 for GlobalTheory.UnramIdem.isUnit_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:40.571111+00:00
-- url     : https://prove2.me/submissions/badc99d0-b4d3-41f8-8809-d483fc93527e

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.UnramIdem
variable {O ι : Type} [CommRing O] [Fintype ι]
namespace GlobalTheory.UnramIdem
theorem _root_.solution [IsDomain O] {m : ℕ} (hm : 0 < m) (hu : IsUnit (m : O)) {a b : O}
    (ha : a ^ m = 1) (hb : b ^ m = 1) (hab : a ≠ b) : IsUnit (a - b) := by
  have hg := (Commute.all a b).geom_sum₂_mul m
  rw [ha, hb, sub_self] at hg
  have h0 := (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 hab)
  have h1 : a - b ∣ ∑ i ∈ Finset.range m, b ^ i * b ^ (m - 1 - i) -
      ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← sub_mul]
    exact (dvd_sub_comm.1 (sub_dvd_pow_sub_pow a b i)).mul_right _
  rw [h0, sub_zero, geom_sum₂_self] at h1
  exact isUnit_of_dvd_unit h1 (hu.mul ((IsUnit.of_pow_eq_one hb hm.ne').pow _))
end GlobalTheory.UnramIdem
