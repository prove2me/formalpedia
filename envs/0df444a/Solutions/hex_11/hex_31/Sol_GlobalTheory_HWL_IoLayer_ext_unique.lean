-- Prove2me | solution 1 for GlobalTheory.HWL.IoLayer.ext_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:25:49.951801+00:00
-- url     : https://prove2.me/submissions/1bdba654-15d3-409f-883a-df4b6ad531ca

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLawsStatement
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoLayer
variable {O A E S : Type} [CommRing O] [CommRing A] [CommRing E] [CommRing S]
  [Algebra O A] [Algebra O E] [Algebra O S] [Algebra A E] [IsScalarTower O A E]
namespace GlobalTheory.HWL.IoLayer
theorem _root_.solution (p : ℕ) (π : A) (hπ : IsUnit (algebraMap A E π))
    (hd : ∀ (x : E) (k : ℕ), ∃ (a : A) (m : ℕ),
      x * algebraMap A E (π ^ m) - algebraMap A E a ∈ Ideal.span {((p : ℕ) : E) ^ k})
    (hs : ∀ x : S, (∀ n, (p : S) ^ n ∣ x) → x = 0) (F F' : E →ₐ[O] S)
    (h : ∀ a, F (algebraMap A E a) = F' (algebraMap A E a)) (x : E) : F x = F' x := by
  rw [← sub_eq_zero]
  refine hs _ fun k => ?_
  obtain ⟨a, m, hm⟩ := hd x k
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hm
  have h1 := congrArg F hc
  have h2 := congrArg F' hc
  rw [map_sub, map_mul, map_mul, map_pow _ (p : E), map_natCast] at h1 h2
  rw [← h, ← h] at h2
  have hu : IsUnit (F (algebraMap A E (π ^ m))) := by
    rw [map_pow]; exact (hπ.pow m).map F
  rw [← hu.dvd_mul_right]
  exact ⟨F c - F' c, by linear_combination h1 - h2⟩
end GlobalTheory.HWL.IoLayer
