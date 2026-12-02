-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_RegularityIntegral_proof_cafd9be93c5a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T17:13:07.723026+00:00
-- url     : https://prove2.me/submissions/59e4de87-22e1-49e2-8a5e-e65c567e2d14

import Mathlib
import Definitions.hex_e0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ExistsIntValuationLtOne
import Definitions.hex_2c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsMoreExtra
import Definitions.hex_e4.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsBisMore
import Theorems.hex_f2.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Inter_HorizNotMem_proof_150eb7ad4a84
import Theorems.hex_b4.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingFrac_proof_cba16ef3484e
import Theorems.hex_77.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Inter_R1_proof_5e729333b915
import Theorems.hex_bc.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityAdditive_proof_017e746c1ac6
import Theorems.hex_9e.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityDivisorSupportClosed_proof_17cf04f91848
import Theorems.hex_8f.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityFunctionFieldNumber_proof_d829b5b7d221
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityIndependence_proof_efef31d39b61
import Theorems.hex_58.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityValuationCentre_exists_int_valuation_lt_one_3c7df0df2e3a
import Theorems.hex_e0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_SpecIntHeightFormula_proof_48f03df5f831
import Theorems.hex_db.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_proof_a99c5ef0113c
import Theorems.hex_d9.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_proof_05d5e0e5668e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
namespace RegularityIntegral
theorem _root_.solution (hC : RegularityValuationCentre.Statement) (hB : RegularityRelativeClosedPoint.Statement) :
    RegularityIntegral.Statement := by
  intro K _ ι _ P hP x
  obtain ⟨hF, hNF⟩ := RegularityFunctionFieldNumber.proof K ι P hP
  let _ := hF.toField
  have hv : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (funField P)),
      v.valuation (funField P) (x : funField P) ≤ 1 := by
    intro v
    obtain ⟨n, hn0, hn⟩ := RegularityValuationCentre.exists_int_valuation_lt_one v
    obtain ⟨W, hW, hPW, hnW, hsub⟩ := hC K ι P hP.2.1 _ (v.valuation (funField P)) n hn
    have hWP : W ≠ P := by
      rintro rfl
      have h0 : n ∈ W.comap (C : ℤ →+* MRing ι) := hnW
      rw [show W.comap (C : ℤ →+* MRing ι) = ⊥ from hP.2.2.1, Ideal.mem_bot] at h0
      exact hn0 h0
    exact hsub x (x.2 W (hB K ι P W hP hW hPW hWP) hPW)
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (funField P)
    (x : funField P) hv
  have hint : IsIntegral ℤ (x : funField P) := hy ▸ (Algebra.IsIntegral.isIntegral y).algebraMap
  let f : funField P →ₐ[ℤ] FractionRing (MRing ι ⧸ P) :=
    { (funField P).subtype with commutes' := fun n => by simp }
  exact hint.map f
end RegularityIntegral
end GroundTheory.Heights₂.Heights.Inter
