-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_GrassmannianFibreDegree_geoNum_span_90ee4b38dd63
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:16:28.932534+00:00
-- url     : https://prove2.me/submissions/e7ebe58a-c0de-45a0-b623-8b1c044927b8

import Mathlib
import Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
import Definitions.hex_27.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassLinesProj
import Definitions.hex_24.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ConservationDegreeFormOfExistence
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_ca.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsExamples
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_07.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassFibreDegree
import Theorems.hex_24.hex_da.Thm_P2M_GroundTheory_Heights__Heights_GrassmannianFibreDegree_span_eq_ker_410a6d9cee00
import Theorems.hex_6c.hex_74.Thm_P2M_GroundTheory_Heights__Heights_GrassmannianFibreDegree_isPrime_aee9610baf58
import Theorems.hex_a4.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_GrassmannianFibreDegree_isRelevant_17b4e0f8c842
import Theorems.hex_d6.hex_35.Thm_P2M_GroundTheory_Heights__Heights_GrassmannianFibreDegree_ringKrullDim_quot_63d5e9f4c1ee
import Theorems.hex_10.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_GrassmannianFibreDegree_intNum_bot_ea13f8463129
import Theorems.hex_36.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Bridge_intNum_map_eq_geoNum_ae1207418c56
import Theorems.hex_48.hex_75.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isMultiHomog_C_8aa21e557757
import Theorems.hex_78.hex_40.Thm_P2M_GroundTheory_Heights__Heights_Inter_Conservation_isMultiHomog_C_402bc878fee5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.GrassmannianFibreDegree
variable (n p : ℕ) [Fact p.Prime]
namespace GroundTheory.Heights₂.Heights.GrassmannianFibreDegree
theorem _root_.solution :
    geoNum n (Ideal.span {C (p : ℤ)} : Ideal (MRing (plBlocks 1 1 n)))
      (fun _ : Fin n => fun _ : Fin 1 => (1 : ℤ)) = 1 := by
  have := isPrime n p
  have hV : IsMultiProjPrime (Ideal.span {C (p : ℤ)} : Ideal (MRing (plBlocks 1 1 n))) :=
    ⟨isPrime n p, ⟨{C (p : ℤ)}, fun f hf => ⟨0, by
      rw [Set.mem_singleton_iff.mp hf]
      exact Inter.Conservation.isMultiHomog_C _⟩, rfl⟩, isRelevant n p⟩
  rw [← Bridge.intNum_map_eq_geoNum p n _ hV (Ideal.mem_span_singleton_self _) (ringKrullDim_quot n p)]
  have hb : (Ideal.span {C (p : ℤ)} : Ideal (MRing (plBlocks 1 1 n))).map
      (MvPolynomial.map (Int.castRingHom (ZMod p))) = ⊥ :=
    (Ideal.map_eq_bot_iff_le_ker _).mpr (span_eq_ker n p).le
  rw [hb]
  exact intNum_bot n p
end GroundTheory.Heights₂.Heights.GrassmannianFibreDegree
