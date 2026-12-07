-- Prove2me | solution 1 for GlobalTheory.ThA.exists_isStdOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:22:33.963322+00:00
-- url     : https://prove2.me/submissions/7031ccb2-740c-4617-94e9-339fe6c7dcd7

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_f6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTwoSidedHaarOfLeftInvariantProbabilityCompactUStatement
import Definitions.hex_7b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWContinuousUnitaryIrreducibleStatement
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_3e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNormalisedLocalBesselDatum
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_41.hex_62.Thm_Formalism_FourierDecayAlt_P_character_exists_alt
import Theorems.hex_46.hex_7e.Thm_Formalism_FourierDecayAlt_P_unitary_group_haar_exists
import Theorems.hex_b8.hex_7c.Thm_GlobalTheory_T_hcTypeW_continuous_unitary_irreducible
import Theorems.hex_b6.hex_02.Thm_GlobalTheory_T_isTwoSidedHaar_of_leftInvariant_probability_compactUnitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThA
open Formalism.FourierDecayAlt MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
namespace GlobalTheory.ThA
theorem _root_.solution (k r : ℕ) (L : Formalism.MainNotions.S.LocBessel k r) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hk : 1 ≤ k) (hsec : IsSection k r L.z L.z' μsec) :
    ∃ Bs : B.RealPlaceData k r L.Wp L.Wq, IsStdOf L μsec Bs := by
  obtain ⟨μG, hμG⟩ := P.unitary_group_haar_exists k r
  obtain ⟨χ, hχs, hχsupp, hχint⟩ := P.character_exists_alt
  have h1 := GlobalTheory.T.hcTypeW_continuous_unitary_irreducible k r L.z L.u L.Wp L.π L.hz.1 L.hz.2 L.hπ
  have h1' := GlobalTheory.T.hcTypeW_continuous_unitary_irreducible k r L.z' L.u' L.Wq L.π' L.hz'.1 L.hz'.2 L.hπ'
  have hW := GlobalTheory.T.isTwoSidedHaar_of_leftInvariant_probability_compactUnitary k r L.z L.μW L.hz.1 L.hz.2 L.hμW.1 L.hμW.2
  have hW' := GlobalTheory.T.isTwoSidedHaar_of_leftInvariant_probability_compactUnitary k r L.z' L.μW' L.hz'.1 L.hz'.2 L.hμW'.1 L.hμW'.2
  have hN := P.Dx2.MN.haar (k := k) r
  exact ⟨⟨L.z, L.z', L.π, L.π', μG, L.μW, D.muN k r, L.μW', μsec, χ, hk, L.hz.1, L.hz'.1, L.hz.2, L.hz'.2,
    h1.2.1, h1'.2.1, h1.2.2.2.1, h1'.2.2.2.1, h1.2.2.1, h1'.2.2.1, hμG, hW, hN, hW', hsec, hχs, hχsupp, hχint⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end GlobalTheory.ThA
