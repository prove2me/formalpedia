-- Prove2me | solution 1 for Formalism.MainNotions.BigCellDensity.settingTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:12:43.374487+00:00
-- url     : https://prove2.me/submissions/91318e00-629d-404b-9b26-5d26e545b180

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Theorems.hex_f6.hex_fc.Thm_Formalism_FourierDecayAlt_P_B2x3_haarG
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_41.hex_62.Thm_Formalism_FourierDecayAlt_P_character_exists_alt
import Theorems.hex_dc.hex_3b.Thm_Formalism_MainNotions_BridgeCSB_haarLieN
import Theorems.hex_85.hex_6a.Thm_P2M_Formalism_MainNotions_BridgeLemma__lbHaarUp_proved_9710c5be9b7a
import Theorems.hex_b4.hex_05.Thm_P2M_Formalism_MainNotions_BridgeLemma__lbRepOfHC_proved_359b32b90b62
import Theorems.hex_ac.hex_77.Thm_P2M_Formalism_MainNotions_BridgeLemma__lb_haarG_753902ed66af


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BigCellDensity
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.MainNotions.BigCellDensity
theorem _root_.solution : StandardBesselSetting := by
  intro k0 r L μsec hc hsec hκ0 hκ1
  obtain ⟨μG, hG⟩ := Formalism.MainNotions.BridgeLemma₅.lb_haarG (k0 + 1) r
  obtain ⟨χ, hχ1, hχ2, hχ3⟩ := Formalism.FourierDecayAlt.P.character_exists_alt
  obtain ⟨p1, p2, p3⟩ := Formalism.MainNotions.BridgeLemma₃.lbRepOfHC_proved (k0 + 1) r L.z L.u L.Wp L.π L.hz.1 L.hz.2 L.hπ
  obtain ⟨q1, q2, q3⟩ := Formalism.MainNotions.BridgeLemma₃.lbRepOfHC_proved (k0 + 1) r L.z' L.u' L.Wq L.π' L.hz'.1 L.hz'.2 L.hπ'
  have hN : Formalism.FourierDecayAlt.B.IsHaarOn (Nset (k0 + 1) r) L.μN :=
    Formalism.MainNotions.BridgeLemma₃.lbHaarUp_proved.2 _ _ _ (Formalism.MainNotions.BridgeCSB.haarLieN (k0 + 1) r L.κN hκ0 hκ1)
  exact ⟨{ z := L.z, z' := L.z', π := L.π, π' := L.π', μG := μG, μW := L.μW, μN := L.μN, μW' := L.μW', μsec := μsec
           χ := χ, k_pos := by omega, z_mem := L.hz.1, z'_mem := L.hz'.1, T_pos := L.hz.2, T'_pos := L.hz'.2
           π_rep := p1, π'_rep := q1, π_unitary := p2, π'_unitary := q2, π_cont := p3, π'_cont := q3, haarG := hG
           haarW := Formalism.MainNotions.BridgeLemma₃.lbHaarUp_proved.1 _ _ _ _ L.hz.1 L.hz.2 L.hμW.1, haarN := hN
           haarW' := Formalism.MainNotions.BridgeLemma₃.lbHaarUp_proved.1 _ _ _ _ L.hz'.1 L.hz'.2 L.hμW'.1
           sec := hsec, χ_smooth := hχ1, χ_supp := hχ2, χ_int := hχ3 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Formalism.MainNotions.BigCellDensity
