-- Prove2me | solution 1 for Formalism.MainNotions.BigCellDensity.inPair_act_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:12:05.13631+00:00
-- url     : https://prove2.me/submissions/9258047f-c79f-45df-93a2-b1b944531b19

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
import Theorems.hex_3d.hex_22.Thm_Formalism_MainNotions_BigCellDensity_det_unit_of_UH
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup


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
theorem _root_.solution {k0 r : ℕ} (L : LocBessel (k0 + 1) r)
    {g a : Matrix (Fin (2 * r + (k0 + 1) + 1)) (Fin (2 * r + (k0 + 1) + 1)) ℂ} (ha : a ∈ RStab (k0 + 1) r g)
    (x : PairSp (k0 + 1) r) : InPair L (stabAct g a x) ↔ InPair L x := by
  have hN := Formalism.QuantumDeterminants.nSubgroup (k0 + 1) r
  have hainv : a⁻¹ ∈ Nset (k0 + 1) r := hN.2.2 a ha.1
  have hbinv : (g⁻¹ * a * g)⁻¹ ∈ Nset (k0 + 1) r := hN.2.2 _ ha.2
  have hda := det_unit_of_UH ha.1.1
  have hdb := det_unit_of_UH ha.2.1
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, h3, ?_⟩
    · have := hN.2.1 _ hainv _ h2
      have e : a⁻¹ * (a * Matrix.of x.1.2) = Matrix.of x.1.2 := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul a hda, Matrix.one_mul]
      rw [← e]
      exact this
    · have := hN.2.1 _ hbinv _ h4
      have e : (g⁻¹ * a * g)⁻¹ * (g⁻¹ * a * g * Matrix.of x.2.2) = Matrix.of x.2.2 := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdb, Matrix.one_mul]
      rw [← e]
      exact this
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, hN.2.1 _ ha.1 _ h2, h3, hN.2.1 _ ha.2 _ h4⟩
end Formalism.MainNotions.BigCellDensity
