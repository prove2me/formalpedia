-- Prove2me | solution 1 for Formalism.L2.Th1.D.complex_multiplication_field_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:56:30.289764+00:00
-- url     : https://prove2.me/submissions/356bbe28-8522-47a1-8293-ddac7ace7b90

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_d3.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementF
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_56.hex_74.Thm_Formalism_InvariantFactorPaths_G7_Top_lawExists
import Theorems.hex_3b.hex_9f.Thm_Formalism_L2_Th1_D_kurFrob
import Theorems.hex_0e.hex_6e.Thm_Formalism_L2_Th1_D_kurRoots
import Theorems.hex_12.hex_2a.Thm_Formalism_L2_Th1_D_trDualExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension cW wpNum wpDen uSer)
namespace Formalism.L2.Th1.D
theorem _root_.solution : FieldDataCM := by
  intro l _ h5
  obtain ⟨σ, hσ, -⟩ := kurFrob l (by omega)
  refine ⟨σ, hσ, (Formalism.InvariantFactorPaths.G7.Top.lawExists (MaximalUnramifiedExtension l) l hσ.1 hσ.2.2.1).1, ?_⟩
  intro d _ hd
  have hl2 := hσ.1.two_le
  have hd0 : d ≠ 0 := NeZero.ne d
  have h1 : 1 < l ^ d := Nat.one_lt_pow hd0 hσ.1.one_lt
  obtain ⟨ζ, hζ⟩ := kurRoots l (l ^ d - 1) (by omega) (fun hdv => by
    have h2 : l ∣ l ^ d := dvd_pow_self l hd0
    have h3 : l ∣ 1 := by
      have := (Nat.dvd_sub h2 hdv)
      rwa [Nat.sub_sub_self h1.le] at this
    exact hσ.1.one_lt.ne' (Nat.dvd_one.1 h3))
  obtain ⟨om, oms, h1, h2⟩ := trDualExists (MaximalUnramifiedExtension l) l d σ hσ hd ζ hζ
  exact ⟨ζ, om, oms, hζ, h1, h2⟩
end Formalism.L2.Th1.D
