-- Prove2me | solution 1 for GlobalTheory.KeyGeneric.degProd_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:57:13.675888+00:00
-- url     : https://prove2.me/submissions/eeb6009d-8dfc-4c96-8dea-6a5479a05c50

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversally
import Definitions.hex_35.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LinearMapCompEqOnSmulOfEq
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfVia
import Definitions.hex_1e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAlgClosedTransversal
import Definitions.hex_b5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantEqOfIndependentGenericTuples

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyGeneric
namespace GlobalTheory.KeyGeneric
theorem _root_.solution {g n l l' : ℕ} {al : ℕ → Matrix (Fin 4) (Fin 4) ℤ} (h : admitted g n l l' al) :
    degProd g n l l' ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
  have hj' : j * n ≤ g * n := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  obtain ⟨-, h₁, h₂, -⟩ := h
  exact mul_ne_zero (by omega) (by omega)
end GlobalTheory.KeyGeneric
