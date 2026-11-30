-- Prove2me | solution 1 for GlobalTheory.VacUnique.infRat_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:07:36.697716+00:00
-- url     : https://prove2.me/submissions/1096ccee-dde7-43f0-a64c-a63d6f6166d4

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_4d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDualStatement
import Definitions.hex_b5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SpanRealProjectionRationalPointsEqTop
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_b3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPointStatement
import Definitions.hex_f2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefiniteStatement
import Definitions.hex_d6.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SymplecticAdelicFormBiadditiveAlternatingRationaStatement
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLatticeStatement
import Definitions.hex_c6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotLinearIndependentStatement
import Definitions.hex_14.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalPointsFinitePartSelfDualLatticeIffStatement
import Definitions.hex_de.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinatesStatement
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Theorems.hex_2e.hex_42.Thm_GlobalTheory_CMTypePlaces_places_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
noncomputable section
open GlobalTheory GlobalTheory.VacUnique
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.VacUnique
theorem _root_.solution (S T : HSp D) : Function.Injective (infRat S T) := by
  intro x y e
  obtain ⟨τ⟩ : Nonempty D.what₂.Tau := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace D.host.F) := inferInstance
    exact ⟨((GlobalTheory.CMTypePlaces.places_bijective D).2 w).choose⟩
  funext i j
  exact (tauE D τ).injective (congrFun (congrFun (congrFun e τ) i) j)
end GlobalTheory.VacUnique
