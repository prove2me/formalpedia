-- Prove2me | solution 1 for GlobalTheory.DefiniteMult.exists_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:35:50.964469+00:00
-- url     : https://prove2.me/submissions/628d50e1-255b-4047-ad85-0734fce9eb8b

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicitySpaceDefiniteContinuousInvariantEqui
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_c7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorProductDefiniteUnitaryLocalModelsIrreducib
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.DefLift GlobalTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteMult
namespace GlobalTheory.DefiniteMult
theorem _root_.solution {G H W : Type} [Group G] [Group H] [AddCommGroup W] [Module ℂ W] (p : G →* H)
    (ρ : G →* Module.End ℂ W) (Ψ : G → W) (hU : ∀ a ∈ p.ker, ∀ h, Ψ (h * a) = ρ a⁻¹ (Ψ h)) :
    ∃ f : p.range → W, ∀ h, f (p.rangeRestrict h) = ρ h (Ψ h) := by
  refine ⟨fun q => ρ q.2.choose (Ψ q.2.choose), fun h => ?_⟩
  have ha : h⁻¹ * (p.rangeRestrict h).2.choose ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, (p.rangeRestrict h).2.choose_spec]
    exact inv_mul_cancel _
  have := hU _ ha h
  rw [mul_inv_cancel_left] at this
  beta_reduce
  rw [this, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv, mul_inv_cancel_left]
end GlobalTheory.DefiniteMult
