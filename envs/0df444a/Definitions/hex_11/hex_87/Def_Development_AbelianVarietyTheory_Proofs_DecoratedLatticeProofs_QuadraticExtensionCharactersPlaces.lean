-- Prove2me | Definitions.hex_11.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuadraticExtensionCharactersPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuadraticExtensionCharactersPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:00:34.768945+00:00
-- url     : https://prove2.me/theorems/11871821-cbb3-5796-974d-68ab8a5464dd
-- title:
--   Quadratic Extension Characters Places
-- statement:
--   Definitions and structural lemmas for Quadratic Extension Characters Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuadraticExtensionCharactersPlaces.lean

import Mathlib
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RescOne
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_92.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentSubMulComplementEqComplement
import Definitions.hex_ae.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixSupportedAtPlaceOfIsHalfSplitPoint
import Definitions.hex_e9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationTwoVariableModelAndLineExte
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_a6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationEqOnVacuaOfEqOneStatement
import Definitions.hex_72.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricTestFunctionIntegralAdelicReductionStatement
import Definitions.hex_1f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceFrameMovedBackIsLatticeBasisStatement
import Definitions.hex_85.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralFrameMatrixIffMemSplitHalfHomLatticeStatement
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ListConvolutionDistinctPlacesSupportedAndComposiStatement
import Definitions.hex_d5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseEqOfSameIdempotentPrimeStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_7e.hex_11.Thm_Formalism_FourierDecayAlt_P_A5x7_datum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_b5.hex_08.Thm_Formalism_G0_TopsWeightFunctionBounds_comb
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_21.hex_13.Thm_Formalism_L2_SG_Pf_RedConj0Pf_comb
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_3d.hex_8f.Thm_PI_PinHostLoc_UnitaryGroupMassFormula_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.AdForm ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.QVec
open GlobalTheory.LocMod.StepVec
open Formalism.L2.DIV (kP resS)
variable {D : D7} {S T : HSp D}
def datum (e : AE D) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D))
    (om : (∀ w : Formalism.L2.DIV.Pl D.host.E, Matrix (Fin T.rank) (Fin S.rank) (kP w)) → ℂ) : WO S T → ℂ :=
  fun x => if IsHalf e x ∧ IsIntM (frMapO S T βS βT x) then om (fun w => redM w (frMapO S T βS βT x)) else 0
section One
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
end One
def Puts (ψ : AddChar (AF D.host.F) ℂ) (A : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)) (e : AE D) (βS : GL (Fin S.rank) (EAf D))
    (βT : GL (Fin T.rank) (EAf D)) (P : Finset (Formalism.L2.DIV.Pl D.host.E)) (w : Formalism.L2.DIV.Pl D.host.E)
    (loc : Matrix (Fin T.rank) (Fin S.rank) (kP w) → ℂ) (c : WO S T →₀ ℂ) : Prop :=
  ∀ W : (∀ w : Formalism.L2.DIV.Pl D.host.E, Matrix (Fin T.rank) (Fin S.rank) (kP w)) → ℂ,
    (∀ y y', (∀ w' ∈ P.erase w, y w' = y' w') → W y = W y') →
    A (datum e βS βT fun y => loc (y w) * W y) = comb ψ S T c (A (datum e βS βT W))
section Two
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
end Two
def locQ {κ : Type} [CommRing κ] {a b : ℕ} (r : ℕ) (ξ : κˣ →* ℂˣ) (y : Matrix (Fin b) (Fin a) κ) : ℂ :=
  if H : LowZero r y ∧ IsUnit (topL r y).det then ((ξ H.2.unit : ℂˣ) : ℂ) else 0
end GlobalTheory.QVec
end


