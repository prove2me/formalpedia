-- Prove2me | solution 1 for GlobalTheory.Mem.TopSchur.alg_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:09:56.713035+00:00
-- url     : https://prove2.me/submissions/1506208b-bf8a-4fdc-bf9b-b9e97693ac55

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_bc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldingSchurOrthogonalityDefiniteCoefficientsStatement
import Definitions.hex_2a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RieszVectorsPureTensorsInnerEqProdStatement
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankCoefficientSpaceEqProdRealModelsStatement
import Definitions.hex_d4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurOrthogonalityDimPairingEqInner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TopSchur
namespace GlobalTheory.Mem.TopSchur
theorem _root_.solution {d I p q x : ℂ} (hd : d ≠ 0) (hI : d * I = q * x) (hq : q = p) : I = x / d * p := by
  subst hq
  field_simp
  linear_combination hI
end GlobalTheory.Mem.TopSchur
