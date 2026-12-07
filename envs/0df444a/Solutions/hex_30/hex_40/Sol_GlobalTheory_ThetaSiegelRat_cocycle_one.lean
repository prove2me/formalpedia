-- Prove2me | solution 1 for GlobalTheory.ThetaSiegelRat.cocycle_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:25:35.154351+00:00
-- url     : https://prove2.me/submissions/7bf6b1f6-18fe-4712-b72d-6f1e456878b0

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_d4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDiagonalIntegralRationalHeisenbergStatement
import Definitions.hex_e1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicModuleNormRationalUnitEqOneStatement
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumDoubledWeilFixedDiagonalStabilizer
import Theorems.hex_41.hex_40.Thm_GlobalTheory_ThetaSiegelRat_psi_half_rat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaSiegelRat
namespace GlobalTheory.ThetaSiegelRat
theorem _root_.solution {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) {κ : Type} [Fintype κ]
    (v1 v2 z1 z2 : κ → F) :
    ψ (⅟(2 : AF F) * (Sum.elim (fun i => algebraMap F (AF F) (v1 i)) (fun i => algebraMap F (AF F) (v1 i)) ⬝ᵥ
        Sum.elim (fun i => algebraMap F (AF F) (z2 i)) 0 -
      Sum.elim (fun i => algebraMap F (AF F) (z1 i)) 0 ⬝ᵥ
        Sum.elim (fun i => algebraMap F (AF F) (v2 i)) (-fun i => algebraMap F (AF F) (v2 i)))) = 1 := by
  rw [sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, dotProduct_zero, zero_dotProduct,
    add_zero, add_zero]
  exact psi_half_rat ψ hψ v1 v2 z1 z2
end GlobalTheory.ThetaSiegelRat
