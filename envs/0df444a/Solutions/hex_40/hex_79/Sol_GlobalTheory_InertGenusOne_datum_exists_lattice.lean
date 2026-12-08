-- Prove2me | solution 1 for GlobalTheory.InertGenusOne.datum_exists_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:08:25.465369+00:00
-- url     : https://prove2.me/submissions/b9107c69-5261-4e00-9914-e5fe75334939

import Mathlib
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_f8.hex_ff.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CM4
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_c6.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_CurveIdealPrimeReduction
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_2d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingEquivTranscendental
import Theorems.hex_27.hex_77.Thm_GlobalTheory_InertGenusOne_datum_exists_coprime
import Theorems.hex_8c.hex_93.Thm_Formalism_L2_KerInert_curve_ideal_prime
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertGenusOne
open Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend NumberField Formalism.BasicNotions
namespace GlobalTheory.InertGenusOne
theorem _root_.solution : Formalism.L2.Th1.CM.CM2 → Formalism.L2.Th1.CM.CM3 → Formalism.L2.Th1.CM.CM4 →
    Formalism.L2.KerInert.GenusOneModelExistsLattice := by
  intro hGood hHt _ D cc δ hcurve hδ12 p _ h5 hIn lam
  obtain ⟨cc', δ', hc', hd', hcop, hlat⟩ := Formalism.L2.KerInert.curve_ideal_prime D cc δ hcurve hδ12 p hIn
  obtain ⟨g, hgl, hAt, hM, hLT⟩ := datum_exists_coprime hGood hHt D cc' δ' hc' hd' p hcop h5 hIn lam
  exact ⟨cc', δ', g, hc', hd', hlat.symm, hgl, hAt, hM, hLT⟩
end GlobalTheory.InertGenusOne
