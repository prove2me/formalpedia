-- Prove2me | solution 1 for GlobalTheory.KZ.HeckeGal.B_inv_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T15:48:50.016918+00:00
-- url     : https://prove2.me/submissions/d3906969-4984-4a1c-84b9-b07ac8f33c26

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_ec.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSetStatement
import Definitions.hex_e2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiamondMatrixGamma1Gamma0OfCoprimeStatement
import Definitions.hex_76.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalAlgClosureRatPrimitiveRootEqPowStatement
import Definitions.hex_ad.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumActUpperTriangularHeckeReindexCoprimeUnitStatement
import Definitions.hex_bf.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBActDiagNatOneCommStatement
import Definitions.hex_8e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionUpperTriangularHeckeReindexOnBStatement
import Definitions.hex_6c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBActCommGamma0CapGamma0LevelShimuraReciprocitStatement
import Definitions.hex_f4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommGaloisActionModularTower
import Theorems.hex_2a.hex_ea.Thm_GlobalTheory_KZ_HeckeGal_B_inv
import Theorems.hex_78.hex_c8.Thm_GlobalTheory_KZ_HeckeGal_trSL_mem_Gam
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.HeckeGal
namespace GlobalTheory.KZ.HeckeGal
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (N l w : ℕ) [Fact l.Prime]
    (b : X.Fn l) (hb : b ∈ X.B N l w) (t : ℤ) : X.act l !![1, t; 0, 1] b = b :=
  B_inv X N l w b hb (trSL t) (trSL_mem_Gam N l t)
end GlobalTheory.KZ.HeckeGal
