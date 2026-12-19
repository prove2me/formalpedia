-- Prove2me | solution 1 for GlobalTheory.Ord2.GwFin.repG_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T17:13:41.974714+00:00
-- url     : https://prove2.me/submissions/e235085b-e070-4615-bbd6-efd7f65d9fa3

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCochainsGlueGlobal
import Definitions.hex_0d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepRankTwoTateDualMatrixMemCoefRingOfNorma
import Definitions.hex_e3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepRankTwoTateDualEqOneOfMemKerUnramifiedQ
import Definitions.hex_e6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousGaloisRepRankTwoTateDualOfOrdinaryNorm
import Definitions.hex_00.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualCocyclesModPrimePowUnramifiedOutsideSBou
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GwFin
open GlobalTheory.Ord2.TwistTriv
variable {l : ℕ} [Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.Ord2.GwFin
theorem _root_.solution (c : Coef l) (n : ℕ) (V : R2 Ω l) (hD : ∀ s i j, mat V s i j ∈ c.O) (s : G ℚ Ω)
    (m : Fin 2 → Red c n) : repG c n V hD s m = act c n (Vo c V hD s) m := rfl
end GlobalTheory.Ord2.GwFin
