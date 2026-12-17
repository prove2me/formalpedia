-- Prove2me | solution 1 for GlobalTheory.TopVal.Scalar.ext_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:10:18.857349+00:00
-- url     : https://prove2.me/submissions/46fd0885-3ecc-43f5-9e2e-64638973d430

import Mathlib
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSingle
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_b9.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCoefficientVectorReadingRealRepresentation
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefDualPair
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_f7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchurScalarLemma
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a4.hex_d9.Thm_GlobalTheory_CoefSpace_bcVV_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopVal GlobalTheory.TopVal.Scalar
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms Matrix GlobalTheory.CoefSpace
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.TopVal.Scalar
theorem _root_.solution {K W : Type} [Field K] [AddCommGroup W] [Module ℂ W] (σ : K →+* ℂ) (lam : ι → DomWeight n)
    {f g : VV ℂ lam →ₗ[ℂ] W} (h : ∀ w, f (bcVV σ lam w) = g (bcVV σ lam w)) : f = g :=
  LinearMap.ext_on_range (bcVV_span σ lam) fun _ => h _
end GlobalTheory.TopVal.Scalar
