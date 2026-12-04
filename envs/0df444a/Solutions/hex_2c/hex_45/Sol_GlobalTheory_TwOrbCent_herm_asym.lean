-- Prove2me | solution 1 for GlobalTheory.TwOrbCent.herm_asym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T19:07:11.43528+00:00
-- url     : https://prove2.me/submissions/7b30d8bd-fb16-4b44-892c-6504a83f25db

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_7f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesqAsym
import Definitions.hex_7a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEqMapNormOneTorus
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ab.hex_d6.Thm_P2M_GlobalTheory_SesqAsym_trace___18028ab669bb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.TwOrbCent
open GlobalTheory.UnitLemma
variable {K : UQ} (B : InvAlg K)
namespace GlobalTheory.TwOrbCent
theorem _root_.solution (β : B.Aˣ) (ε : B.A) (hβ : B.σ (β : B.A) = β * (ε * B.g)) (y z : B.A) :
    K.c (B.herm β z y) = B.herm β (ε * B.g * y) z := by
  rw [InvAlg.herm, InvAlg.herm, ← GlobalTheory.SesqAsym.trace_σ, map_mul B.σ, map_mul B.σ, B.σ_σ, hβ]
  congr 1
  ring
end GlobalTheory.TwOrbCent
