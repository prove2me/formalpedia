-- Prove2me | solution 1 for GlobalTheory.T.isHermitianNondegenerate_neg_traceZero_smul_inv_skewHermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:53:29.221361+00:00
-- url     : https://prove2.me/submissions/330b5bfe-bd99-42ce-812e-7adf949bb33a

import Mathlib
import Definitions.hex_12.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianNondegenerateNegTraceZeroSmulInvSkewH
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_af.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermitianNondegenerateNegTraceZeroSmulInvSkewHStatement
import Theorems.hex_f9.hex_dd.Thm_GlobalTheory_skew_dual_isHermND


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : ℕ)
    (J : Matrix (Fin d) (Fin d) E), (∀ i j, σ (J j i) = -J i j) → IsUnit J.det → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ →
    IsHermND σ (-ξ₀ • J⁻¹) := by
  first | exact @GlobalTheory.skew_dual_isHermND | exact GlobalTheory.skew_dual_isHermND | (intros; apply GlobalTheory.skew_dual_isHermND <;> assumption)
end _root_.GlobalTheory.T
