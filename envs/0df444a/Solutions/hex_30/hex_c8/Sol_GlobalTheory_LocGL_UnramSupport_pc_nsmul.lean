-- Prove2me | solution 1 for GlobalTheory.LocGL.UnramSupport.pc_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:26:12.840503+00:00
-- url     : https://prove2.me/submissions/35edb1a5-44ea-4ccd-bcff-656c30889c80

import Mathlib
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthFilterFinRange
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelCasselmanHolds
import Definitions.hex_cc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShuffleCountLinearIndependentClasses
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.UnramSupport
open MvPolynomial ValuativeRel GlobalTheory.LocGL.SupportRing GlobalTheory.SmGL.MultiIrr GlobalTheory.JHMult GlobalTheory.SmGL.Segment
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.LocGL.UnramSupport
theorem _root_.solution {Ψ : GrothGL k ≃+ MvPolynomial (Segment k) ℤ} (t : Multiset (IrrGL k)) (a : ℕ) :
    pc Ψ (a • t) = pc Ψ t ^ a := by
  unfold pc
  rw [Multiset.map_nsmul, Multiset.prod_nsmul]
end GlobalTheory.LocGL.UnramSupport
