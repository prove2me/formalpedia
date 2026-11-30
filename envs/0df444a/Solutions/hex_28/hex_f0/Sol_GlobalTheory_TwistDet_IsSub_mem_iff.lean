-- Prove2me | solution 1 for GlobalTheory.TwistDet.IsSub.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:49:35.544947+00:00
-- url     : https://prove2.me/submissions/5e3dc567-751c-459d-a71d-273646775647

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Theorems.hex_6b.hex_3a.Thm_GlobalTheory_TwistDet_over_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.AntiRamConj
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.TwistDet
namespace IsSub
theorem _root_.solution {ι : Type} {P : ι → PlE D.host} {J : Finset ι} {Q : Finset (PlE D.host)} (h : IsSub P J Q)
    (hP : ∀ q q', Over (P q) (P q') → q = q') (q : ι) : P q ∈ Q ↔ q ∈ J := by
  rw [h]
  exact ⟨fun ⟨q', hq', ho⟩ => hP _ _ ho ▸ hq', fun hq => ⟨q, hq, over_refl _⟩⟩
end IsSub
end GlobalTheory.TwistDet
