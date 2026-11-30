-- Prove2me | solution 1 for GlobalTheory.T.closure_finite_over_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:54:22.837613+00:00
-- url     : https://prove2.me/submissions/f9871dab-7668-4047-903b-a9d80bdc29fb

import Mathlib
import Definitions.hex_18.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaLogNorms
import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_00.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteOverBase
import Theorems.hex_aa.hex_02.Thm_GlobalTheory_ClosureFinite_closure_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [Algebra A R], Function.Injective (algebraMap A R) →
    ∀ (D : Type) [CommRing D] [Algebra (GlobalTheory.LocAcyc.GenFib A R) D]
    [Module.Finite (GlobalTheory.LocAcyc.GenFib A R) D] [Algebra.Etale (GlobalTheory.LocAcyc.GenFib A R) D],
    letI := GlobalTheory.KeyOriginNoeth.closureAlg A R D
    Module.Finite R (GlobalTheory.KeyOriginNoeth.closure A R D) := by
  first | (exact @GlobalTheory.ClosureFinite.closure_finite) | (exact GlobalTheory.ClosureFinite.closure_finite) | (intros; apply GlobalTheory.ClosureFinite.closure_finite  <;> assumption)
end _root_.GlobalTheory.T
