-- Prove2me | Definitions.hex_01.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosurePiOfEtale
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosurePiOfEtale
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T04:42:32.820732+00:00
-- url     : https://prove2.me/theorems/01124584-8515-56b2-a9da-cd7ad932772b
-- title:
--   Etale Integral Closure Pi Of Etale
-- statement:
--   Definitions and structural lemmas for Etale Integral Closure Pi Of Etale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegralClosurePiOfEtale.lean

import Mathlib
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosureOfIsArtinianRing
import Theorems.hex_ed.hex_e5.Thm_GlobalTheory_PurityProd_isIntegral_of_forall_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
namespace GlobalTheory.PiClosure
noncomputable def integralClosurePiEquiv (R : Type) [CommRing R] (ι : Type) [Finite ι]
    (E : ι → Type) [∀ i, CommRing (E i)] [∀ i, Algebra R (E i)] :
    integralClosure R (∀ i, E i) ≃ₐ[R] ∀ i, integralClosure R (E i) :=
  AlgEquiv.ofBijective
    (AlgHom.pi fun i =>
      ((Pi.evalAlgHom R E i).comp (integralClosure R (∀ i, E i)).val).codRestrict
        (integralClosure R (E i)) fun x => x.2.map (Pi.evalAlgHom R E i))
    (by
      constructor
      · intro x y hxy
        apply Subtype.ext
        funext i
        exact congrArg Subtype.val (congrFun hxy i)
      · intro l
        refine ⟨⟨fun i => (l i).1,
          GlobalTheory.PurityProd.isIntegral_of_forall_apply (fun i => (l i).1) fun i => (l i).2⟩, ?_⟩
        funext i
        rfl)
end GlobalTheory.PiClosure


