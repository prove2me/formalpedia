-- Prove2me | solution 1 for GlobalTheory.RingChain.TwistProj.projective_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:08:45.134621+00:00
-- url     : https://prove2.me/submissions/df8753ae-cd79-4dec-bb56-7c889a81cf9d

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_f5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLiftOfReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.TwistProj
namespace GlobalTheory.RingChain.TwistProj
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (s : R →+* S) (P : Type) [AddCommGroup P] [Module R P]
    [Module.Projective R P] : Module.Projective S ((ModuleCat.extendScalars s).obj (ModuleCat.of R P)) := by
  letI := s.toAlgebra
  exact (inferInstance : Module.Projective S (S ⊗[R] P))
end GlobalTheory.RingChain.TwistProj
