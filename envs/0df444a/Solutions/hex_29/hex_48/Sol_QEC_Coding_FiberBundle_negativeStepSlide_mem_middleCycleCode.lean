-- Prove2me | solution 1 for QEC.Coding.FiberBundle.negativeStepSlide_mem_middleCycleCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T08:04:14.669573+00:00
-- url     : https://prove2.me/submissions/50c0fa62-fd86-4a82-b5d2-5e51c1d02fd0

import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_6e.hex_cf.Def_QEC_Coding_FiberBundle_TwistGraph
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u
namespace QEC.Coding.FiberBundle
theorem _root_.solution
    {r typeCount ell : Nat}
    [NeZero typeCount] [NeZero ell] [NeZero (ell - 1)]
    (baseSample : RandomBase.Sample r)
    (twistSample : RandomTwist.Sample r typeCount ell)
    (z : Word (ZMod 2)
      (QubitIndex (Fin (3 * r)) (Fin (4 * r))
        (ZMod (ell * ell)) (ZMod (ell * ell))))
    (h : Word (ZMod 2)
      (Fin (4 * r) × ZMod (ell * ell)))
    (hz :
      z ∈ (chainComplex
        (RandomTwist.fiberBundleData baseSample twistSample)
        ).middleCycleCode.carrier) :
    negativeStepSlide baseSample twistSample z h ∈
      (chainComplex
        (RandomTwist.fiberBundleData baseSample twistSample)
        ).middleCycleCode.carrier := by
  let D := RandomTwist.fiberBundleData baseSample twistSample
  rw [(chainComplex D).mem_middleCycleCode_iff]
  rw [negativeStepSlide, map_add]
  have hzZero := ((chainComplex D).mem_middleCycleCode_iff z).1 hz
  rw [hzZero, zero_add]
  have hsquare := congrArg
    (fun f : Word (ZMod 2)
        (C2Index (Fin (4 * r)) (ZMod (ell * ell))) →ₗ[ZMod 2]
        Word (ZMod 2)
          (C0Index (Fin (3 * r)) (ZMod (ell * ell))) =>
      f (negativeStepSlideTwoChain (ell * ell) h))
    (boundary_squared D)
  exact hsquare
end QEC.Coding.FiberBundle
