-- Prove2me | solution 1 for GlobalTheory.PerfdLat.FirstLattice.isSMulRegular_of_isReflexive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:03.779639+00:00
-- url     : https://prove2.me/submissions/5c0a3847-c511-4f1a-8421-7304c184c1f6

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_bd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjectionStatement
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfIsReflexive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.FirstLattice
namespace GlobalTheory.PerfdLat.FirstLattice
theorem _root_.solution {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.IsReflexive R M]
    {a : R} (ha : IsSMulRegular R a) : IsSMulRegular M a := by
  intro x y h
  refine (Module.bijective_dual_eval R M).1 (LinearMap.ext fun f => ha ?_)
  have h' : f (a • x) = f (a • y) := congrArg f h
  rw [map_smul, map_smul] at h'
  exact h'
end GlobalTheory.PerfdLat.FirstLattice
