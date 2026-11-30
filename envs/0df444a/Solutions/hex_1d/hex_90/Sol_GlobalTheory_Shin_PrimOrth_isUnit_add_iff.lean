-- Prove2me | solution 1 for GlobalTheory.Shin.PrimOrth.isUnit_add_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:39:37.692124+00:00
-- url     : https://prove2.me/submissions/1ce9dc34-bb4c-4827-b358-51ecb331c1b2

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Shin_PrimOrth_mapsTo_headSub
import Theorems.hex_bc.hex_fc.Thm_GlobalTheory_Shin_PrimOrth_neg_mem_nilRad
import Theorems.hex_60.hex_3b.Thm_GlobalTheory_Shin_PrimOrth_injective_add
import Theorems.hex_26.hex_41.Thm_GlobalTheory_Shin_PrimOrth_isUnit_iff_injective
import Theorems.hex_68.hex_29.Thm_GlobalTheory_Shin_PrimOrth_inParM_add_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.PrimOrth
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.PrimOrth
theorem _root_.solution {a n : ℕ} (M H : Matrix (Fin n) (Fin n) F)
    (hH : Matrix.toLin' H ∈ nilRad (headSub a n)) (hM : InParM a M) : IsUnit (M + H) ↔ IsUnit M := by
  rw [isUnit_iff_injective, isUnit_iff_injective, map_add]
  constructor
  · intro h
    have hM' : InParM a (M + H) := (inParM_add_iff M H hH).2 hM
    have := injective_add (headSub a n) (Matrix.toLin' M + Matrix.toLin' H) (-Matrix.toLin' H)
      (by rw [← map_add]; exact mapsTo_headSub _ hM') (neg_mem_nilRad hH) h
    simpa using this
  · intro h
    exact injective_add (headSub a n) _ _ (mapsTo_headSub M hM) hH h
end GlobalTheory.Shin.PrimOrth
