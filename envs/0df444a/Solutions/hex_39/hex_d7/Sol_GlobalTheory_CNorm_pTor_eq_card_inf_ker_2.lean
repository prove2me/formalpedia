-- Prove2me | solution 2 for GlobalTheory.CNorm.pTor_eq_card_inf_ker
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:52:09.495483+00:00
-- url     : https://prove2.me/submissions/05fc5e8c-83e6-42ac-a17c-2af7976e4166

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_e3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowIndexTorsionKerRangeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm
theorem solution (p : ℕ) {G : Type} [CommGroup G] (U : Subgroup G) :
    pTor p U = Nat.card (U ⊓ (powMonoidHom p : G →* G).ker : Subgroup G) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
