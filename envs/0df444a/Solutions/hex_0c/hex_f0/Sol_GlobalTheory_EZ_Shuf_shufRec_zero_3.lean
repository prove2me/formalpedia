-- Prove2me | solution 3 for GlobalTheory.EZ.Shuf.shufRec_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:40:52.030272+00:00
-- url     : https://prove2.me/submissions/9e5dd6bb-b14c-48de-acf1-649eb33bb4ca

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeContractingHomotopy
import Definitions.hex_37.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBisimplicialShuffleOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Shuf
theorem solution (cone : ∀ a b n : ℕ, (bo a b ⟶ bo n n) →+ (bo a b ⟶ bo (n + 1) (n + 1))) (a b : ℕ) :
    shufRec cone 0 a b = idO a b 0 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold shufRec; try unfold cone; try unfold idO; first | rfl | simp_all | ring | omega | grind | aesop)
