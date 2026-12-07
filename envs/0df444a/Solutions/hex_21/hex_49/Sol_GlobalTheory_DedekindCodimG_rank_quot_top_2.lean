-- Prove2me | solution 2 for GlobalTheory.DedekindCodimG.rank_quot_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:56:06.20887+00:00
-- url     : https://prove2.me/submissions/5a39c76d-f77e-46c2-959c-5f10031e66e8

import Mathlib
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.DedekindCodimG
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]
theorem solution : Module.rank k (A ⧸ (⊤ : Ideal A)) = 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
