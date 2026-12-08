-- Prove2me | solution 3 for GlobalTheory.DedekindCodimG.rank_quot_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:46:06.634876+00:00
-- url     : https://prove2.me/submissions/04f0f1aa-7406-4238-bf86-ec1e879157af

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
