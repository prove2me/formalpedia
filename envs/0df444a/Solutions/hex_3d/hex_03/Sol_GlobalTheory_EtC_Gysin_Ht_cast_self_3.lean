-- Prove2me | solution 3 for GlobalTheory.EtC.Gysin.Ht.cast_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:26:15.474959+00:00
-- url     : https://prove2.me/submissions/a118cb90-1458-4f7e-9370-cf4fba8ecae5

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
import Definitions.hex_fd.hex_51.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PushWithIsTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Gysin
open GlobalTheory.EtC
variable {q : ℕ}
theorem solution {E : Spc} {n i : ℤ} (hn : n = n) (hi : i = i) (x : Ht q E n i) : x.cast hn hi = x := by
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
  | (try unfold x.cast; first | rfl | simp_all | ring | omega | grind | aesop)
