-- Prove2me | solution 3 for GlobalTheory.UnitLemma.valsAt_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:48:32.176113+00:00
-- url     : https://prove2.me/submissions/a7d705e3-d80b-4d65-8174-4c208354dab7

import Mathlib
import Definitions.hex_d2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValsAtApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnitLemma
theorem solution {G : Type} [Group G] {ι : Type} (w : ι → G →* Multiplicative ℤ) {r : ℕ}
    (e : Fin r → ι) (x : G) (j : Fin r) :
    Multiplicative.toAdd (valsAt w e x) j = Multiplicative.toAdd (w (e j) x) := by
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
  | (try unfold Multiplicative.toAdd; try unfold valsAt; first | rfl | simp_all | ring | omega | grind | aesop)
