-- Prove2me | solution 2 for GlobalTheory.MonoHom.pform_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:46.024658+00:00
-- url     : https://prove2.me/submissions/54a7a661-670a-448c-8261-d44d6e33f26a

import Mathlib
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermIdeal
import Definitions.hex_d6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonoHom
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ConeMono
noncomputable section
open GlobalTheory GlobalTheory.MonoHom
variable {X : Type} [AddCommGroup X] {K : Type} [Field K]
theorem solution {ι : Type} (e : Module.Basis ι ℤ X) (i j : ι) (x y : X) :
    pform e i j x y = e.coord i x * e.coord j y := by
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
  | (try unfold pform; try unfold e.coord; first | rfl | simp_all | ring | omega | grind | aesop)
