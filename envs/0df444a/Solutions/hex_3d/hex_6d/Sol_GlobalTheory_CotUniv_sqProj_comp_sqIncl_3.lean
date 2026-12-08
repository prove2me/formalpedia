-- Prove2me | solution 3 for GlobalTheory.CotUniv.sqProj_comp_sqIncl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:49:23.114119+00:00
-- url     : https://prove2.me/submissions/489a050f-7e4b-44f5-857f-5887d8bbfabf

import Mathlib
import Definitions.hex_06.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FstHomCompSqzOfLeibniz
import Definitions.hex_a7.hex_d6.Def_ReciprocityTheory_DualLattices_EvCotStatement
import Definitions.hex_bc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_UniversalDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct IsLocalRing Matrix ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2
open GlobalTheory GlobalTheory.CotUniv
variable {R₀ : Type} [CommRing R₀] (O : LAlg R₀)
  (M : Type) [AddCommGroup M] [Module (O : Type) M]
variable {O M}
variable (O M)
theorem solution : (sqProj O M).comp (sqIncl O M) = LHom.id O := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sqProj; try unfold comp; try unfold sqIncl; first | rfl | ring | abel | norm_num | simp_all | grind)
