-- Prove2me | solution 2 for GlobalTheory.CotUniv.sqProj_comp_sqIncl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:31.108484+00:00
-- url     : https://prove2.me/submissions/140f62fd-5a84-4190-a9f9-a7f3084daeff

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
