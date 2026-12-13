-- Prove2me | solution 2 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.piRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:35.208151+00:00
-- url     : https://prove2.me/submissions/c52ef7e9-c889-448e-884a-029ecbe3ff86

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_1e.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_TopLeCopiesSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
variable {k G V N : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup N] [Module k N]
theorem solution (ρ : Representation k G V) (ι : Type) (g : G) (F : ι → V) (i : ι) :
    piRep ρ ι g F i = ρ g (F i) := by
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
  | (try unfold piRep; first | rfl | simp_all | ring | omega | grind | aesop)
