-- Prove2me | solution 2 for Formalism.L2.Host.restr_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:21.120584+00:00
-- url     : https://prove2.me/submissions/927b0b54-4c21-4e91-9a82-58a7c864a2f0

import Mathlib
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_03.hex_14.Def_Formalism_FrobeniusOrbits_HostDiffSupport
import Definitions.hex_d2.hex_38.Def_Formalism_LocalToGlobal_UnitaryNorms_RealCyclotomicTwoPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField NumberField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
theorem solution (L : Fld) (s : Qb ≃ₐ[ℚ] Qb) (x : L) : restr L s x = s x := by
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
  | (try unfold restr; first | rfl | simp_all | ring | omega | grind | aesop)
