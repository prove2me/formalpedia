-- Prove2me | solution 3 for Formalism.L2.G.Model.TS.tsact_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:58:54.377286+00:00
-- url     : https://prove2.me/submissions/b8e32a8f-18b7-4811-b782-17d6daebde64

import Definitions.hex_6c.hex_60.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FockPairingHighestWeight
import Definitions.hex_c9.hex_89.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_FockPairingRowAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility
variable {σ R : Type*} [CommRing R]
theorem solution (g : MvPolynomial σ R) : fockR (0 : MvPolynomial σ R) g = 0 := by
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
  | (try unfold MvPolynomial; first | rfl | ring | abel | norm_num | simp_all | grind)
