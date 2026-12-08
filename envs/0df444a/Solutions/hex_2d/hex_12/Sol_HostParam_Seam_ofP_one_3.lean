-- Prove2me | solution 3 for HostParam.Seam.ofP_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:16.387908+00:00
-- url     : https://prove2.me/submissions/8d7660f5-f8df-4c3e-8d71-03c1d8a1129a

import Definitions.hex_74.hex_bd.Def_Development_AutomorphicArithmetic_QuadraticCharacters_MemRealCyclotomicSubgroup
import Definitions.hex_1f.hex_c3.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ExplicitFormulaErrorOfHostConditions
import Definitions.hex_e6.hex_97.Def_Development_AutomorphicArithmetic_CoprimeRanks_OfPInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HC Formalism.FrobeniusOrbits
noncomputable section
open HostParam HostParam.Seam
theorem solution : ofP PChar.one = ⟨1, 1⟩ := by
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
  | (try unfold ofP; try unfold PChar.one; first | rfl | simp_all | ring | omega | grind | aesop)
