-- Prove2me | solution 3 for HostParam.Seam.ofP_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:58:25.197394+00:00
-- url     : https://prove2.me/submissions/ae67934c-fe68-4a35-b9a8-93974a6e0a2a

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
theorem solution (ψ : PChar) : ofP ψ.inv = ⟨(ofP ψ).1, (ofP ψ).2⁻¹⟩ := by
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
  | (try unfold ofP; try unfold inv; first | rfl | ring | abel | norm_num | simp_all | grind)
