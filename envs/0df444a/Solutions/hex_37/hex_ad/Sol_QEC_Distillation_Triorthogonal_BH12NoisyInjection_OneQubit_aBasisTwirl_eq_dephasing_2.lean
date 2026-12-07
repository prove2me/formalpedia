-- Prove2me | solution 2 for QEC.Distillation.Triorthogonal.BH12NoisyInjection.OneQubit.aBasisTwirl_eq_dephasing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:35.294845+00:00
-- url     : https://prove2.me/submissions/7e708d28-6724-4f39-8584-75adc890e8fd

import Definitions.hex_5a.hex_13.Def_QEC_Distillation_Core_MagicStateProtocol
import Definitions.hex_2a.hex_e3.Def_QEC_Distillation_Triorthogonal_Transversal
import Definitions.hex_dd.hex_cf.Def_QEC_Coding_Stabilizer_Measurement
import Definitions.hex_8e.hex_f8.Def_QEC_Distillation_Triorthogonal_NoisyInjection
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.Triorthogonal
open QEC.Distillation.Triorthogonal.BH12NoisyInjection
open Semantics
open Coding
open Coding.PauliSymplectic
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe u
open QEC.Distillation.Triorthogonal.BH12NoisyInjection.OneQubit
open Semantics.Qubit
open OneQubitMagic
theorem solution : aBasisTwirl = aBasisDephasing := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
