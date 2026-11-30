-- Prove2me | Definitions.hex_5e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilMatrixTransportSchwartz
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilMatrixTransportSchwartz
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:51:46.579828+00:00
-- url     : https://prove2.me/theorems/5eca708f-83d6-4188-a7e4-81b9c7750c30
-- title:
--   Weil Matrix Transport Schwartz
-- statement:
--   Definitions and structural lemmas for Weil Matrix Transport Schwartz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilMatrixTransportSchwartz.lean

import Mathlib
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsWeilCharacterDetEqAbsDetPowStatement
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
namespace GlobalTheory.HeisUnitRight
def swapEquiv (k : Type) [AddCommGroup k] [TopologicalSpace k] (a b : Type) : (a × b → k) ≃ₜ+ (b × a → k) where
  toFun y := fun p => y p.swap
  invFun y := fun p => y p.swap
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def transposeHomeo (k : Type) [TopologicalSpace k] (a b : Type) : Matrix a b k ≃ₜ Matrix b a k where
  toFun Y := Yᵀ
  invFun Y := Yᵀ
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id.matrix_transpose
  continuous_invFun := continuous_id.matrix_transpose
end GlobalTheory.HeisUnitRight


