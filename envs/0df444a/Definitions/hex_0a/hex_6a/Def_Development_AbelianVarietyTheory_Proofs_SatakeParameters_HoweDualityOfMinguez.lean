-- Prove2me | Definitions.hex_0a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguez
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguez
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:39:21.761808+00:00
-- url     : https://prove2.me/theorems/0a6ae297-b21b-4921-bf92-0e8a34530a08
-- title:
--   Howe Duality Of Minguez
-- statement:
--   Definitions and structural lemmas for Howe Duality Of Minguez, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HoweDualityOfMinguez.lean

import Mathlib
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_1b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTransposeInverseStatement
import Definitions.hex_3e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTwistDetStatement
import Definitions.hex_99.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTrivialRankZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
namespace GlobalTheory.HoweBridge
section General
variable {G V V' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
end General
end GlobalTheory.HoweBridge
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
namespace GlobalTheory.HoweBridge
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def invT (n : ℕ) : GL (Fin n) k →* GL (Fin n) k where
  toFun g := ⟨(g⁻¹).val.transpose, g.val.transpose,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  map_one' := by
    apply Units.ext
    simp
  map_mul' a b := by
    apply Units.ext
    simp only [Units.val_mul, mul_inv_rev, Matrix.transpose_mul]
end GlobalTheory.HoweBridge
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
namespace GlobalTheory.HoweBridge
end GlobalTheory.HoweBridge


