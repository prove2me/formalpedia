-- Prove2me | Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T21:54:00.991471+00:00
-- url     : https://prove2.me/theorems/c65361b5-7e54-5224-b47a-73de050bb53e
-- title:
--   Nabla Gauge Reframe Compat
-- statement:
--   Definitions and structural lemmas for Nabla Gauge Reframe Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NablaGaugeReframeCompat.lean

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompat
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontalStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
namespace GlobalTheory.TorsionForm.Gauge.NablaConj
open GlobalTheory.ExtFunctor GlobalTheory.TorsionForm.FrameContr
section Alg
variable {m : ℕ}
def der (M : Matrix (Fin m) (Fin m) ℂ) : Ext m →ₗ[ℂ] Ext m :=
  ∑ i, wedgeVec (M i) ∘ₗ contrLin i
end Alg
section Der
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
def mder {ι κ : Type} (f : V → Matrix ι κ ℂ) (b v : V) : Matrix ι κ ℂ :=
  Matrix.of fun i k => fderiv ℝ (fun b' => f b' i k) b v
end Der
def fibZero (n : ℕ) {g : ℕ} (a : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin (n + n + g)) (Fin (n + n + g)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 0 0 a)
section Fib
variable (n : ℕ) {g : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
end Fib
end GlobalTheory.TorsionForm.Gauge.NablaConj
namespace GlobalTheory.TorsionForm.Gauge.NablaConj
open GlobalTheory.ExtFunctor
section Main
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
end Main
end GlobalTheory.TorsionForm.Gauge.NablaConj
namespace GlobalTheory.TorsionForm.Gauge.NablaConj
open GlobalTheory.ExtFunctor
end GlobalTheory.TorsionForm.Gauge.NablaConj


