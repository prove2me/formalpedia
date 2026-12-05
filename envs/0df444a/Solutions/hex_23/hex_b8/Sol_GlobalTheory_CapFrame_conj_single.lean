-- Prove2me | solution 1 for GlobalTheory.CapFrame.conj_single
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:22:19.543216+00:00
-- url     : https://prove2.me/submissions/0285aa4a-d7c0-482d-abef-9aed6c6608c8

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonic
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_88.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemSubmoduleOfComplexPolyValuesMemStatement
import Definitions.hex_fa.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuantumDetCentralCoeffsConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.TorFin Formalism.REAL
open GlobalTheory GlobalTheory.CapFrame
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]
theorem solution (P0 Q0 : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    P0 * Matrix.single a b 1 * Q0 = ∑ c, ∑ d, (P0 c a * Q0 b d) • Matrix.single c d (1 : ℂ) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
