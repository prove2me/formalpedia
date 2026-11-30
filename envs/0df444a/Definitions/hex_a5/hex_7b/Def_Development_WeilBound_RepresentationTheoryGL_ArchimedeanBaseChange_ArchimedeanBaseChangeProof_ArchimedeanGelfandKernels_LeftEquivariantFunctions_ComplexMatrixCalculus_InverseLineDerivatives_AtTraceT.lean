-- Prove2me | Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_AtTraceT
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_AtTraceT
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:30:29.757214+00:00
-- url     : https://prove2.me/theorems/a57b4fdc-7699-50bc-bcda-0ab331adb879
-- title:
--   At Trace T
-- statement:
--   Definitions and structural lemmas for At Trace T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InverseLineDerivatives/AtTraceT.lean

import Definitions.hex_2a.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_DeterminantPowerSmoothness_GtCharZero
import Definitions.hex_13.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TracePowApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
namespace PositivityTheory.RgBcC.Cxd2
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def Et (lam : Fin n → ℤ) : Matrix (Fin n) (Fin n) (Module.End ℂ (MvPolynomial (Fin n × Fin n) ℂ)) :=
  GlobalTheory.Mem.Gelf.rowE ℂ n n + (((dw lam).detShift : ℤ) : ℂ) • (1 : Matrix (Fin n) (Fin n) (Module.End ℂ (MvPolynomial (Fin n × Fin n) ℂ)))
def At (lam : Fin n → ℤ) : Matrix (Fin n) (Fin n) (Matrix (Jd n lam) (Jd n lam) ℂ) :=
  Matrix.of fun a b i j => Cxc.extL lam i (Et lam a b ((wb lam j : Formalism.BasicNotions.nablaSq ℂ n (dw lam)) : MvPolynomial (Fin n × Fin n) ℂ))
def AtTrace : Prop := ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ k : ℕ,
  (At lam ^ k).trace = GlobalTheory.Dec.gelfVal (infOf lam true) k • (1 : Matrix (Jd n lam) (Jd n lam) ℂ)
def AtTraceT : Prop := ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ k : ℕ,
  ((Matrix.of fun a b => -(At lam b a)) ^ k).trace = GlobalTheory.Dec.gelfVal (infOf lam false) k • (1 : Matrix (Jd n lam) (Jd n lam) ℂ)
def AtDer : Prop := ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ Y : Mat n,
  fderiv ℝ (Rm lam) 1 Y = ∑ a, ∑ b, Y a b • At lam a b
end PositivityTheory.RgBcC.Cxd2


