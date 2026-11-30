-- Prove2me | Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:28:03.945573+00:00
-- url     : https://prove2.me/theorems/706dd71e-8198-461d-ad7b-bef0793538a0
-- title:
--   Mul Vec Bvec Apply
-- statement:
--   Definitions and structural lemmas for Mul Vec Bvec Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
section lev
variable {k : ℕ}
def midB (o ρ : ℕ) (G : B.Mat k (o + ρ)) : B.Mat k ρ := fun a b => G (levPos k o ρ a) (levPos k o ρ b)
def levMt {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) (x : Mt k ρ) : Mt k r :=
  Matrix.of.symm (D.castM h (ιLev k o ρ (Matrix.of x)))
def midMt {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) (x : Mt k r) : Mt k ρ :=
  Matrix.of.symm (midB o ρ (D.castM h.symm (Matrix.of x)))
end lev
section tower
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end tower
section conj
variable {k j ρ : ℕ}
def rnAct (a : B.Mat k ρ) (x : U.RC k j ρ) : U.RC k j ρ := (Matrix.of.symm (a * Matrix.of x.1), x.2)
end conj
end Formalism.FourierDecayAlt.P.PBM


