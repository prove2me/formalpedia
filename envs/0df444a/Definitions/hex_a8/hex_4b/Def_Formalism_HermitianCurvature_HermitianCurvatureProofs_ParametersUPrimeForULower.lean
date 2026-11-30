-- Prove2me | Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:02:09.706387+00:00
-- url     : https://prove2.me/theorems/a84b6c87-10af-44c8-902b-78d46dea59a2
-- title:
--   Parameters UPrime For ULower
-- statement:
--   Definitions and structural lemmas for Parameters UPrime For ULower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Theorems.hex_5c.hex_2f.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_lie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section PartBasic
open Finset MeasureTheory NumberField Formalism.FourierDecayAlt
open scoped Matrix
namespace Formalism.FourierDecayAlt.P.Topx1
noncomputable section
section hs
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end hs
end
end Formalism.FourierDecayAlt.P.Topx1
end PartBasic
noncomputable section PartTypes
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped InnerProductSpace ComplexConjugate
namespace Formalism.FourierDecayAlt.P.Topx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section adj
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}
end adj
section proj
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
end proj
section frames
end frames
section types
def typM (P : M.Par) (ρ : M.Ty P) : Fin (P.k - 1) → ℂ :=
  fun j => (M.rho P ρ ((j : ℕ) + 1) : ℂ) - ((P.k : ℂ) - 2) / 2
end types
end Formalism.FourierDecayAlt.P.Topx1
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.Topx1
end Formalism.FourierDecayAlt.P
end PartTypes
noncomputable section PartVec
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.Topx1
section group
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
end group
section lie
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end lie
section cap
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end cap
section par
open Finset
def parametersUForUPrime (P : M.Par) : M.Par := { P with u' := P.u }
def parametersUPrimeForU (P : M.Par) : M.Par := { P with u := P.u' }
def vecwM (Q : M.Par) (π : M.Ty Q) : Fin (Q.k - 1) → ℂ := fun j => ((M.rho Q π ((j : ℕ) + 1) : ℝ) : ℂ)
end par
section final
open Finset
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
end final
end Formalism.FourierDecayAlt.P.Topx1
end PartVec


