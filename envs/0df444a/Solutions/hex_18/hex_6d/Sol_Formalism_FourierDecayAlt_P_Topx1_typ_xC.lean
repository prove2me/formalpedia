-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.typ_xC
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:13:52.468597+00:00
-- url     : https://prove2.me/submissions/afc3da62-1779-431c-a624-4c11803e4159

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem _root_.solution (P : M.Par) (ρ : M.Ty P) (w : ℂ) :
    M.xC P ρ (w - ((P.k : ℂ) - 2) / 2) = Qr.cpol (typM P ρ) w  := by
  unfold M.xC Qr.cpol typM
  symm
  refine Finset.prod_bij (fun (j : Fin (P.k - 1)) _ => (j : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_Icc]
    omega
  · intro a _ b _ h
    exact Fin.ext (by simpa using h)
  · intro b hb
    simp only [Finset.mem_Icc] at hb
    exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro j _
    ring

