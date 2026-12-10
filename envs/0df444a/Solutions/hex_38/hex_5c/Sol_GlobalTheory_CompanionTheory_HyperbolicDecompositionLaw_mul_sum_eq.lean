-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.mul_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T11:18:20.845616+00:00
-- url     : https://prove2.me/submissions/0f3dfeb2-fd5f-41b7-927f-1b4e532a0034

import Mathlib
import Definitions.hex_4f.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SphericalSplitting_SphericalEisensteinGrowth
import Definitions.hex_a2.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerImageNoDualComponent
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW PositivityTheory.RegularEisensteinLemmas
open GlobalTheory.Core.Rk.SWLaw (zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
variable {D : D7} {T T₀ T' : HSp D} {r : ℕ}
variable {R : Type} [CommRing R] {n a b : ℕ}
namespace GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
theorem _root_.solution {t : ℕ} {X : Matrix (Fin n) (Fin n) R} {P : Matrix (Fin n) (Fin t) R} {g : Matrix (Fin t) (Fin t) R}
    {Q : Matrix (Fin n) (Fin b) R} {J : Matrix (Fin t) (Fin a) R} {J₀ : Matrix (Fin t) (Fin b) R}
    {y : Matrix (Fin a) (Fin b) R} {z : Matrix (Fin b) (Fin b) R} (e1 : X * P = P * g) (e2 : X * Q = Q * z)
    (h0 : g * J₀ = J * y + J₀ * z) : X * (P * J₀ + Q) = P * J * y + (P * J₀ + Q) * z := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc, e1, Matrix.mul_assoc, h0, e2, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, add_assoc]
end GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
