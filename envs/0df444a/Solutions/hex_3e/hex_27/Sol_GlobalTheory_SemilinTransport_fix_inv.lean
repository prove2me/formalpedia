-- Prove2me | solution 1 for GlobalTheory.SemilinTransport.fix_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:44:38.511642+00:00
-- url     : https://prove2.me/submissions/a4b5d770-9acb-4797-adc3-ccb0354ee42d

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SemilinTransport
open MvPolynomial
variable {R : Type} [CommRing R] {ι : Type} (N : ℕ) (mu : ι → ℕ → ℕ)
theorem solution (g : R ≃+* R) (u : GL (Fin N) R)
    (hu : ∀ a b, g ((u : Matrix (Fin N) (Fin N) R) a b) = (u : Matrix (Fin N) (Fin N) R) a b) (a b : Fin N) :
    g (((u⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) a b) = ((u⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) a b := by
  have hU : Units.map ((g : R →+* R).mapMatrix : Matrix (Fin N) (Fin N) R →+* Matrix (Fin N) (Fin N) R).toMonoidHom u = u :=
    Units.ext (by ext i j; simp [hu])
  have h2 : Units.map ((g : R →+* R).mapMatrix : Matrix (Fin N) (Fin N) R →+* Matrix (Fin N) (Fin N) R).toMonoidHom u⁻¹ = u⁻¹ := by
    rw [map_inv, hU]
  have := congrArg (fun w : GL (Fin N) R => (w : Matrix (Fin N) (Fin N) R) a b) h2
  simpa using this
