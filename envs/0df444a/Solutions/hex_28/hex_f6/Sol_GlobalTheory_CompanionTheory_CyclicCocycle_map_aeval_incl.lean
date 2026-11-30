-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CyclicCocycle.map_aeval_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:18:17.484912+00:00
-- url     : https://prove2.me/submissions/4d41275c-5224-413d-a9ff-c57e865b0bd1

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle
variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.CyclicCocycle
theorem _root_.solution (σ : E ≃ₐ[k] E) (γ : GL (Fin n) k) (p : E[X]) :
    (aeval ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) p).map σ =
      aeval ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)
        (p.map (σ.toAlgHom.toRingHom)) := by
  set Γ := ((incl γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) with hΓ
  have hfix : (σ.toAlgHom.toRingHom).mapMatrix Γ = Γ := by
    ext i j
    have : Γ i j = algebraMap k E ((γ : Matrix (Fin n) (Fin n) k) i j) := rfl
    simp [this]
  have h1 : (aeval Γ p).map σ = (σ.toAlgHom.toRingHom).mapMatrix (aeval Γ p) := rfl
  rw [h1, aeval_def, aeval_def, hom_eval₂, hfix, eval₂_map]
  congr 1
  ext a i j
  by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
end GlobalTheory.CompanionTheory.CyclicCocycle
