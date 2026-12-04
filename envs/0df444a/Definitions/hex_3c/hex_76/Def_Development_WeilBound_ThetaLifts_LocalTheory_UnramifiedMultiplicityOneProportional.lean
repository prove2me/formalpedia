-- Prove2me | Definitions.hex_3c.hex_76.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedMultiplicityOneProportional
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedMultiplicityOneProportional
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:54:08.113311+00:00
-- url     : https://prove2.me/theorems/3c764143-f1dd-5e00-80a1-a1ae1b8c7712
-- title:
--   Unramified Multiplicity One Proportional
-- statement:
--   Definitions and structural lemmas for Unramified Multiplicity One Proportional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedMultiplicityOneProportional.lean

import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def UnramifiedMultiplicityOneProportional : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' a₁ a₁' : ℕ) (G : Geo σ a a') (G₁ : Geo σ a₁ a₁') (X : Chars F E) om om' om₁ om₁' R Rf R₁ Rf₁
    (H' : Plane E (a + a') (a₁ + a₁')) (i₀ i₁ : ℕ) χ r, IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
    StepTy G G₁ X χ r → H'.IsAdapted σ B G.W G₁.W i₀ i₁ → ∀ v ∉ X.T, ∀ lam lam', IsFiniteLocalEquivariantMap om om₁ H' v χ r (Rf.p v) (Rf₁.p v) lam → IsFiniteLocalEquivariantMap om om₁ H' v χ r (Rf.p v) (Rf₁.p v) lam' →
      ∀ c : ℂ, lam' (Rf.p v (G.M.vac v)) = c • lam (Rf.p v (G.M.vac v)) → lam' = c • lam
end PositivityTheory.ThKG.Loc
end


