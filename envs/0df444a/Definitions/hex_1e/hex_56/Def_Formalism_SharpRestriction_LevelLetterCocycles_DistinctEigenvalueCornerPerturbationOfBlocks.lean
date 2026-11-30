-- Prove2me | Definitions.hex_1e.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_DistinctEigenvalueCornerPerturbationOfBlocks
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DistinctEigenvalueCornerPerturbationOfBlocks
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:18:33.554722+00:00
-- url     : https://prove2.me/theorems/1e56870d-579a-580e-a510-ca67e6cacd2c
-- title:
--   Distinct Eigenvalue Corner Perturbation Of Blocks
-- statement:
--   Definitions and structural lemmas for Distinct Eigenvalue Corner Perturbation Of Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DistinctEigenvalueCornerPerturbationOfBlocks.lean

import Definitions.hex_3b.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_GoodCongruenceDataOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
namespace Formalism.MainNotions.N.RepresentationBoundsCohomology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i)
def InertiaElementIdempotentChoice : Prop :=
  ∃ g0 : GE N, (∃ w ∈ placesOver H.E (N.l i), g0 ∈ Ine (F := H.E) (N.plOm.1 w)) ∧
    (∃ u : ℤ_[N.l i]ˣ, ((cycZ (F := H.E) (Ω := N.Om) (N.l i) g0 : ℤ_[N.l i]ˣ) : ℤ_[N.l i]) =
      1 + (N.l i : ℤ_[N.l i]) ^ N.s0 i * (u : ℤ_[N.l i])) ∧
    ∃ eB e₁ s : N.X i → MatN N i, IdemHyp (N.O i) (N.T i) (repX N r) π (blk R) eB e₁ ∧
      DistinctEigenvalueCornerPerturbation (N.O i) (N.T i) (repX N r) π R.t g0 eB s
end Formalism.MainNotions.N.RepresentationBoundsCohomology
namespace Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* Matrix.GeneralLinearGroup (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* Matrix.GeneralLinearGroup (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
end Formalism.MainNotions.LargeLevelLemmas
end


