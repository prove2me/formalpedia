-- Prove2me | Definitions.hex_5c.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnitOfPair
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnitOfPair
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:27:01.614597+00:00
-- url     : https://prove2.me/theorems/5c837c1f-9f47-53a6-b59d-9095f6356914
-- title:
--   Unit Of Pair
-- statement:
--   Definitions and structural lemmas for Unit Of Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/UnitOfPair.lean

import Mathlib
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.OmLocU.UnN
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG PI.OmLocU.Orb PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
def FixLoc : Prop :=
  IsCMExt F E σ → ∀ x ∈ OEv (E := E) v, ∀ y ∈ OEv (E := E) v, sigR (Fv F v) σ x = x → sigR (Fv F v) σ y = y →
    IsU v (x + y) → IsU v x ∨ IsU v y
def TrNd : Prop :=
  StdHyp σ J ψ → UnramAt (E := E) v → ∀ π : Fv F v, IsUnif v π → ∀ c ∈ OEv (E := E) v,
    sc (E := E) v (π⁻¹) * c ∉ OEv (E := E) v → ∃ t ∈ OEv (E := E) v, IsU v (t * c + sigR (Fv F v) σ (t * c))
def PrimPerp : Prop :=
  StdHyp σ J ψ → (∃ L : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E L ∧ (L : Set (Fin n → E)) = Λ) →
    IsSDLoc σ J v Λ → UnramAt (E := E) v →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → Fin n → Fv F v ⊗[F] E), (∀ i, X i ∈ latLoc (E := E) v Λ) →
      UniG σ J v X → Fintype.card ι < n →
      ∃ π : Fv F v, IsUnif v π ∧ ∃ p ∈ PerpG σ J v Λ X, sc (E := E) v (π⁻¹) • p ∉ latLoc (E := E) v Λ
end PI.OmLocU.UnN


