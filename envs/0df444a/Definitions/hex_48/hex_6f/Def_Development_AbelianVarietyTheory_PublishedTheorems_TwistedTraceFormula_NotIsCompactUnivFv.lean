-- Prove2me | Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:25:15.266142+00:00
-- url     : https://prove2.me/theorems/486ff95d-26a4-51ba-8cab-99fd10cdcc59
-- title:
--   Not Is Compact Univ Fv
-- statement:
--   Definitions and structural lemmas for Not Is Compact Univ Fv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NotIsCompactUnivFv.lean

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open scoped TensorProduct
namespace GlobalTheory.Published
section Defs
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
def IsPlacesIdem (S₁ : Finset (InfinitePlace F)) (S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ε : AF F) : Prop :=
  (∀ w ∈ S₁, fstA F ε w = 1) ∧ (∀ w, w ∉ S₁ → fstA F ε w = 0) ∧
    (∀ v ∈ S₂, evalV F v (sndA F ε) = 1) ∧ (∀ v, v ∉ S₂ → evalV F v (sndA F ε) = 0)
def SUAdelic (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) : Subgroup (HA (AF F) σ J) :=
  (Matrix.GeneralLinearGroup.det.comp (HR (AF F) σ J).subtype).ker
def SURat (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) : Subgroup (HA (AF F) σ J) :=
  SUAdelic σ J ⊓ (HFinIn (AF F) σ J : Subgroup (HA (AF F) σ J))
def SUSupp (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (ε : AF F) : Set (HA (AF F) σ J) :=
  {g | g ∈ SUAdelic σ J ∧ ∀ i j,
    algebraMap (AF F) (AF F ⊗[F] E) ε * (((HA.mat (AF F) σ J g).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) - 1) i j =
      (((HA.mat (AF F) σ J g).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) - 1) i j}
end Defs
def StrongApproxSU : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), 2 ≤ M → IsHermND σ J →
    ∀ (S₁ : Finset (InfinitePlace F)) (S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ε : AF F), IsPlacesIdem S₁ S₂ ε →
      ¬ IsCompact (SUSupp σ J ε) →
      ∀ g ∈ SUAdelic σ J, g ∈ closure {x : HA (AF F) σ J | ∃ γ ∈ SURat σ J, ∃ h ∈ SUSupp σ J ε, x = γ * h}
namespace StrongApprox
section Ring
open Matrix Formalism.UG
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
def elt (J K : Matrix n n R) (i j : n) (a b : R) : Matrix n n R :=
  1 + a • single i j (1 : R) - b • (K * single j i (1 : R) * J)
end Ring
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end StrongApprox
end GlobalTheory.Published
end


