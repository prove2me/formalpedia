-- Prove2me | Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T21:20:51.349403+00:00
-- url     : https://prove2.me/theorems/be7709cb-f3c0-5bb9-b44b-51d75cc5997f
-- title:
--   Harish Chandra Finite
-- statement:
--   Definitions and structural lemmas for Harish Chandra Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/HarishChandraFinite.lean

import Mathlib
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_0f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsRest
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
namespace GlobalTheory.Published
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace AutFin
def coeffSpan {K W : Type} [Group K] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ K W) :
    Submodule ℂ (K → ℂ) :=
  Submodule.span ℂ {f | ∃ (ℓ : Module.Dual ℂ W) (w : W), f = fun k => ℓ (ρ k w)}
def IsContRep {K W : Type} [Group K] [TopologicalSpace K] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K W) : Prop :=
  ∀ (ℓ : Module.Dual ℂ W) (w : W), Continuous fun k => ℓ (ρ k w)
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
def IsFrameFam (ε : D.what₂.Tau → Fin V.rank → Bool) (fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) : Prop :=
  ∀ τ, IsUnit (fr τ) ∧ (fr τ)ᴴ * Formalism.REAL.Jm (ε τ) * fr τ = gramAt D V τ
def kAt (τ : D.what₂.Tau) (e : Fin V.rank → Bool) (P : Matrix (Fin V.rank) (Fin V.rank) ℂ) (k : Formalism.REAL.KG e) :
    GA D V :=
  atTau θ V τ (P⁻¹ * Formalism.REAL.toMK k * P)
def HasTypeAt (τ : D.what₂.Tau) (e : Fin V.rank → Bool) (P : Matrix (Fin V.rank) (Fin V.rank) ℂ) {W : Type}
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Formalism.REAL.KG e) W) (φ : GA D V → ℂ) : Prop :=
  ∀ x : GA D V, (fun k => φ (x * kAt θ V τ e P k)) ∈ coeffSpan ρ
def forms (U : Subgroup (GA D V)) (ε : D.what₂.Tau → Fin V.rank → Bool)
    (fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) {W : D.what₂.Tau → Type} [∀ τ, AddCommGroup (W τ)]
    [∀ τ, Module ℂ (W τ)] (ρ : ∀ τ, Representation ℂ (Formalism.REAL.KG (ε τ)) (W τ)) (c : D.what₂.Tau → ℕ → ℂ) :
    Set (GA D V → ℂ) :=
  {φ | IsAutFunSm θ V φ ∧ (∀ u ∈ U, u ∈ GfC V → ∀ g, φ (g * u) = φ g) ∧
    (∀ τ, HasTypeAt θ V τ (ε τ) (fr τ) (ρ τ) φ) ∧ ∀ τ k, gelf θ V τ k φ = c τ k • φ}
end AutFin
open AutFin in

def HarishChandraFinite : Prop :=
  ∀ (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsInfFam θ →
  ∀ (V : HSp D) (U : Subgroup (GA D V)), IsOpen (U : Set (GA D V)) →
  ∀ (ε : D.what₂.Tau → Fin V.rank → Bool) (fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ),
    IsFrameFam V ε fr →
  ∀ (W : D.what₂.Tau → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)] [∀ τ, FiniteDimensional ℂ (W τ)]
    (ρ : ∀ τ, Representation ℂ (Formalism.REAL.KG (ε τ)) (W τ)), (∀ τ, IsContRep (ρ τ)) →
  ∀ c : D.what₂.Tau → ℕ → ℂ,
    FiniteDimensional ℂ (Submodule.span ℂ (forms θ V U ε fr ρ c))
namespace AutFin
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
end AutFin
end GlobalTheory.Published
end


