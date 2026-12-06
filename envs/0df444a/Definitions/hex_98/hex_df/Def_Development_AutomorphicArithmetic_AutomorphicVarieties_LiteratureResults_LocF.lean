-- Prove2me | Definitions.hex_98.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LocF
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LocF
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:09:34.101026+00:00
-- url     : https://prove2.me/theorems/98dfe38f-c47d-5a39-a5c9-90b2b0c39c1f
-- title:
--   Loc F
-- statement:
--   Definitions and structural lemmas for Loc F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LocF.lean

import Definitions.hex_3a.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DiscreteGL2
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V.Af
namespace UpperTheory.V.Lit.JL
variable {F : Type} [Field F] [NumberField F]
def LocF (τ : SmIrr (GL (Fin 2) (Af F))) (w : HeightOneSpectrum (𝓞 F)) (σ : SmIrr (GL (Fin 2) (w.adicCompletion F))) : Prop :=
  ∃ f : σ.V →ₗ[ℂ] τ.V, f ≠ 0 ∧ ∀ g x, f (σ.ρ g x) = τ.ρ (locGL F 2 w g) (f x)
variable [IsTotallyReal F]
omit [IsTotallyReal F] in

def IsTw (s : ℂ) (τ τ' : SmIrr (GL (Fin 2) (Af F))) : Prop :=
  ∃ e : τ.V ≃ₗ[ℂ] τ'.V, ∀ g x, τ'.ρ g (e x) = ((chiDet 2 (Model.absC F s) (finGL F 2 g) : ℂˣ) : ℂ) • e (τ.ρ g x)
def FinG (V : Submodule ℂ (TR.Sm F 2)) (τ : SmIrr (GL (Fin 2) (Af F))) : Prop :=
  ∃ f : τ.V →ₗ[ℂ] TR.Sm F 2, f ≠ 0 ∧ (∀ x, f x ∈ V) ∧ ∀ g x, f (τ.ρ g x) = TR.finRep F 2 g (f x)
def FinD {Q : DefQuat F} (V : Submodule ℂ (DA Q → ℂ)) (τ : SmIrr (GL (Fin 2) (Af F))) : Prop :=
  ∃ f : τ.V →ₗ[ℂ] (DA Q → ℂ), f ≠ 0 ∧ (∀ x, f x ∈ V) ∧ ∀ g x, f (τ.ρ g x) = RD Q (1, g) (f x)
end UpperTheory.V.Lit.JL


