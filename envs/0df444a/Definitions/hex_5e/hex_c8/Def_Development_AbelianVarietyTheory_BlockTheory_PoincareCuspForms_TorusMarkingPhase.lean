-- Prove2me | Definitions.hex_5e.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_TorusMarkingPhase
-- name    : Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_TorusMarkingPhase
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T02:58:54.664334+00:00
-- url     : https://prove2.me/theorems/5ec8f866-ad4e-5b04-b5c1-228252f9f128
-- title:
--   Torus Marking Phase
-- statement:
--   Definitions and structural lemmas for Torus Marking Phase, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/PoincareCuspForms/TorusMarkingPhase.lean

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.IndefiniteRowSideFullHecke.TorusMarkingPhase
open NumberField ReciprocityTheory.ChartRestriction.G
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def normSqAt (X : FD.Data E r) (x : FD.Frame X.Ψ r) (v : Fin r → E) : ℝ :=
  ∑ τ : X.Ψ, X.c τ * X.maj x τ (FD.Data.emb τ.1 v)
def altForm (X : FD.Data E r) (v w : Fin r → E) : ℚ :=
  Algebra.trace ℚ E (-X.ξ0 * FD.herm X.Gm v w)
def IsMarking (X : FD.Data E r) (x : FD.Frame X.Ψ r) (T : I2.PT E) (φ : X.Λ ≃+ T.L) : Prop :=
  (∀ (α : 𝓞 E) (v : X.Λ),
    (φ (α • v) : I2.Vsp T.dim) = I2.act α (φ v : I2.Vsp T.dim)) ∧
  (∀ v : X.Λ, ‖(φ v : I2.Vsp T.dim)‖ ^ 2 = normSqAt X x (v : Fin r → E)) ∧
  (∀ v w : X.Λ, (I2.Hf (φ v : I2.Vsp T.dim) (φ w : I2.Vsp T.dim)).im =
    (altForm X (v : Fin r → E) (w : Fin r → E) : ℝ))
def IsTorusAt (X : FD.Data E r) (x : FD.Frame X.Ψ r) (T : I2.PT E) : Prop :=
  x ∈ X.dom ∧ ∃ φ : X.Λ ≃+ T.L, IsMarking X x T φ
def phAt (X : FD.Data E r) (θ : ℝ) (x : FD.Frame X.Ψ r) : ℝ :=
  if X.la1 x < θ then 2 * (I2.PT.f E : ℝ) / (I2.PT.rd E ^ 2 * X.la1 x ^ 2) else 0
def ph (X : FD.Data E r) (q : ℕ) (R0 : ℝ) (x : FD.Frame X.Ψ r) : ℝ :=
  phAt X (I2.th (E := E) q R0) x
def TorusAtMinimum : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ), 0 < r →
    ∀ (X : FD.Data E r) (x : FD.Frame X.Ψ r) (T : I2.PT E), IsTorusAt X x T →
      T.la1 = X.la1 x ∧ (∀ θ : ℝ, T.ph θ = phAt X θ x) ∧
        ∀ (D : ℕ) (P : I2.Par T D), P.ph = ph X P.q P.R0 x
end
end GlobalTheory.IndefiniteRowSideFullHecke.TorusMarkingPhase


