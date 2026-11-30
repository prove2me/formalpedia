-- Prove2me | Definitions.hex_8b.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsGenericPoint
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsGenericPoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:08:13.160602+00:00
-- url     : https://prove2.me/theorems/8b21f10a-2ce4-5b1a-8f40-e8d786000875
-- title:
--   Statements Generic Point
-- statement:
--   Definitions and structural lemmas for Statements Generic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/StatementsGenericPoint.lean

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_7f.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_TrivBundleIsTwistedForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
def GenericPointTransfer.Statement : Prop :=
  ∀ (F : Type) [Field F] (Ω : Type) [Field Ω] [Algebra F Ω]
    (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (y : (Σ k, ι k) → Ω) (N : ℕ) (E : Type) [AddCommGroup E] [Module Ω E]
    (B : ChartBundle F (segreVec y) N E) (w : Module.Basis (Fin N) Ω E) (b : Fin N → K → ℤ),
    IsFlagFrame y B w b →
    ∀ (M : ℕ) (a : K → ℤ) (φ : Fin M → Module.Dual Ω E), IsTwistedDualGens y B a φ →
    ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra F Ω') (pt : MRing ι F →ₐ[F] Ω')
      (E' : Type) (_ : AddCommGroup E') (_ : Module Ω' E')
      (B' : ChartBundle F (IndefiniteRowSideFullHecke.NumbersDVR.segreVec pt) N E') (u : Module.Basis (Fin N) Ω' E')
      (ω : Fin N → Ω') (φ' : Fin M → E' →ₗ[Ω'] Ω'),
      RingHom.ker pt = pointIdeal F y ∧ IndefiniteRowSideFullHecke.NumbersDVR.IsFlagGrading pt B' u b ω ∧
        IndefiniteRowSideFullHecke.NumbersDVR.IsTwistedForms pt B' φ' a ∧
        IndefiniteRowSideFullHecke.NumbersDVR.projBundleIdeal pt u φ' = IndefiniteRowSideFullHecke.NumbersDVR.projBundleIdeal (aeval y) w φ
end
end GroundTheory.Heights₂.Heights.NumbersDVR


