-- Prove2me | Definitions.hex_5d.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherMore
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherMore
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:19:45.47287+00:00
-- url     : https://prove2.me/theorems/5d31097b-3d41-5966-bb7e-2158d884678b
-- title:
--   Imports Further More
-- statement:
--   Definitions and structural lemmas for Imports Further More, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsFurtherMore.lean

import Mathlib
import Definitions.hex_e8.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BaseComap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver secOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
def ModelCurveNum.Statement : Prop :=
  ∀ (F : Type) [Field F] (Ω : Type) [Field Ω] [Algebra F Ω] (N : ℕ)
    (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (y : (Σ k, ι k) → Ω) (k₀ : K) (e : ι k₀ ≃ Fin (N + 1))
    (K' : Type) [Fintype K'] [DecidableEq K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)]
    (y' : (Σ k, ι' k) → Ω) (k₀' : K') (e' : ι' k₀' ≃ Fin (N + 1)),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ → IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y' k₀' →
    IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm = IndefiniteRowSideFullHecke.Kleiman2.blockVec y' k₀' ∘ e'.symm →
    ∀ (β : K → ℤ) (β' : K' → ℤ),
      (∀ c : ℤ, secOver F y (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) =
          secOver F y' (β' + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀')) →
      ∀ (W : Ideal (NumbersDVR.MRing ι F)) (W' : Ideal (NumbersDVR.MRing ι' F)),
        NumbersDVR.IsMultiProjPrime W → mIdealOver F y ≤ W → relDim W = ((1 : ℕ) : WithBot (WithTop ℤ)) →
        NumbersDVR.IsMultiProjPrime W' → mIdealOver F y' ≤ W' → relDim W' = ((1 : ℕ) : WithBot (WithTop ℤ)) →
        baseComap F k₀ e W = baseComap F k₀' e' W' →
        NumbersDVR.intNum F W ![β] = NumbersDVR.intNum F W' ![β']
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


