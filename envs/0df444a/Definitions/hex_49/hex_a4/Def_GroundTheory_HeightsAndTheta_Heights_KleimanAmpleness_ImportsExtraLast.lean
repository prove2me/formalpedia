-- Prove2me | Definitions.hex_49.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraLast
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraLast
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:28:04.514123+00:00
-- url     : https://prove2.me/theorems/49a4e880-2419-50b9-9045-07d592053b82
-- title:
--   Imports Extra Last
-- statement:
--   Definitions and structural lemmas for Imports Extra Last, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsExtraLast.lean

import Mathlib
import Definitions.hex_79.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SecsTwistSysPtX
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver mIdealOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
def NumModel.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1))
    (x : Fin (N + 1) → Ω), x = IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm → IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ →
      ∀ (n : ℕ) (L : Fin n → Kleiman.LineBundle F x) (δ : Fin n → K → ℤ),
        (∀ i, BundleRealises y k₀ (L i) (δ i)) → Kleiman.IsSubvar x (Kleiman.primeOf (S := F) x) n →
          Kleiman.interNum (Kleiman.primeOf (S := F) x) (fun i => (L i).toSubSystem) =
            NumbersDVR.intNum F (mIdealOver F y) δ
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


