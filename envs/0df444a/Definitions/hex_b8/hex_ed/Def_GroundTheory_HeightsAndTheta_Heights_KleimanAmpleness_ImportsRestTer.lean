-- Prove2me | Definitions.hex_b8.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTer
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:27:57.943666+00:00
-- url     : https://prove2.me/theorems/b8ed0930-f3fe-516f-bc2c-dd2b282ea229
-- title:
--   Imports Rest Ter
-- statement:
--   Definitions and structural lemmas for Imports Rest Ter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsRestTer.lean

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
def PowRealises.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1))
    (x : Fin (N + 1) → Ω), x = IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm → IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ →
      ∀ (Q : Kleiman.LineBundle F x) (β : K → ℤ), BundleRealises y k₀ Q β →
        ∀ (p : ℕ) (c : ℤ), (Kleiman.twistMul Q.toSubSystem p c).secs =
          secOver F y (p • β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


