-- Prove2me | Definitions.hex_96.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestRest
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestRest
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T00:45:20.914479+00:00
-- url     : https://prove2.me/theorems/96428ca2-5de1-4157-ac30-8064b619433b
-- title:
--   Imports Rest Rest
-- statement:
--   Definitions and structural lemmas for Imports Rest Rest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsRestRest.lean

import Mathlib
import Definitions.hex_aa.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerTail
import Definitions.hex_2e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AlgebraMapMemChartRingLine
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
def RealiseRestrict.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1))
    (x : Fin (N + 1) → Ω), x = IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm → IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ →
      ∀ (Q : Kleiman.LineBundle F x) (β : K → ℤ), BundleRealises y k₀ Q β →
      ∀ (K' : Type) [Field K'] [Algebra F K'] (y' : (Σ k, ι k) → K'),
        IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y' k₀ → mIdealOver F y ≤ mIdealOver F y' →
        ∀ hxy : (∀ i, (IndefiniteRowSideFullHecke.Kleiman2.blockVec y' k₀ ∘ e.symm) i ≠ 0 → x i ≠ 0),
          ∃ (Q' : Kleiman.LineBundle F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y' k₀ ∘ e.symm)) (r : Ω → K'),
            Kleiman.RestrictData Q.toSubSystem hxy Q'.toSubSystem r ∧ BundleRealises y' k₀ Q' β
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


