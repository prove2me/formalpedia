-- Prove2me | Definitions.hex_dd.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisMore
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisMore
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:16:40.510892+00:00
-- url     : https://prove2.me/theorems/ddd923b5-faac-539e-9a41-4cb3c7247c1c
-- title:
--   Imports Bis More
-- statement:
--   Definitions and structural lemmas for Imports Bis More, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsBisMore.lean

import Mathlib
import Definitions.hex_09.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldChartRingOverPnPtZero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver cellMon locPart quotPart)
def CechPointEval.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω),
    (∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → IsField (chartRingOver F y c)) →
    ∀ β : K → ℤ, ∃ (V : Submodule F Ω)
      (φ : ∀ I : ∀ k, Finset (ι k),
        LocalizedModule (cellMon F I) (MRingOver F ι ⧸ mIdealOver F y) →ₗ[F] Ω),
      ∀ I : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → (∀ k, ∀ i ∈ I k, y ⟨k, i⟩ ≠ 0) →
        (∀ (g : MRingOver F ι) (t : cellMon F I),
          φ I (LocalizedModule.mk (Ideal.Quotient.mk (mIdealOver F y) g) t) =
            aeval y g / aeval y (t : MRingOver F ι)) ∧
        Set.InjOn (φ I) (locPart ι (quotPart F (mIdealOver F y)) (cellMon F I) β) ∧
        (locPart ι (quotPart F (mIdealOver F y)) (cellMon F I) β).map (φ I) = V
example (F : Type) [Field F] (h : CechPointEval.Statement) :=
  h F Unit (IndefiniteRowSideFullHecke.Kleiman2.pnIdx 0) (IndefiniteRowSideFullHecke.Kleiman2.pnField F 0) (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 0)
    (fun c _ => isField_chartRingOver_pnPt_zero F c) 0
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


