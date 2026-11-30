-- Prove2me | Definitions.hex_cc.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerLast
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerLast
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:35:39.74378+00:00
-- url     : https://prove2.me/theorems/cc09dd3f-87ff-5e1f-9049-0fcb9045b5bb
-- title:
--   Imports Ter Last
-- statement:
--   Definitions and structural lemmas for Imports Ter Last, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsTerLast.lean

import Mathlib
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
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
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
def DegEq.Statement : Prop :=
  ∀ (k : Type) [Field k] (N : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω] (x : Fin (N + 1) → Ω)
    (Q : Kleiman.LineBundle k x) (n : ℤ) (m : ℕ) (s : Fin m → Ω),
    (∃ i, x i ≠ 0) → IsGraphGen Q n s →
    ∀ (pp : Ideal (Kleiman.Poly k N)) (W : Ideal (NumbersDVR.MRing (graphIdx N m) k)),
      Kleiman.IsSubvar x pp 1 → NumbersDVR.IsMultiProjPrime W → mIdealOver k (graphVec x s) ≤ W →
      W.comap (rename fun a : Fin (N + 1) => (⟨baseBlock, a⟩ : Σ b, graphIdx N m b)) = pp →
      NumbersDVR.intNum k W ![graphDeg n] = Kleiman.interNum pp ![Q.toSubSystem]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


