-- Prove2me | Definitions.hex_5c.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockGenDiagLine
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockGenDiagLine
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T00:44:24.832268+00:00
-- url     : https://prove2.me/theorems/5cbe4f71-8fef-5550-8a0a-b340f5721f76
-- title:
--   Block Gen Diag Line
-- statement:
--   Definitions and structural lemmas for Block Gen Diag Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockGenDiagLine.lean

import Mathlib
import Definitions.hex_93.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraAlt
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
def BlockGen (S : Type*) [CommRing S] {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]
    [Algebra S Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) : Prop :=
  ∀ j : ι k₀, y ⟨k₀, j⟩ ≠ 0 → ∀ k, ∃ w : ι k → Ω,
    (∀ a b, y ⟨k, a⟩ * w b ∈
      chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀)) (fun _ => j)) ∧
      ∑ b, y ⟨k, b⟩ * w b = 1
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


