-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lat.IsVBOn.dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:41:24.354146+00:00
-- url     : https://prove2.me/submissions/43c31663-7902-44ad-b6d1-6b51ae224241

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E : Type} [AddCommGroup E] [Module Ω E]
open GlobalTheory.CompanionTheory.Ar.Lat
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Lat
namespace IsVBOn
theorem _root_.solution {L : Lat ξ E} {T : Set (Cpt ξ)} {r : ℕ} (h : L.IsVBOn T r ⊤) : L.dual.IsVBOn T r ⊤ := by
  intro p hp
  obtain ⟨U, hU, b, hb, hq⟩ := h p hp
  have hli := (hq p hp hU).1
  let B : Module.Basis (Fin r) Ω E := Module.Basis.mk hli hb.ge
  have hB : ⇑B = b := Module.Basis.coe_mk hli hb.ge
  refine ⟨U, hU, B.dualBasis, B.dualBasis.span_eq, fun q hqT hqU => ?_⟩
  exact IsFrameAt.dual B (by rw [hB]; exact hq q hqT hqU)
end IsVBOn
end GlobalTheory.CompanionTheory.Ar.Lat
