-- Prove2me | solution 1 for GlobalTheory.Published.ToroidalCharts.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:46:21.057808+00:00
-- url     : https://prove2.me/submissions/0f68be77-78d7-47f5-b44d-2730d9dd9186

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_6e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CohenStructureFiniteOverNormalCompleteSubring
import Definitions.hex_bc.hex_c2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AdmissibleBaseChartRing_5c7cba666a6da6ed
import Theorems.hex_a0.hex_c1.Thm_GlobalTheory_MumfordChart_hasChart_iff
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
namespace ToroidalCharts
theorem _root_.solution (h : ToroidalCharts) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} (hr : 1 ≤ Dw.p + Dw.q) {l : Geo.Tor.Level H} (Xo : Moduli Dw l) (c : Coeff l) :
    ∃ Y : Model Xo c (RingHom.id c.F),
      SmoothOfRelativeDimension Dw.dim (genStr Y) ∧ FinalTheorems.Snc (genBdIdeal Y) ∧ ∀ x ∈ genBd Y, HasToricChart Y x := by
  obtain ⟨Y, h₁, h₂, h₃⟩ := h E H Dw hr l Xo c
  exact ⟨Y, h₁, h₂, fun x hx => (GlobalTheory.MumfordChart.hasChart_iff Y x).1 (h₃ x hx)⟩
end ToroidalCharts
end GlobalTheory.Published
