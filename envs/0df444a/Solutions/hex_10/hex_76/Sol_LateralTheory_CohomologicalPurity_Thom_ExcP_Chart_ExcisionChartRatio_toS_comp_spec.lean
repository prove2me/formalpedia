-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.toS_comp_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:11:14.518134+00:00
-- url     : https://prove2.me/submissions/9c2e1625-e8eb-49fe-870b-129cfc60fffa

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne
import Theorems.hex_ec.hex_60.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_ofS_comp_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
theorem _root_.solution {U : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* Γ(U, ⊤))
    (ψ : B →+* A) : toS φ ≫ Spec.map (CommRingCat.ofHom ψ) = toS (φ.comp ψ) := by
  rw [← toS_ofS (toS φ ≫ _), ofS_comp_spec, ofS_toS]
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
