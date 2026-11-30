-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.ChartCut.shrink
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:35:40.062127+00:00
-- url     : https://prove2.me/submissions/81c54bab-086f-4e7f-8279-46024dde5f13

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Theorems.hex_9c.hex_7b.Thm_LateralTheory_CohomologicalPurity_ChartCut_mem_basicOpen_of_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ChartCut
namespace LateralTheory.CohomologicalPurity.ChartCut
theorem _root_.solution {X : Scheme.{0}} (I : X.IdealSheafData) (V : X.affineOpens) (x : X) (hx : x ∈ V.1) (f : Γ(X, V.1))
    (hf : f ∉ (V.2.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (V' : X.affineOpens) (_ : Algebra Γ(X, V.1) Γ(X, V'.1)), x ∈ V'.1 ∧ V'.1 ≤ V.1 ∧ IsLocalization.Away f Γ(X, V'.1) ∧
      I.ideal V' = (I.ideal V).map (algebraMap Γ(X, V.1) Γ(X, V'.1)) :=
  ⟨X.affineBasicOpen f, (inferInstance : Algebra Γ(X, V.1) Γ(X, X.basicOpen f)), mem_basicOpen_of_notMem V x hx f hf,
    X.basicOpen_le f, V.2.isLocalization_basicOpen f, (I.map_ideal_basicOpen V f).symm⟩
end LateralTheory.CohomologicalPurity.ChartCut
