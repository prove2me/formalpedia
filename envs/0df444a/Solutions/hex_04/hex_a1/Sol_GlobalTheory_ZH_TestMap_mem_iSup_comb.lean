-- Prove2me | solution 1 for GlobalTheory.ZH.TestMap.mem_iSup_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:39:03.76024+00:00
-- url     : https://prove2.me/submissions/6e59a508-6d8f-4798-be28-1a8b20ea3639

import Mathlib
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByWeightZeroStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePointsStatement
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTestModelToClosure
import Theorems.hex_01.hex_0e.Thm_GlobalTheory_ZH_TestMap_exists_pt
import Theorems.hex_92.hex_10.Thm_GlobalTheory_ZH_TestMap_crd_comb
import Theorems.hex_79.hex_d6.Thm_GlobalTheory_ZH_TestMap_ne_zero_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestMap
namespace GlobalTheory.ZH.TestMap
theorem _root_.solution {k L : Type} [CommRing k] [Field L] [IsAlgClosed L] {X : Scheme.{0}} {p : X ⟶ Sp k}
    [LocallyOfFiniteType p] {H : LB X} {J : Type} [Fintype J] {s : J → H.Sec} {m : Matrix J J k}
    (hm : IsUnit m.det) (ψ : k →+* L) (h : ∀ a : Sp L ⟶ X, a ≫ p = spMap ψ → ∃ w, w ≠ 0 ∧ Crd H s a w)
    {x : X} (hx : p x ∈ Set.range (spMap ψ)) : x ∈ ⨆ i, nonzeroLocus (comb p s (m i)) := by
  by_contra hn
  obtain ⟨a, ha, hZ⟩ := exists_pt p (spMap ψ)
    (⨆ i, nonzeroLocus (comb p s (m i)) : X.Opens).isOpen.isClosed_compl.isLocallyClosed hn hx
  obtain ⟨w, hw, hc⟩ := h a ha
  refine hZ _ ((ne_zero_iff (crd_comb m ha hc)).1 fun h0 => hw ?_)
  have hd : (m.map ψ).det ≠ 0 := by
    have := (hm.map ψ).ne_zero
    rwa [RingHom.map_det] at this
  exact Matrix.eq_zero_of_mulVec_eq_zero hd h0
end GlobalTheory.ZH.TestMap
