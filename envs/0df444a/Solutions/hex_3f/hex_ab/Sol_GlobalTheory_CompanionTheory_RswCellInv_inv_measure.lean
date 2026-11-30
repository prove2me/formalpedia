-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RswCellInv.inv_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:22:22.988127+00:00
-- url     : https://prove2.me/submissions/c19b4aab-a03c-4b54-85fb-59cb4fefb85d

import Mathlib
import Definitions.hex_16.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellAbs
import Definitions.hex_0c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSmulQuot
import Theorems.hex_46.hex_9c.Thm_GlobalTheory_CompanionTheory_RswCellInv_continuous_density
import Theorems.hex_80.hex_b9.Thm_GlobalTheory_CompanionTheory_RswCellInv_continuous_smul_quot
import Theorems.hex_ef.hex_81.Thm_P2M_GlobalTheory_CompanionTheory_RswCellInv_compact_quot__735a4ee0027b
import Theorems.hex_16.hex_94.Thm_GlobalTheory_CompanionTheory_RswCellInv_integral_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswCellInv
open PositivityTheory.Rg.Rsw.Cell
variable {G : Type} [Group G] [TopologicalSpace G]
variable [IsTopologicalGroup G]
namespace GlobalTheory.CompanionTheory.RswCellInv
theorem _root_.solution [T2Space G] [SecondCountableTopology G] (P : Subgroup G) [MeasurableSpace (G ⧸ P)]
    [BorelSpace (G ⧸ P)] (h : G → ℝ) (mu : (G → ℂ) → ℂ) (S : Setup P h mu) (ν : Measure (G ⧸ P))
    (hR : Repr P h mu ν) (x : G) (hx : Inv P h mu x) :
    (ν.withDensity fun q => ENNReal.ofReal (h (rp q * x) / h (rp q))).map (fun q => x⁻¹ • q) = ν := by
  have : IsClosed (P : Set G) := S.closed
  have : CompactSpace (G ⧸ P) := compact_quot' S.cocpt
  have : IsFiniteMeasure ν := hR.1
  have hj := continuous_density S x
  have hsm := continuous_smul_quot (P := P) x⁻¹
  have hjm : Measurable fun q : G ⧸ P => ENNReal.ofReal (h (rp q * x) / h (rp q)) :=
    ENNReal.measurable_ofReal.comp hj.measurable
  have hjnn : ∀ q : G ⧸ P, 0 ≤ h (rp q * x) / h (rp q) := fun q => (div_pos (S.pos _) (S.pos _)).le
  have hfin : IsFiniteMeasure (ν.withDensity fun q => ENNReal.ofReal (h (rp q * x) / h (rp q))) :=
    isFiniteMeasure_withDensity_ofReal
      (hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
  have hfin' : IsFiniteMeasure
      ((ν.withDensity fun q => ENNReal.ofReal (h (rp q * x) / h (rp q))).map (fun q => x⁻¹ • q)) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hsm.aemeasurable f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hjm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have := integral_translate S hR hx f.continuous
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [ENNReal.toReal_ofReal (hjnn q), smul_eq_mul]
end GlobalTheory.CompanionTheory.RswCellInv
