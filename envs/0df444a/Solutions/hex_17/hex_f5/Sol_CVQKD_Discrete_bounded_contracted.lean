-- Prove2me | solution 1 for CVQKD.Discrete.bounded_contracted
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:12.022702+00:00
-- url     : https://prove2.me/submissions/61a82c8b-029b-4bd5-a889-c2755cf4426d

import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_82.hex_91.Def_CVQKD_Discrete_Assembly_Measurable
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem solution [SFinite μ] (L : Levels m →L[ℂ] Levels m)
    {B : X → CanonicalCopy n →L[ℂ] CanonicalCopy n} (hb : AEStronglyMeasurable B μ)
    (hc : ∀ x, ‖B x‖ ≤ 1) {F : X → Wave n} (hf : boundedRows μ L F) :
    boundedRows μ L (contractWave B F) := by
  obtain ⟨hm,c,he⟩ := hf
  constructor
  · have hh : Continuous (fun p : (CanonicalCopy n →L[ℂ] CanonicalCopy n) ×
        (Space (Fin n) →L[ℂ] CanonicalCopy n) => p.1 ∘L p.2) := by fun_prop
    exact hh.comp_aestronglyMeasurable (hb.comp_fst.prodMk hm)
  · refine ⟨c,?_⟩
    filter_upwards [he] with x hx
    intro U r y
    rw [contractRow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (((B x).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hc x))) 2).trans (hx U r y)
