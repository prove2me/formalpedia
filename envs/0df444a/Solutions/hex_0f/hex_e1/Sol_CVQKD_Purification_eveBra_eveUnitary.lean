-- Prove2me | solution 1 for CVQKD.Purification.eveBra_eveUnitary
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:07.242339+00:00
-- url     : https://prove2.me/submissions/7a772a84-5b33-4539-85b6-96e0ca9e7b71

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase

noncomputable section

/-! Full countable pure-state marginals and their exact optical resolution.
All occupation indices are retained. The marginal is constructed by the
existing positive density integral in ambient bounded operators. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
open scoped CVQKD.Purification.LocalInst_CVQKD_Purification_PureMarginals
omit [Fintype M] [DecidableEq M] [SeparableSpace E]

theorem solution (V : Space M ≃ₗᵢ[ℂ] Space M)
    (x : Space M) (ψ : EveSpace (Occupation M) E) :
    eveBra x (eveUnitary V ψ) = eveBra (V.symm x) ψ := by
  apply ext_inner_left ℂ
  intro e
  simp only [eveBra, ContinuousLinearMap.adjoint_inner_right, eveKet_apply]
  have he : eveProduct x e = eveUnitary V (eveProduct (V.symm x) e) := by
    rw [eveUnitary_product, V.apply_symm_apply]
  rw [he]
  exact (eveUnitary (E := E) V).inner_map_map _ _
