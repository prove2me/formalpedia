-- Prove2me | solution 1 for GlobalTheory.CuspRep.CuspidalL2GL.L2cusp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:19:54.974011+00:00
-- url     : https://prove2.me/submissions/aa9f124e-f3a8-4e7a-bdcc-7de9e7d8e794

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Theorems.hex_db.hex_0b.Thm_GlobalTheory_CuspRep_CuspidalL2GL_leftInv_of_mem_cuspCont
import Theorems.hex_d4.hex_94.Thm_GlobalTheory_CuspRep_CuspidalL2GL_memL2_of_ae_eq
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.OpTrace GlobalTheory.IdeleCovolume GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (μ : Measure (GA E a))
variable {μ} {φ : GA E a → ℂ} {V : Submodule ℂ (Sm E a)} {F : L2 (latticeGL E a) μ}
variable [μ.IsMulLeftInvariant]
namespace GlobalTheory.CuspRep.CuspidalL2GL
theorem _root_.solution {U : Submodule ℂ (L2 (latticeGL E a) μ)} (hU : IsClosed (U : Set (L2 (latticeGL E a) μ)))
    (h : ∀ φ ∈ cuspCont E a, ∀ h : MemL2Quotient (latticeGL E a) μ φ, h.toL2 ∈ U) : L2cusp μ ≤ U := by
  refine Submodule.topologicalClosure_minimal _ ?_ hU
  rintro F ⟨φ, hφ, e⟩
  have h2 := memL2_of_ae_eq (leftInv_of_mem_cuspCont hφ) e
  exact l2DiscreteQuotient_ext_iff_lift_ae_eq.2 (h2.lift_toL2_ae_eq.trans e.symm) ▸ h φ hφ h2
end GlobalTheory.CuspRep.CuspidalL2GL
