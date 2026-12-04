-- Prove2me | solution 1 for CompanionTheory.RgGu.NR.BoundB.hfixH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:38:05.958967+00:00
-- url     : https://prove2.me/submissions/263527f9-5fdc-4848-9b6a-d09302e9cb40

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_3a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfFixedMemSpanTranslates
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Mathlib
import Definitions.hex_3b.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenvectorLiftOfSurjectionStatement
import Definitions.hex_b5.hex_d0.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_BoundB
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_12.hex_6c.Thm_GlobalTheory_HeckeAvg_mem_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel Matrix
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.BoundB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]
namespace CompanionTheory.RgGu.NR.BoundB
theorem _root_.solution (π : Representation ℂ G X) (K : Subgroup G) (Z : G) (x : X) (hx : ∀ κ ∈ K, π κ x = x)
    (h : K) (hh : h ∈ (K.map (MulAut.conj Z).toMonoidHom).subgroupOf K) :
    π (h : G) (π Z x) = π Z x := by
  have hm' : Z⁻¹ * (h : G) * Z ∈ K := GlobalTheory.HeckeAvg.mem_conj.1 hh
  have e : (h : G) * Z = Z * (Z⁻¹ * (h : G) * Z) := by group
  calc π (h : G) (π Z x) = π ((h : G) * Z) x := by rw [map_mul]; rfl
    _ = π (Z * (Z⁻¹ * (h : G) * Z)) x := by rw [e]
    _ = π Z (π (Z⁻¹ * (h : G) * Z) x) := by rw [map_mul]; rfl
    _ = π Z x := by rw [hx _ hm']
end CompanionTheory.RgGu.NR.BoundB
