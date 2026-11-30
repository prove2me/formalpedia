-- Prove2me | solution 1 for GlobalTheory.HeckeGal.IsAlgPos.eq_infPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:39:16.413139+00:00
-- url     : https://prove2.me/submissions/0250da67-ef33-4160-ba63-2f6191f2b7dc

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenConnectedComponentOfOneInf
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_99.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceEqOfContEmbCompEq
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Theorems.hex_d4.hex_06.Thm_GlobalTheory_HeckeGal_continuous_inlInf
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_HeckeGal_infDiag_eq
import Theorems.hex_45.hex_19.Thm_GlobalTheory_HeckeGal_denseRange_units_inf
import Theorems.hex_6b.hex_ac.Thm_GlobalTheory_HeckeGal_exists_infPow_hom
import Theorems.hex_b4.hex_86.Thm_GlobalTheory_HeckeGal_infPow_diagUnits
import Theorems.hex_08.hex_e2.Thm_GlobalTheory_HeckeGal_isOpen_connectedComponentOfOne_inf
import Theorems.hex_a4.hex_18.Thm_GlobalTheory_HeckeGal_pos_of_mem_connectedComponentOfOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.HeckeGal
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HeckeGal
namespace IsAlgPos
theorem _root_.solution {χ : HChar E} {n : (E →+* ℂ) → ℤ} (h : IsAlgPos χ n) {x : Ideles E}
    (hx : x ∈ infConn E) : ((χ.1 x : ℂˣ) : ℂ) = infPow n x := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨f, hf, hfe⟩ := exists_infPow_hom E n
  have hcl : IsClosed {y : (InfiniteAdeleRing E)ˣ | χ.1 (inlInf E y) = f (inlInf E y)} :=
    isClosed_eq (χ.2.1.comp continuous_inlInf) (hf.comp continuous_inlInf)
  have hmem := (denseRange_units_inf E).open_subset_closure_inter (isOpen_connectedComponentOfOne_inf E) hy
  have : y ∈ {y : (InfiniteAdeleRing E)ˣ | χ.1 (inlInf E y) = f (inlInf E y)} := by
    refine closure_minimal ?_ hcl hmem
    rintro _ ⟨hk, k, rfl⟩
    apply Units.ext
    show ((χ.1 (inlInf E _) : ℂˣ) : ℂ) = ((f (inlInf E _) : ℂˣ) : ℂ)
    rw [hfe, ← infDiag_eq]
    have h1 := h k (pos_of_mem_connectedComponentOfOne E k hk)
    rw [← infPow_diagUnits E n k] at h1
    refine Eq.trans h1 ?_
    rw [infDiag_eq]
    rfl
  rw [← hfe]
  exact congrArg Units.val this
end IsAlgPos
end GlobalTheory.HeckeGal
