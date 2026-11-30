-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUnit.iwahoriU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:36:36.864778+00:00
-- url     : https://prove2.me/submissions/d364b9df-dcd9-452a-835e-66346abf4ef5

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
import Theorems.hex_2f.hex_64.Thm_GlobalTheory_CompanionTheory_IwUnit_norm_subgroupOf
import Theorems.hex_ab.hex_ee.Thm_GlobalTheory_CompanionTheory_IwUnit_isCompact_IwU
import Theorems.hex_43.hex_8a.Thm_GlobalTheory_CompanionTheory_IwUnit_desc_low
import Theorems.hex_e9.hex_46.Thm_GlobalTheory_CompanionTheory_IwUnit_desc_up
import Theorems.hex_5d.hex_08.Thm_GlobalTheory_CompanionTheory_IwGLV_fact_low
import Theorems.hex_34.hex_7f.Thm_GlobalTheory_CompanionTheory_IwGLV_fact_up
import Theorems.hex_e8.hex_54.Thm_GlobalTheory_CompanionTheory_IwGLV_isClosed_btSub
import Theorems.hex_51.hex_8a.Thm_GlobalTheory_CompanionTheory_IwGLV_isClosed_triSub
import Theorems.hex_13.hex_6d.Thm_GlobalTheory_CompanionTheory_IwGLV_isOpen_IwGL
import Theorems.hex_65.hex_02.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_diagSub
import Theorems.hex_0a.hex_bd.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_lowSub
import Theorems.hex_61.hex_24.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_upSub
import Theorems.hex_c1.hex_09.Thm_GlobalTheory_CompanionTheory_IwGLV_norm_tri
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
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
namespace GlobalTheory.CompanionTheory.IwUnit
theorem _root_.solution : PositivityTheory.SphericalProduct.IwahoriU := by
  intro L _ _ _ ϖ σ q h n
  have hϖ := h.2.2.2.1
  have cN : IsClosed ((upSub : Subgroup (GL (Fin n) L)) : Set (GL (Fin n) L)) := isClosed_triSub _ _
  have cNm : IsClosed ((lowSub : Subgroup (GL (Fin n) L)) : Set (GL (Fin n) L)) := isClosed_triSub _ _
  have cT' : IsClosed ((diagSub : Subgroup (GL (Fin n) L)) : Set (GL (Fin n) L)) :=
    (isClosed_btSub _).inter (isClosed_btSub _)
  refine ⟨{ N := upSub.subgroupOf (GU σ n), Nm := lowSub.subgroupOf (GU σ n),
            T := diagSub.subgroupOf (GU σ n), J := IwU σ n
            isOpen_J := isOpen_IwGL.preimage continuous_subtype_val
            isCompact_J := isCompact_IwU h
            isClosed_N := cN.preimage continuous_subtype_val
            isClosed_Nm := cNm.preimage continuous_subtype_val
            isClosed_alt := cT'.preimage continuous_subtype_val
            norm_N := fun t ht => norm_subgroupOf (norm_tri _ (Subgroup.mem_subgroupOf.1 ht).1)
            norm_Nm := fun t ht => norm_subgroupOf (norm_tri _ (Subgroup.mem_subgroupOf.1 ht).2)
            fact_low := fun x hx => desc_low hϖ hx
            fact_up := fun x hx => desc_up hϖ hx },
    rfl, fun g => Subgroup.mem_subgroupOf.trans mem_upSub,
    fun g => Subgroup.mem_subgroupOf.trans mem_lowSub,
    fun g => Subgroup.mem_subgroupOf.trans mem_diagSub⟩
end GlobalTheory.CompanionTheory.IwUnit
