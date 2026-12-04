-- Prove2me | solution 1 for GlobalTheory.MtIn.exists_lvlForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:28:26.635612+00:00
-- url     : https://prove2.me/submissions/0d224895-1542-4e07-9529-c9eab87834ec

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_4d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtLvlFormMemCutSp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_05.hex_ec.Thm_Formalism_L2_DIV_CSD_I_actMat
import Theorems.hex_e6.hex_b9.Thm_Formalism_L2_DIV_CSD_I_apply
import Theorems.hex_d1.hex_75.Thm_Formalism_L2_DIV_image_idempotent_spec
import Theorems.hex_7c.hex_fd.Thm_Formalism_L2_DIV_level_part_spec
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MtIn
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : CSD K} {G₀ : Type} [Group G₀] [Fintype G₀]
  {act : Representation K G₀ S.Forms} {P : Subgroup G₀} {ψ : P →* Kˣ}
namespace GlobalTheory.MtIn
theorem _root_.solution (f : S.Forms) (hf : ∀ p : P, act (p : G₀) f = ((ψ p : Kˣ) : K) • f) :
    ∃ x, lvlForm S act P ψ x = f := by
  have hI : Function.Injective S.I := by
    intro a b h
    rw [CSD.I_apply, CSD.I_apply] at h
    exact S.basis.equivFun.symm.injective (Subtype.ext h)
  have hzf : S.basis.equivFun.symm (S.basis.equivFun f) = f := S.basis.equivFun.symm_apply_apply f
  have hz : ∀ p : P, (S.actMat act (p : G₀)).mulVec (S.basis.equivFun f) =
      ((ψ p : Kˣ) : K) • S.basis.equivFun f := by
    intro p
    apply hI
    rw [S.I_actMat act (p : G₀) _, map_smul, CSD.I_apply, hzf, hf p]
    rfl
  have h1 : S.basis.equivFun f ∈ LinearMap.range (imE (S.gaMat act (lvlIdem P ψ))).mulVecLin := by
    rw [(image_idempotent_spec K S.dim (S.gaMat act (lvlIdem P ψ))).2, level_part_spec K S G₀ act P ψ]
    exact hz
  obtain ⟨x, hx⟩ := h1
  refine ⟨x, ?_⟩
  have hx' : (S.lvlE act P ψ).mulVec x = S.basis.equivFun f := hx
  show S.basis.equivFun.symm ((S.lvlE act P ψ).mulVec x) = f
  rw [hx', hzf]
end GlobalTheory.MtIn
