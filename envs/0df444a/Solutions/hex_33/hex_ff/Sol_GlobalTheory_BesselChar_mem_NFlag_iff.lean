-- Prove2me | solution 1 for GlobalTheory.BesselChar.mem_NFlag_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:27:27.322483+00:00
-- url     : https://prove2.me/submissions/99aab3c8-1835-4316-a3dd-737f8391b339

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_e1.hex_3a.Thm_GlobalTheory_BesselChar_unip_one
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_a1.hex_92.Thm_GlobalTheory_BesselChar_mulVec_map
import Theorems.hex_2d.hex_12.Thm_GlobalTheory_BesselChar_ker_baseChange
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_8c.hex_40.Thm_GlobalTheory_BesselChar_subOne_vec
import Theorems.hex_06.hex_b7.Thm_GlobalTheory_BesselChar_subOne_cols
import Theorems.hex_7a.hex_1a.Thm_GlobalTheory_BesselChar_perpMat_rightInv
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {D : D7}
local infixl:70 " *ₘ " => HMul.hMul
namespace GlobalTheory.BesselChar
theorem _root_.solution (B : HSp D) {ρ : ℕ} (e : Matrix (Fin B.rank) (Fin ρ) D.host.E)
    (he : LinearIndependent D.host.E e.transpose) (g : GA D B) :
    g ∈ NFlag B e ↔ Unip (e.map (incA D)) ((perpMat B e).map (incA D)) (Formalism.L2.Theta.mt B g) := by
  constructor
  · intro hg
    unfold NFlag at hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨h1, h2⟩ := hg
      choose a ha0 ha using h1
      obtain ⟨G, hG⟩ := perpMat_rightInv B e he
      refine ⟨⟨(Matrix.of a)ᵀ, fun j i hij => ha0 i j hij, (subOne_cols B e g a).1 ha⟩, fun y hy => ?_⟩
      obtain ⟨c, hc⟩ := ker_baseChange (incA D) (perpMat B e) G hG (e.map (incA D)) (subOne B g) h2 y hy
      exact ⟨c, (subOne_vec B g y _).1 hc⟩
    | one => rw [mt_one]; exact unip_one _ _
    | mul g h _ _ hg hh => rw [mt_mul]; exact hg.mul hh
    | inv g _ hg => exact hg.inv (mt_inv_mul B g)
  · rintro ⟨⟨T, hT, h1⟩, h2⟩
    refine Subgroup.subset_closure ⟨fun i => ⟨fun j => T j i, fun j hij => hT j i hij, ?_⟩, fun x hx => ?_⟩
    · exact (subOne_cols B e g (fun i j => T j i)).2 h1 i
    · obtain ⟨a, ha⟩ := h2 (ratV x) (by
        have := mulVec_map (incA D) (perpMat B e) x
        rw [hx] at this
        refine this.trans ?_
        funext i
        exact map_zero _)
      exact ⟨a, (subOne_vec B g _ _).2 ha⟩
end GlobalTheory.BesselChar
