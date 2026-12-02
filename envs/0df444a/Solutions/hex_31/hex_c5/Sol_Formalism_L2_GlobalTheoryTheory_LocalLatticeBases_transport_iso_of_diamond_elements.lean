-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.transport_iso_of_diamond_elements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:11:41.062177+00:00
-- url     : https://prove2.me/submissions/4ec48878-a652-4494-a590-c7a80464eacf

import Definitions.hex_40.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionRightTranslateDiamond
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Theorems.hex_c8.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_forms_from_adelic_function
import Theorems.hex_dc.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_inner_product_translate_eq
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.DIV
open Formalism.GradedWeylDivisibility (blockAct)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 1000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (hE : DiamondElementsExist Tf) : Formalism.MainNotions.product_first_zeroth_parts.TrIso D u := by
  intro i hi v c φ hφ ψ hψ
  obtain ⟨g, hg, hval⟩ := forms_from_adelic_function Tf i hi φ hφ
  obtain ⟨h, hh, hvalψ⟩ := forms_from_adelic_function Tf i hi ψ hψ
  have hgA := (Submodule.mem_inf.1 hg).1
  have hhA := (Submodule.mem_inf.1 hh).1
  refine ⟨fun x hx1 => ?_, fun gg hgg => ?_, fun a => ?_⟩
  · obtain ⟨z, rfl⟩ := (Tf.lv i hi).pr_surj v c x
    obtain ⟨γ, η, κ, -, hmul, -, -, -, hT⟩ := Tf.up i hi v c z hx1
    rw [hval, hvalψ, hT g hgA, hT h hhA]
    exact inner_product_translate_eq Tf i hi c _ γ.1 γ.2 _ _ κ⁻¹
      (by rw [Subgroup.coe_mul, InvMemClass.coe_inv, hmul, mul_inv_cancel_right]) hg hh
  · obtain ⟨γ, η, κ, -, hmul, -, -, hT⟩ := Tf.dn i hi v c gg hgg
    rw [hval, hvalψ, hT g hgA, hT h hhA]
    exact inner_product_translate_eq Tf i hi c _ γ.1 γ.2 _ _ κ⁻¹
      (by rw [Subgroup.coe_mul, InvMemClass.coe_inv, hmul, mul_inv_cancel_right]) hg hh
  · obtain ⟨k, hk, δ, hδ⟩ := hE i hi v a
    have hq := (Tf.val i hi).dil v a k hk c δ hδ
    obtain ⟨hh', hhm, kk, hkm, heq⟩ := (DoubleCoset.eq _ _ _ _).1 hq
    obtain ⟨γ, hγ, hγe⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hhm)
    have hkU : kk.1 ∈ (Tf.cls i hi).lev.U := Subgroup.mem_subgroupOf.1 hkm
    rw [hval, hvalψ, (Tf.val i hi).dilT v a k hk c δ hδ g hgA, (Tf.val i hi).dilT v a k hk c δ hδ h hhA]
    exact inner_product_translate_eq Tf i hi c _ γ hγ _ _ ⟨kk.1, hkU⟩
      (by rw [heq, Subgroup.coe_mul, Subgroup.coe_mul, ← hγe]) hg hh
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
