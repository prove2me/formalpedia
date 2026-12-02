-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.model_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T17:28:20.47208+00:00
-- url     : https://prove2.me/submissions/34637234-137b-453c-888b-554339345d17

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_95.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetSystemInjectiveExtensionStatement
import Definitions.hex_09.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetSystemScalarTowerExtStatement
import Definitions.hex_ec.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PmExactnessOfExPStatement
import Definitions.hex_c6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExPOfCompatibleEquivStatement
import Definitions.hex_a6.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormsBasisStatement
import Definitions.hex_58.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeFormsMapInjectiveStatement
import Definitions.hex_f9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpanStatement
import Definitions.hex_60.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImageStatement
import Definitions.hex_2b.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartEmptyBaseChangeStatement
import Definitions.hex_b3.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartSingletonBaseChangeStatement
import Definitions.hex_1a.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartExtendBaseChangeStatement
import Definitions.hex_1a.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartBaseChangeMapUniqueStatement
import Definitions.hex_45.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChangeStatement
import Definitions.hex_52.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTheta
import Theorems.hex_2a.hex_a7.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_Tset_ne_univ
import Theorems.hex_47.hex_46.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_cone_ideal_map_mono
import Theorems.hex_b2.hex_f2.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_incl_comp
import Theorems.hex_1e.hex_81.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_omMap_comp
import Theorems.hex_a3.hex_ea.Thm_GlobalTheory_T_cone_forms_map_injective
import Theorems.hex_a8.hex_67.Thm_GlobalTheory_T_finset_system_injective_extension
import Theorems.hex_53.hex_9e.Thm_GlobalTheory_T_monomial_form_in_relative_image
import Theorems.hex_7e.hex_4d.Thm_GlobalTheory_T_monomial_forms_basis
import Theorems.hex_7a.hex_05.Thm_GlobalTheory_T_relative_forms_map_mem_span
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution (a : ℕ) : ExP (fun S : Finset (Fin d) => relOm K (I0 n K S) a)
    (fun {S T} h => relMap (incl (cone_mono h)) (cone_ideal_map_mono (S := S) (T := T) h) a) := by
  obtain ⟨b, hb⟩ := GlobalTheory.T.monomial_forms_basis (K := K) (n := n) (d := d) a
  refine GlobalTheory.T.finset_system_injective_extension (K := K) b (fun p => good p.1 p.2.1) (fun p => Tset p.1 p.2.1) (fun p h => Tset_ne_univ _ _ h) _ _
    (fun S => ((omMap (K := K) (incl (le_top : (cone S : AddSubmonoid (Gam n d)) ≤ ⊤)) a).toAddMonoidHom).comp
      (relOm K (I0 n K S) a).subtype.toAddMonoidHom) ?_ ?_ ?_
  · intro S x y hxy
    exact Subtype.ext (GlobalTheory.T.cone_forms_map_injective S a hxy)
  · intro S S' h x
    change omMap _ a (omMap _ a (x : Om K (R0 K n d S) a)) = omMap _ a (x : Om K (R0 K n d S) a)
    rw [omMap_comp, incl_comp]
  · intro S w
    have hset : (b '' {l | good l.1 l.2.1 ∧ Tset l.1 l.2.1 ⊆ S}) =
        {w | ∃ (g : Gam n d) (D : {D : Finset (E n d) // D.card = a}), good g D.1 ∧ Tset g D.1 ⊆ S ∧ w = monW K g D} := by
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, p.2, hp.1, hp.2, hb p⟩
      · rintro ⟨g, D, h1, h2, rfl⟩
        exact ⟨(g, D), ⟨h1, h2⟩, hb _⟩
    rw [hset]
    constructor
    · rintro ⟨x, rfl⟩
      exact GlobalTheory.T.relative_forms_map_mem_span S a _ x.2
    · intro hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨g, D, h1, h2, rfl⟩ := hw
        obtain ⟨ω, hω, e⟩ := GlobalTheory.T.monomial_form_in_relative_image (K := K) S a g D h1 h2
        exact ⟨⟨ω, hω⟩, e⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨x', rfl⟩ := hx
        obtain ⟨y', rfl⟩ := hy
        exact ⟨x' + y', map_add _ _ _⟩
      | smul c x _ hx =>
        obtain ⟨x', rfl⟩ := hx
        exact ⟨c • x', map_smul (omMap (K := K) (incl (le_top : (cone S : AddSubmonoid (Gam n d)) ≤ ⊤)) a) c _⟩
end GlobalTheory.CompanionTheory.SurjectionOntoH4
