-- Prove2me | solution 1 for GroundTheory.LocalField.apply_val_of_mk_eq_localReciprocityLimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:29:51.876673+00:00
-- url     : https://prove2.me/submissions/ae1b53f3-0a58-47aa-9c95-32db5a9b7318

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Theorems.hex_97.hex_46.Thm_GroundTheory_LocalField_localReciprocity_symm_lubinTateField
import Theorems.hex_ef.hex_f8.Thm_GroundTheory_LocalField_FormalGroup_lubinTateGalPointMap_val
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_76.hex_bc.Thm_GroundTheory_LocalField_exists_lubinTate_action
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units
import Theorems.hex_4c.hex_d5.Thm_GroundTheory_LocalField_lubinTateField_mul_comm
import Theorems.hex_b9.hex_a8.Thm_GroundTheory_LocalField_of_abelianRestrict_localReciprocityLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk



set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
include hf
namespace GroundTheory.LocalField
theorem _root_.solution {n : ℕ} (hn : 0 < n) (u : 𝒪[K]ˣ) (k : ℤ)
    {g : Ω ≃ₐ[K] Ω}
    (hg : (g : TopologicalAbelianization (Ω ≃ₐ[K] Ω)) =
      localReciprocityLimit K Ω (unitUniformizerPow hπ u k))
    {x : IdealPoint Ω (lubinTateFormalGroup hπ hf)} (hx : x ∈ lubinTateTorsion Ω hf n) :
    g x.val = (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) • x).val := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  set L := lubinTateField Ω hπ hf n
  have : IsMulCommutative (L ≃ₐ[K] L) := ⟨⟨lubinTateField_mul_comm hπ hf n⟩⟩
  obtain ⟨τ, hτd, hτ⟩ := exists_lubinTate_action (Ω := Ω) hπ hf hn u k
  have h2 := of_abelianRestrict_localReciprocityLimit L (unitUniformizerPow hπ u k)
  rw [← hg, abelianRestrict_mk, localReciprocity_symm_lubinTateField hπ hf hn u k hτd hτ] at h2
  have h3 := (bijective_abelianizationOf L).1 h2
  have hxL := val_mem_lubinTateField hπ hf hx
  have e := congrArg IdealPoint.val (hτ x hx)
  rw [lubinTateGalPointMap_val] at e
  rw [← e]
  have c1 := AlgEquiv.restrictNormal_commutes g L ⟨x.val, hxL⟩
  have c2 := AlgEquiv.restrictNormal_commutes τ L ⟨x.val, hxL⟩
  rw [h3] at c1
  exact c1.symm.trans c2
end GroundTheory.LocalField
