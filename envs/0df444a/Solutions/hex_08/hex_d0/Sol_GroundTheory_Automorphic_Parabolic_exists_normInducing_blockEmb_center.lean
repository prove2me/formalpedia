-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_normInducing_blockEmb_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:42:33.648124+00:00
-- url     : https://prove2.me/submissions/2b068721-9de2-4799-a05c-d62a2b0738dc

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj
import Theorems.hex_48.hex_b8.Thm_GroundTheory_Automorphic_Parabolic_coe_blockEmb_apply_of_scalar
import Theorems.hex_ff.hex_e7.Thm_GroundTheory_Automorphic_Parabolic_levJacquetAction_mk
import Theorems.hex_c1.hex_2a.Thm_GroundTheory_Automorphic_Parabolic_leviProj_apply
import Theorems.hex_87.hex_9c.Thm_GroundTheory_Automorphic_Parabolic_mem_center_levi_of_diagonal
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_5c.hex_26.Thm_GroundTheory_Automorphic_exists_central_character
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (levi F n β) W) {w : Equiv.Perm (Fin n)}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution [σ.IsIrreducible] (hσ : IsSmooth σ)
    (hinc : ∀ a b, β (w a) = β (w b) → δ a = δ b) {a : Set.range δ}
    {z : GL (Fin (blockSize δ a)) F} (hz : z ∈ Subgroup.center (GL (Fin (blockSize δ a)) F))
    (hmem : blockEmb F δ a z ∈ cellLeviSub F β δ w) :
    ∃ c : ℂ, ∀ v, normInducing σ δ w ⟨blockEmb F δ a z, hmem⟩ v = c • v := by
  classical
  obtain ⟨s, hs⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
  have hz' := coe_blockEmb_apply_of_scalar (F := F) (a := a) (z := z) (s := s) hs.symm
  set d : Fin n → F := fun i => if blockOf δ i = a then s else 1 with hd_def
  set b : cellLeviSub F β δ w := ⟨blockEmb F δ a z, hmem⟩
  set x : levi F n β := leviInfIncl β (δ ∘ ⇑w⁻¹) (cellInnerHom β δ w (cellLeviSubIncl F β δ w b))
  have hx : ((x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = diagonal fun r => d (w⁻¹ r) := by
    ext r c
    show ((leviProj F n β _ : levi F n β) : GL (Fin n) F) r c = _
    rw [leviProj_apply]
    split_ifs with hrc
    · show ((permGL F w * ((blockEmb F δ a z : levi F n δ) : GL (Fin n) F) * (permGL F w)⁻¹ :
        GL (Fin n) F) : Matrix (Fin n) (Fin n) F) r c = _
      rw [permGL_conj_apply, hz', diagonal_apply, diagonal_apply]
      simp only [EmbeddingLike.apply_eq_iff_eq]
    · have hne : r ≠ c := fun h => hrc (h ▸ rfl)
      rw [diagonal_apply_ne _ hne]
  have hdc : ∀ r c, β r = β c → d (w⁻¹ r) = d (w⁻¹ c) := by
    intro r c hrc
    have h1 : δ (w⁻¹ r) = δ (w⁻¹ c) := hinc _ _ (by simpa using hrc)
    have h2 : blockOf δ (w⁻¹ r) = blockOf δ (w⁻¹ c) := Subtype.ext h1
    simp only [hd_def, h2]
  obtain ⟨cσ, hcσ⟩ := exists_central_character hσ (mem_center_levi_of_diagonal x _ hx hdc)
  refine ⟨normLeviParSqrtModular F δ (β ∘ w) (cellLeviSubIncl F β δ w b) *
    (normLeviParInvSqrtModular F β (δ ∘ ⇑w⁻¹) (cellInnerHom β δ w (cellLeviSubIncl F β δ w b)) *
      cσ), fun v => ?_⟩
  obtain ⟨u, rfl⟩ := Representation.Coinvariants.mk_surjective _ v
  simp only [normInducing, innerJacquetRep, twist_apply, MonoidHom.coe_comp, Function.comp_apply,
    levJacquetAction_mk]
  rw [show σ (leviInfIncl β (δ ∘ ⇑w⁻¹) (cellInnerHom β δ w (cellLeviSubIncl F β δ w b))) u =
    cσ • u from hcσ u, map_smul, smul_smul, smul_smul]
  simp only [mul_assoc]
  rfl
end GroundTheory.Automorphic.Parabolic
