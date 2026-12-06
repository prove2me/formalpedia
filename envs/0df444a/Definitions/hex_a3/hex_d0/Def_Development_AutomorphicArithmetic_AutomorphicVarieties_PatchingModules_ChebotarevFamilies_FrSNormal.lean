-- Prove2me | Definitions.hex_a3.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_FrSNormal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_FrSNormal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T21:20:04.428485+00:00
-- url     : https://prove2.me/theorems/a3d0f35d-8a35-5a62-964b-190e17a86503
-- title:
--   Fr SNormal
-- statement:
--   Definitions and structural lemmas for Fr SNormal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ChebotarevFamilies/FrSNormal.lean

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa.FrattiniSubgroup
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
def frS (l : ℕ) (K : Subgroup Γ) : Subgroup Γ :=
  (⨅ φ : {φ : K →* Multiplicative (ZMod l) // IsOpen (φ.ker : Set K)}, φ.1.ker).map K.subtype
theorem frS_normal (l : ℕ) (K : Subgroup Γ) [hK : K.Normal] : (frS l K).Normal := by
  constructor
  intro x hx g
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hx
  let c : K →* K := (MulAut.conjNormal g).toMonoidHom
  have hc : ∀ y : K, (c y : Γ) = g * y * g⁻¹ := fun y => MulAut.conjNormal_apply g y
  have hcc : Continuous c := by
    have h1 : Continuous fun y : K => g * (y : Γ) * g⁻¹ :=
      (continuous_const.mul continuous_subtype_val).mul continuous_const
    have h2 := h1.subtype_mk (fun y => hK.conj_mem y y.2 g)
    convert h2 using 1
    funext y
    exact Subtype.ext (hc y)
  refine Subgroup.mem_map.mpr ⟨c k, ?_, hc k⟩
  rw [Subgroup.mem_iInf] at hk ⊢
  intro ψ
  have hφ : IsOpen ((ψ.1.comp c).ker : Set K) := by
    show IsOpen (c ⁻¹' (ψ.1.ker : Set K))
    exact ψ.2.preimage hcc
  exact hk ⟨ψ.1.comp c, hφ⟩
theorem frS_open (l : ℕ) (h : PhiCond Γ l) (K : Subgroup Γ) (hK : IsOpen (K : Set Γ)) :
    IsOpen (frS l K : Set Γ) := by
  haveI := h K hK
  unfold frS
  rw [Subgroup.coe_map, Subgroup.coe_iInf]
  exact hK.isOpenMap_subtype_val _ (isOpen_iInter_of_finite fun φ => φ.2)
def fr (l : ℕ) (h : PhiCond Γ l) (K : OpenNormalSubgroup Γ) : OpenNormalSubgroup Γ where
  toSubgroup := frS l K.toSubgroup
  isOpen' := frS_open l h _ K.isOpen
  isNormal' := frS_normal l _
end UpperTheory.V.Pa.FrattiniSubgroup


