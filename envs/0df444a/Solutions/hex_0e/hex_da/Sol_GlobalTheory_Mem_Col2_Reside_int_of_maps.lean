-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Reside.int_of_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T13:18:29.333697+00:00
-- url     : https://prove2.me/submissions/cfb37da8-d7a7-4f0e-ade6-48497f1c69d1

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Theorems.hex_ab.hex_41.Thm_GlobalTheory_Mem_Col2_Reside_mem_dual
import Theorems.hex_a9.hex_e6.Thm_GlobalTheory_Mem_Col2_Reside_mem_base
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_Col_BasePi_coe_ne_zero
import Theorems.hex_6e.hex_a2.Thm_Formalism_L2_Col_rll_dualV_eq
import Theorems.hex_f7.hex_31.Thm_Formalism_L2_Col_rll_incl_int
import Theorems.hex_44.hex_20.Thm_Formalism_L2_Col_rll_mulVec_single
import Theorems.hex_0a.hex_15.Thm_Formalism_L2_Col_rll_pinv_mul
import Theorems.hex_a7.hex_1e.Thm_Formalism_L2_Col_rll_single_mem_Sh
import Theorems.hex_0c.hex_e8.Thm_Formalism_L2_Herm_mem_dual
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Reside
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
namespace GlobalTheory.Mem.Col2.Reside
theorem _root_.solution {g : GL (Fin n) Rv}
    (H1 : ∀ z ∈ latS (F := F) (v.adicCompletion F) 𝒪v (baseLb E n ST), (g : Matrix (Fin n) (Fin n) Rv) *ᵥ z ∈
      latS (F := F) (v.adicCompletion F) 𝒪v (baseLb E n ST))
    (H2 : ∀ z ∈ baseDualV hc n ST v, (g : Matrix (Fin n) (Fin n) Rv) *ᵥ z ∈ baseDualV hc n ST v) (i j : Fin n) :
    (g : Matrix (Fin n) (Fin n) Rv) i j ∈ 𝒪v := by
  by_cases hi : i = lastIdx n
  · subst hi
    have hz : (Pi.single j (ιv pE) : Fin n → Rv) ∈ latS (F := F) (v.adicCompletion F) 𝒪v (baseLb E n ST) := by
      rw [mem_base n v h]
      refine ⟨fun i _ => ?_, ?_⟩
      · by_cases hi : i = j
        · subst hi; rw [Pi.single_eq_same]; exact rll_incl_int v π
        · rw [Pi.single_eq_of_ne hi]; exact zero_mem _
      · by_cases hj : lastIdx n = j
        · subst hj
          rw [Pi.single_eq_same, ← map_mul, inv_mul_cancel₀ h.coe_ne_zero, map_one]; exact one_mem _
        · rw [Pi.single_eq_of_ne hj, mul_zero]; exact zero_mem _
    have h2 := ((mem_base n v h _).1 (H1 _ hz)).2
    rwa [rll_mulVec_single, mul_comm _ (ιv pE), rll_pinv_mul v h] at h2
  · have hz : (Pi.single j 1 : Fin n → Rv) ∈ baseDualV hc n ST v := by
      rw [rll_dualV_eq hc n v h]; exact rll_single_mem_Sh n v h j
    have h2 := ((mem_dual hc n v h _).1 (H2 _ hz)).1 i hi
    rwa [rll_mulVec_single, mul_one] at h2
end GlobalTheory.Mem.Col2.Reside
