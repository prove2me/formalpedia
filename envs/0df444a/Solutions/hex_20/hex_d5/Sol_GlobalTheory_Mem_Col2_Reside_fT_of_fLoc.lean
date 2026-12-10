-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Reside.fT_of_fLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T15:18:51.600768+00:00
-- url     : https://prove2.me/submissions/63d40dcb-ef68-4561-a7c0-4c3123b58e88

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Theorems.hex_5b.hex_af.Thm_GlobalTheory_Mem_Col2_Reside_incl_mul_inv_mul
import Theorems.hex_b7.hex_85.Thm_GlobalTheory_Mem_Col2_Reside_fT_last
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_Col_BasePi_coe_ne_zero
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_f3.hex_07.Thm_Formalism_L2_Col_rll_baseKer_eq
import Theorems.hex_f2.hex_a6.Thm_Formalism_L2_Col_rll_fLoc_eq_zero
import Theorems.hex_f7.hex_31.Thm_Formalism_L2_Col_rll_incl_int
import Theorems.hex_44.hex_8f.Thm_Formalism_L2_Col_rll_mem_loc_dLat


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
variable {M : Type} [AddCommGroup M] [Module (Formalism.BasicNotions.intV E v) M] (fT : baseDualV hc n ST v →ₗ[Formalism.BasicNotions.intV E v] M)
  (hL : ∀ x : baseDualV hc n ST v, x.1 ∈ latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) (baseLb E n ST) → fT x = 0)
include hL
namespace GlobalTheory.Mem.Col2.Reside
theorem _root_.solution (hp : ∀ m : M, (⟨ιv pE, rll_incl_int v π⟩ : 𝒪v) • m = 0) (x : baseDualV hc n ST v)
    (hx : fLoc hc n ST v x = 0) : fT x = 0 := by
  rw [rll_fLoc_eq_zero, rll_baseKer_eq n h, rll_mem_loc_dLat n v _ (div_ne_zero h.star_ne_zero h.coe_ne_zero)] at hx
  refine fT_last hc n v h fT hL ⟨ιv pE, rll_incl_int v π⟩ hp x (ιv (star pE)⁻¹ * (ιv (star pE / pE) * x.1 (lastIdx n))) ?_ ?_
  · rw [incl_mul_inv_mul v h.star_ne_zero]
    exact hx.2
  · show x.1 (lastIdx n) = ιv pE * (ιv (star pE)⁻¹ * (ιv (star pE / pE) * x.1 (lastIdx n)))
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    have e : pE * (star pE)⁻¹ * (star pE / pE) = 1 := by
      have h1 := h.coe_ne_zero
      have h2 := h.star_ne_zero
      field_simp
    rw [e, map_one, one_mul]
end GlobalTheory.Mem.Col2.Reside
