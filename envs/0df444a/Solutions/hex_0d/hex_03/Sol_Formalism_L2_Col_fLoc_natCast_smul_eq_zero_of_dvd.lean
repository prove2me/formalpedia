-- Prove2me | solution 1 for Formalism.L2.Col.fLoc_natCast_smul_eq_zero_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:31.858632+00:00
-- url     : https://prove2.me/submissions/592c31c4-2feb-40cb-82c4-1b4f5e73bb0f

import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Theorems.hex_f2.hex_a6.Thm_Formalism_L2_Col_rll_fLoc_eq_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_Col_BasePi_coe_ne_zero
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_f3.hex_07.Thm_Formalism_L2_Col_rll_baseKer_eq
import Theorems.hex_ab.hex_48.Thm_Formalism_L2_Col_rll_cp_mul
import Theorems.hex_6e.hex_a2.Thm_Formalism_L2_Col_rll_dualV_eq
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
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
namespace Formalism.L2.Col
theorem _root_.solution (T : ℕ) (hT : π ∣ (T : 𝓞 E)) (x : baseDualV hc n ST v) :
    fLoc hc n ST v ((T : Formalism.BasicNotions.intV E v) • x) = 0 := by
  rw [rll_fLoc_eq_zero, rll_baseKer_eq n h, rll_mem_loc_dLat n v _ (div_ne_zero h.star_ne_zero h.coe_ne_zero)]
  have hx : x.1 ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)) := by
    rw [← rll_dualV_eq hc n v h]; exact x.2
  rw [rll_mem_loc_dLat n v _ h.star_ne_zero] at hx
  obtain ⟨q, hq⟩ := hT
  have htv : (((T : Formalism.BasicNotions.intV E v)) : Rv) = ιv pE * ιv (algebraMap (𝓞 E) E q) := by
    rw [← map_mul, ← map_mul, ← hq, map_natCast, map_natCast]
    rfl
  refine ⟨fun i hi => mul_mem (T : Formalism.BasicNotions.intV E v).2 (hx.1 i hi), ?_⟩
  show ιv (star pE / pE) * ((((T : Formalism.BasicNotions.intV E v)) : Rv) * x.1 (lastIdx n)) ∈ 𝒪v
  rw [htv, mul_assoc, rll_cp_mul v h, mul_left_comm]
  exact mul_mem (rll_incl_int v q) hx.2
end Formalism.L2.Col
