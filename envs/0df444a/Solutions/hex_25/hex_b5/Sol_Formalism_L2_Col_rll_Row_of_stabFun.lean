-- Prove2me | solution 1 for Formalism.L2.Col.rll_Row_of_stabFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:59:44.314488+00:00
-- url     : https://prove2.me/submissions/e5b05c3a-a1f9-4706-bbf3-ace823768eff

import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Theorems.hex_52.hex_79.Thm_Formalism_L2_Col_rll_Row_of_maps
import Theorems.hex_6e.hex_a2.Thm_Formalism_L2_Col_rll_dualV_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f3.hex_07.Thm_Formalism_L2_Col_rll_baseKer_eq
import Theorems.hex_60.hex_eb.Thm_Formalism_L2_Col_rll_baseLb_eq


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
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} (SG : Finset (Pl E))
  (H : Subgroup (GLG E n SG)) {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
namespace Formalism.L2.Col
theorem _root_.solution {g : GL (Fin n) Rv} (hL : g ∈ stabGL (Formalism.L2.Herm.locL v (baseLb E n ST)))
    (hF : g ∈ stabFun (baseDualV hc n ST v) (fLoc hc n ST v)) : rowLocalCondition n π v g := by
  obtain ⟨hg, hf⟩ := hF
  refine rll_Row_of_maps n v h ?_ ?_ ?_
  · rw [← rll_baseLb_eq n h]; exact fun z hz => (hL z).1 hz
  · rw [← rll_dualV_eq hc n v h]; exact fun z hz => (hg z).1 hz
  · rw [← rll_dualV_eq hc n v h, ← rll_baseKer_eq n h]
    intro z hz
    have h1 := (Submodule.Quotient.eq ((Formalism.UG.latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) (baseKer E n ST)).comap
      (baseDualV hc n ST v).subtype)).1 (hf ⟨z, hz⟩)
    exact h1
end Formalism.L2.Col
