-- Prove2me | solution 1 for Formalism.L2.Col.levLoc_eq_stabFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:07:41.06638+00:00
-- url     : https://prove2.me/submissions/f95710e1-d49a-4562-b9fc-d1deb7b81a81

import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Theorems.hex_5d.hex_b2.Thm_Formalism_L2_Col_lastRow_identity_of_mirabolic
import Theorems.hex_92.hex_87.Thm_Formalism_L2_Col_rll_mem_levLoc_of_Row
import Theorems.hex_78.hex_e5.Thm_Formalism_L2_Col_rll_mem_stabFun
import Theorems.hex_25.hex_b5.Thm_Formalism_L2_Col_rll_Row_of_stabFun
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ae.hex_4f.Thm_Formalism_L2_Col_levLoc_le
import Theorems.hex_8e.hex_17.Thm_Formalism_L2_Col_levLoc_le_levelVL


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
theorem _root_.solution (hG : v ∉ plUnder F SG) :
    levLoc hc n ST SG H v = levelVL hc.sig (1 : Matrix (Fin n) (Fin n) E) v (baseLb E n ST) ⊓
      stabFun (baseDualV hc n ST v) (fLoc hc n ST v) := by
  apply le_antisymm
  · intro g hg
    refine ⟨levLoc_le_levelVL hc n ST SG H v hg, ?_⟩
    have hU := levLoc_le hc n ST SG H v hg
    obtain ⟨k, hk, rfl⟩ := hg
    have hkJ := unipotentLevel_le_mirabolicLevel hc n ST SG H hk
    refine rll_mem_stabFun hc n v h hU (lastRow_identity_of_mirabolic hc n v h hkJ) ?_
    rw [← map_inv]
    exact lastRow_identity_of_mirabolic hc n v h (Subgroup.inv_mem _ hkJ)
  · rintro g ⟨hL, hF⟩
    exact rll_mem_levLoc_of_Row hc n SG H v h hG hL.1 (rll_Row_of_stabFun hc n v h hL.2 hF)
      (rll_Row_of_stabFun hc n v h (Subgroup.inv_mem _ hL.2) (Subgroup.inv_mem _ hF))
end Formalism.L2.Col
