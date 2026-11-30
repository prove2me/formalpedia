-- Prove2me | solution 1 for GlobalTheory.RowTie.eigLaws_of_wdTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:54:24.580814+00:00
-- url     : https://prove2.me/submissions/121ffa33-faf7-4f72-af4a-2214e58c8952

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Theorems.hex_6f.hex_b3.Thm_GlobalTheory_RowTie_EigTwist_eig_lpTw
import Theorems.hex_0d.hex_5b.Thm_GlobalTheory_RowTie_EigTwist_eig_lpChar
import Theorems.hex_ac.hex_1c.Thm_GlobalTheory_WeilDeligne_WD_card_eig
import Theorems.hex_27.hex_16.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne
open scoped TensorProduct
open GlobalTheory.RowTie.EigTwist
namespace GlobalTheory.RowTie
theorem _root_.solution : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂)
    (A : NAut N) (T : GlobalTheory.RowTie.WDTie N A), GlobalTheory.LocalInv.EigLaws N A T.eig := by
  intro R H what₂ N A T w σ hσ
  have hW : σ ∈ Weil (N.plOm.2 w) := mem_Weil_of_isFrob _ hσ
  let φ : Weil (N.plOm.2 w) := ⟨σ, hW⟩
  have hφ : deg φ = 1 := deg_eq_one_iff.mpr hσ
  have key : ∀ a, T.eig w a σ = (T.e w a).eig φ := fun a => by
    rw [WDTie.eig, WD.inePol_of_mem _ hW]
    rfl
  refine ⟨fun a => ?_, fun a s => ?_, fun a χ c hχ hc => ?_⟩
  · rw [key, WD.card_eig, T.dim]
  · rw [key, key, T.tw, eig_lpTw _ hφ]
  · rw [key] at hc
    rw [key, key, T.char _ _ _ hχ, eig_lpChar _ _ _ (by rw [T.dim, hχ]) c hc]
end GlobalTheory.RowTie
