-- Prove2me | solution 1 for GroundTheory.PAdicHodge.eq_algClToBdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:09:53.715834+00:00
-- url     : https://prove2.me/submissions/5338e9fa-61e6-4a4c-aa94-5b434e4eddf8

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
import Theorems.hex_1e.hex_03.Thm_GroundTheory_PAdicHodge_thetaQuot_mk
import Theorems.hex_ab.hex_12.Thm_GroundTheory_PAdicHodge_mk_algClToBdR
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable (p : ℕ) [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge
theorem _root_.solution (g : PadicAlgCl p →ₐ[ℚ_[p]] 𝔹) (hg : ∀ x, thetaAlgHom p (g x) = (x : ℂ_[p])) :
    g = algClToBdR p := by
  have h1 : ∀ n, (Ideal.Quotient.mkₐ ℚ_[p] (𝔪 ^ (n + 1))).comp g = algClToQuot p n := fun n =>
    eq_algClToQuot p n _ fun x => by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, thetaQuot_mk, hg]
  refine IsAdicComplete.algHom_ext 𝔪 fun n => AlgHom.ext fun x => ?_
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  rw [mk_algClToBdR, algClToQuot', ← h1 n]
  rfl
end GroundTheory.PAdicHodge
