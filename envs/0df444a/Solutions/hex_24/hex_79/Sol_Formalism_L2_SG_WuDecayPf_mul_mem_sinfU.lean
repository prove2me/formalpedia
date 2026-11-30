-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.mul_mem_sinfU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:58.387786+00:00
-- url     : https://prove2.me/submissions/69a379a4-138a-4ee3-a48e-8f4ed4a14847

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_53.hex_6d.Thm_P2M_Formalism_L2_SG_WuDecayPf_uMat_mul__3b8edb87d747
import Theorems.hex_44.hex_9d.Thm_Formalism_L2_SG_WuDecayPf_mulVec_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution (u : D.what₂.Word) (a b : X.B.I.Ginf) (ha : a ∈ X.NinfU u)
    (hb : b ∈ Hset X.B.I (Set.range (fun c => crdOf X.B.I X.ιE X.bas (X.eX c)) ∪
      Set.range (fun c => crdOf X.B.I X.ιE X.bas (X.fY c)) ∪ {crdOf X.B.I X.ιE X.bas (X.zu u)})) :
    a * b ∈ X.SinfU u := by
  intro v
  have he : ∀ c, uMat (b v) *ᵥ rv X.B.I v (X.eR c) = rv X.B.I v (X.eR c) :=
    fun c => hb v _ (Or.inl (Or.inl ⟨c, rfl⟩))
  have hz : uMat (b v) *ᵥ rv X.B.I v (X.zR u) = rv X.B.I v (X.zR u) := hb v _ (Or.inr rfl)
  obtain ⟨h1, h2⟩ := (ha v).1
  show InS _ _ (uMat (a v * b v))
  rw [uMat_mul']
  refine ⟨fun c => ?_, ?_⟩
  · rw [mulVec_fix _ _ _ (he c)]; exact h1 c
  · rw [mulVec_fix _ _ _ hz]; exact h2
end Formalism.L2.SG.WuDecayPf
