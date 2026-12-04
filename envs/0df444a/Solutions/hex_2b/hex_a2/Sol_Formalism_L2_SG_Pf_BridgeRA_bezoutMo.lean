-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BridgeRA.bezoutMo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:29:16.605754+00:00
-- url     : https://prove2.me/submissions/f3f61cb2-23ca-4304-b7ee-281382dd190f

import Mathlib
import Definitions.hex_0d.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictAll
import Definitions.hex_2e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BridgeRA
import Theorems.hex_5d.hex_19.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Mo
import Theorems.hex_1d.hex_42.Thm_Formalism_L2_SG_Pf_unitaryCongruence_smul_mem_mL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.NormCut Formalism.L2.SG.Pf.BridgeRat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BridgeRA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.BridgeRA
theorem _root_.solution {v : VA X.B.I} (hv : v ∈ X.B.I.Lf) {N : ℕ} (hN : Nat.Coprime N X.B.g)
    (h : (N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • v ∈ Mo X.B.I X.B.g (Set.range X.e0)) :
    v ∈ Mo X.B.I X.B.g (Set.range X.e0) := by
  have hb : ((N : ℤ) * Nat.gcdA N X.B.g + (X.B.g : ℤ) * Nat.gcdB N X.B.g) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hN.gcd_eq_one]; rfl
  have e : v = ((Nat.gcdA N X.B.g : ℤ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ((N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • v) +
      ((Nat.gcdB N X.B.g : ℤ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • ((X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • v) := by
    rw [smul_smul, smul_smul, ← add_smul]
    have := congrArg (fun z : ℤ => (z : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) hb
    push_cast at this
    rw [show ((Nat.gcdA N X.B.g : ℤ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * (N : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) +
      ((Nat.gcdB N X.B.g : ℤ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) = 1 by
      linear_combination this, one_smul]
  rw [e]
  have sm : ∀ (z : ℤ) (w : VA X.B.I), w ∈ Mo X.B.I X.B.g (Set.range X.e0) →
      ((z : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) • w ∈ Mo X.B.I X.B.g (Set.range X.e0) := fun z w hw => by
    have : ((z : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) • w = (⟨_, intCast_mem _ z⟩ : IntAf X.B.I.F X.B.I.E) • w := rfl
    rw [this]; exact Submodule.smul_mem _ _ hw
  exact add_mem (sm _ _ h) (sm _ _ (mL_Mo X.B.I (smul_mem_mL X.B.I hv)))
end Formalism.L2.SG.Pf.BridgeRA
