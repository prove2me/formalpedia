-- Prove2me | Definitions.hex_1e.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AvgEqOfIsAv
-- name    : Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AvgEqOfIsAv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:00:59.755138+00:00
-- url     : https://prove2.me/theorems/1e2cf27a-37b3-5f9e-ab04-f3f58f94d303
-- title:
--   Avg Eq Of Is Av
-- statement:
--   Definitions and structural lemmas for Avg Eq Of Is Av, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/AvgEqOfIsAv.lean

import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLaw
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law
import Theorems.hex_c8.hex_ec.Thm_PositivityTheory_ThKEnd_Two_IsAv_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace PositivityTheory.ThKEnd.Cusp
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric GlobalTheory.CuspRep.Generic PositivityTheory.ThKEnd.Two
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}
structure Pre (ψ : AddChar (Ad E) ℂ) (m : ℕ) (f : GA E a → ℂ) : Prop where
  cont : Continuous f
  left : ∀ γ : GL (Fin a) E, IsMir m γ → ∀ g, f (ratGL E a γ * g) = f g
  law : ∀ k, m < k → ∀ (y : UnipotentBlockColumnIndex a k k → Ad E) (g : GA E a), f (blkU y * g) = ψ (dot (eLast a k) y) * f g
section Mult
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space X] {Γ : AddSubgroup X}
instance : LocallyCompactSpace (Multiplicative X) := inferInstanceAs (LocallyCompactSpace X)
instance : SecondCountableTopology (Multiplicative X) := inferInstanceAs (SecondCountableTopology X)
instance : T2Space (Multiplicative X) := inferInstanceAs (T2Space X)
end Mult
end PositivityTheory.ThKEnd.Cusp
end


