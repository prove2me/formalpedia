-- Prove2me | solution 1 for GlobalTheory.T.cuspidal_contragredient_central_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:23:06.726782+00:00
-- url     : https://prove2.me/submissions/ec1b39bd-a118-4119-b477-9c1a40e6a41a

import Mathlib
import Definitions.hex_3d.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalContragredientCentralCharacter
import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_6b.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalContragredientCentralCharacterStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ee.hex_b8.Thm_GlobalTheory_CompanionTheory_ContraCusp_contra_facts
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (m : ℕ) (σ : IrrRep (GL (Fin (m + 1)) k)) (hc : IsCuspidal σ.ρ),
    (contra σ.ρ).IsIrreducible ∧ IsCuspidal (contra σ.ρ) ∧
    ∃ (z : GL (Fin (m + 1)) k) (ϖ : k) (ω : ℂ), (z : Matrix (Fin (m + 1)) (Fin (m + 1)) k) = ϖ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k) ∧
      ValuativeRel.valuation k ϖ < 1 ∧ ϖ ≠ 0 ∧ ω ≠ 0 ∧ (∀ a, σ.ρ z a = ω • a) ∧ ∀ l, contra σ.ρ z l = ω⁻¹ • l := by
  first | exact @GlobalTheory.CompanionTheory.ContraCusp.contra_facts | exact GlobalTheory.CompanionTheory.ContraCusp.contra_facts | (intros; apply GlobalTheory.CompanionTheory.ContraCusp.contra_facts <;> assumption)
end _root_.GlobalTheory.T
