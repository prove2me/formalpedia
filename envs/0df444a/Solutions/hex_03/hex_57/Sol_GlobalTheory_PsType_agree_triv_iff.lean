-- Prove2me | solution 1 for GlobalTheory.PsType.agree_triv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:09.610801+00:00
-- url     : https://prove2.me/submissions/2a6ebb9e-f0b6-487a-8518-3b44553e458b

import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_38.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeDataDependOnlyOnUnits
import Theorems.hex_8b.hex_4c.Thm_GlobalTheory_PsType_agree_div_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace GlobalTheory.PsType
theorem _root_.solution {ψ ω : Fin n → kˣ →* ℂˣ} (h : Agree ψ ω) (i j : Fin n) (x : k) :
    Triv (ψ i / ψ j) x ↔ Triv (ω i / ω j) x := by
  constructor
  · intro H u hu hx
    rw [← agree_div_apply h i j u hu]
    exact H u hu hx
  · intro H u hu hx
    rw [agree_div_apply h i j u hu]
    exact H u hu hx
end GlobalTheory.PsType
