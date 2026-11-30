-- Prove2me | solution 1 for GlobalTheory.AlmostEt.TrTower.towerAlg_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:59:33.027272+00:00
-- url     : https://prove2.me/submissions/c1e735a4-750c-45ec-95b9-efcce0bab61e

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_62.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CosetRepresentativeTraceFixedProperties
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumMulCosetRepresentativeTraceEqStatement
import Definitions.hex_16.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationAlmostEtaleTowerFixerStatement
import Definitions.hex_99.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTowerUnionAdjoinOfGaloisFixedStatement
import Definitions.hex_95.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoin
import Theorems.hex_43.hex_3a.Thm_GlobalTheory_K5_Basic_mem_gn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.TrTower
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.AlmostEt.TrTower
theorem _root_.solution (T : Tower p Ω) {s : integralClosure (O0 p) Ω} (hs : s ∈ towerAlg T)
    (g : ↥(⨅ n, Gn T n)) : g • (s : Ω) = s := by
  have hle : towerAlg T ≤ fixInt (⊤ : Subgroup ↥(⨅ n, Gn T n)) := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨m, rfl⟩ | ⟨m, rfl⟩) g
    · exact ((GlobalTheory.K5.Basic.mem_gn T m _).1 (Subgroup.mem_iInf.1 (g : ↥(⨅ n, Gn T n)).2 m)).1
    · exact ((GlobalTheory.K5.Basic.mem_gn T m _).1 (Subgroup.mem_iInf.1 (g : ↥(⨅ n, Gn T n)).2 m)).2
  exact hle hs ⟨g, trivial⟩
end GlobalTheory.AlmostEt.TrTower
