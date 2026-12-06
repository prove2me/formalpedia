-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwLevels.KGL_eq_KO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:28:17.1589+00:00
-- url     : https://prove2.me/submissions/79236e04-d45d-484a-a909-35ae2ee363cc

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_29.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteria
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Theorems.hex_36.hex_7f.Thm_GlobalTheory_CompanionTheory_IwEntries_mem_KGL_iff
import Theorems.hex_a0.hex_e8.Thm_GlobalTheory_CompanionTheory_IwEntries_mem_KO_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwLevels
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.IwLevels
theorem _root_.solution (w : Pl E) (n : ℕ) :
    GlobalTheory.LFun.KGL w n = GlobalTheory.SplitWeil.KO (w.adicCompletion E) (Fin n) := by
  ext g
  rw [GlobalTheory.CompanionTheory.IwEntries.mem_KGL_iff, GlobalTheory.CompanionTheory.IwEntries.mem_KO_iff]
end GlobalTheory.CompanionTheory.IwLevels
