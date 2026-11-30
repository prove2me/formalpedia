-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.conj_block_mem_rational_nilradical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:33:09.112131+00:00
-- url     : https://prove2.me/submissions/d1a1dc5b-c515-4a46-be96-2de3ad4752ef

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_e7.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLeviParabolicFormula
import Theorems.hex_dd.hex_5c.Thm_GlobalTheory_CompanionTheory_CTFin_conj_block_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.CTFin
theorem _root_.solution {a r : ℕ} (b c : Matrix (Fin a) (Fin a) E) {x : BlockIx a r → Ad E}
    (hx : x ∈ ratN E a r) :
    upperRightBlockConj (b.map (algebraMap E (Ad E))) (c.map (algebraMap E (Ad E))) x ∈ ratN E a r := by
  obtain ⟨q, rfl⟩ := hx
  exact ⟨upperRightBlockConj b c q, (conj_block_map (algebraMap E (Ad E)) b c q).symm⟩
end GlobalTheory.CompanionTheory.CTFin
