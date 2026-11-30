-- Prove2me | solution 1 for GlobalTheory.Mem.RowsBundle.isSA_tensAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:17:10.050131+00:00
-- url     : https://prove2.me/submissions/ce2a9c78-1531-45c4-8d82-5c21ebc47177

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_ac.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicInstanceExistsFundamentalDomain
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRightTranslation
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsWeakIntegralOfStronglyContinuous
import Definitions.hex_e8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCompleteDense
import Definitions.hex_20.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CharFnLocallyConstant
import Definitions.hex_73.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCountData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField Matrix
open scoped InnerProductSpace ComplexOrder Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsBundle
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
namespace GlobalTheory.Mem.RowsBundle
theorem _root_.solution (a : ∀ i, MonoidAlgebra ℂ (G i)) (h : ∀ i, IsSA (a i)) : IsSA (tensAlg a) := by
  intro q
  rw [tensAlg_coeff, tensAlg_coeff, star_prod]
  exact Finset.prod_congr rfl fun i _ => h i _
end GlobalTheory.Mem.RowsBundle
