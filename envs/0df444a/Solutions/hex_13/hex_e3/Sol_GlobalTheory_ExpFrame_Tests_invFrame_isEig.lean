-- Prove2me | solution 1 for GlobalTheory.ExpFrame.Tests.invFrame_isEig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:54:01.279006+00:00
-- url     : https://prove2.me/submissions/91ade462-b493-41db-a9a9-1a7b7a941745

import Mathlib
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_d1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDataOfCongruentHeckeSystem
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Definitions.hex_c2.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HeightTrivialParameterEqZero
import Theorems.hex_35.hex_c7.Thm_GlobalTheory_ExpFrame_GLInhab_grp_oneVec
import Theorems.hex_82.hex_c3.Thm_GlobalTheory_ExpFrame_GLInhab_oneVec_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.Published.CharAboveModel
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Tests
variable (l : ℕ) [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
namespace GlobalTheory.ExpFrame.Tests
theorem _root_.solution : (invFrame l).IsEig (fun _ _ => 0) fun _ => 1 := by
  refine ⟨fun _ => GLInhab.oneVec l 1, ?_, ⟨fun _ _ _ => rfl, fun κ g => ?_⟩, fun i g => ?_⟩
  · intro h
    exact GLInhab.oneVec_ne_zero l 1 (congrFun h (1 : GL (Fin 1) ℤ_[l]))
  · show Inhab.embZ l 1 • _ = _
    rw [map_one, one_smul]
    exact GLInhab.grp_oneVec l 1 _
  · show Inhab.embZ l 1 • ∑ s ∈ ({1} : Finset (GL (Fin 1) ℤ_[l])), GLInhab.oneVec l 1 = (1 : PadicAlgCl l) • GLInhab.oneVec l 1
    rw [map_one, Finset.sum_singleton]
end GlobalTheory.ExpFrame.Tests
