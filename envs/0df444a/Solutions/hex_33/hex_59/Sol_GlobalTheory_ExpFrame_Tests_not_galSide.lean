-- Prove2me | solution 1 for GlobalTheory.ExpFrame.Tests.not_galSide
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:17:22.966659+00:00
-- url     : https://prove2.me/submissions/73f8538c-140e-4d39-b35b-dd99b39f5d87

import Mathlib
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_d1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDataOfCongruentHeckeSystem
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Definitions.hex_c2.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HeightTrivialParameterEqZero
import Theorems.hex_23.hex_90.Thm_GlobalTheory_ExpFrame_Inhab_twoFrame_isEig
import Theorems.hex_2b.hex_3e.Thm_GlobalTheory_ExpFrame_Inhab_twoFrame_ok
import Theorems.hex_0f.hex_e1.Thm_GlobalTheory_ExpFrame_Tests_exists_ne_zero_rank_one
import Theorems.hex_45.hex_98.Thm_GlobalTheory_ExpFrame_Tests_weight_unique
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
theorem solution (hC : GlobalTheory.Published.ChebotarevDegreeOne) (inc : Unit → (E →+* Qbar l)) (W : Wts Unit)
    (Bk : (Unit → Qbar l) → Prop) : (Inhab.twoFrame l 1).Ok ∧ ¬ GalSide Ω inc parOne W (Inhab.twoFrame l 1) Bk := by
  refine ⟨Inhab.twoFrame_ok l 1, fun h => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne_zero_rank_one (PadicAlgCl l) fun _ _ => 0
  obtain ⟨v', hv'⟩ := exists_ne_zero_rank_one (PadicAlgCl l) fun _ _ => 1
  exact zero_ne_one (weight_unique l hC h (Inhab.twoFrame_isEig l 1 _ v hv 1) (Inhab.twoFrame_isEig l 1 _ v' hv' 1))
