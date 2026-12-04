-- Prove2me | solution 1 for GlobalTheory.T.exists_ideal_matrix_approx_congruent_one_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:02:09.620081+00:00
-- url     : https://prove2.me/submissions/dbd90ec1-d14d-4a46-b6ae-cfe574890ea0

import Mathlib
import Definitions.hex_24.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealMatrixApproxCongruentOneTranslate
import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
import Definitions.hex_6a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealMatrixApproxCongruentOneTranslateStatement
import Theorems.hex_49.hex_e1.Thm_GlobalTheory_CongApprox_exists_closeTo_congOne
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (𝔪 : Ideal (𝓞 D.host.E)), 𝔪 ≠ ⊥ → ∀ {a d : ℕ} (k : GA D a), k ∈ intG D a → CongOne D 𝔪 k → ∀ (z : Matrix (Fin d) (Fin a) D.host.E), (∀ i j, ∃ b : 𝓞 D.host.E, z i j = (b : D.host.E)) → ∀ m : ℕ, 0 < m → ∃ w : Matrix (Fin d) (Fin a) D.host.E, (∀ i j, ∃ b ∈ 𝔪, w i j = (b : D.host.E)) ∧ CloseTo D ⊤ m (k : GL (Fin a) (AE D)) ((1 : GA D d) : GL (Fin d) (AE D)) z (z + w) := by
  first | exact @GlobalTheory.CongApprox.exists_closeTo_congOne | exact GlobalTheory.CongApprox.exists_closeTo_congOne | (intros; apply GlobalTheory.CongApprox.exists_closeTo_congOne <;> assumption)
end _root_.GlobalTheory.T
