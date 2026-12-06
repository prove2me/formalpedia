-- Prove2me | Definitions.hex_01.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentSiegelCols
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentSiegelCols
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:19:37.0643+00:00
-- url     : https://prove2.me/theorems/01f6fbad-ab44-521d-b814-2f9de8b3b3c8
-- title:
--   Linear Independent Siegel Cols
-- statement:
--   Definitions and structural lemmas for Linear Independent Siegel Cols, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentSiegelCols.lean

import Mathlib
import Definitions.hex_2f.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnisoClauseOfFirstTerm
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FirstTermIsoCst
def siegelCols (D : D7) (n : ℕ) : Matrix (Fin (n + n)) (Fin n) D.host.E :=
  Matrix.of fun i j => if i = finSumFinEquiv (Sum.inl j) then 1 else 0
variable (D : D7) {n : ℕ}
end GlobalTheory.FirstTermIsoCst
end


