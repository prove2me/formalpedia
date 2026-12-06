-- Prove2me | solution 2 for GlobalTheory.FrameRescale.intGL_diagGL_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:45:36.76768+00:00
-- url     : https://prove2.me/submissions/9629c022-6ac2-48f2-8fcd-52cdd2da8207

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameRescaleConjReductionsDiagonal
import Theorems.hex_d5.hex_46.Thm_GlobalTheory_SeeConjRead_diagGL_val
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
open GlobalTheory GlobalTheory.FrameRescale
open Matrix
variable {D : D7}
local notation "𝒪" => Formalism.L2.Herm.intAf D.host.F D.host.E
namespace GlobalTheory.FrameRescale
theorem _root_.solution {n : ℕ} (u : Fin n → (𝒪)ˣ) :
    (Formalism.L2.DIV.intGL D.host.F D.host.E n (diagGL u)).val =
      Matrix.diagonal fun i => ((u i : 𝒪) : EAf D) := by
  ext i j
  show (((diagGL u : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) i j : EAf D) = _
  rw [diagGL_val, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs <;> rfl
end GlobalTheory.FrameRescale
