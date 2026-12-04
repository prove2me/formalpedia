-- Prove2me | solution 1 for Formalism.IndefR.CxPass.BlockMetrics.blk_metQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:39:56.574242+00:00
-- url     : https://prove2.me/submissions/df5d08d6-3399-4988-9022-fd8badbbcd9c

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.IndefR.CxPass.BlockMetrics
theorem _root_.solution {K : Type} [Field K] [NumberField K] {n D : ℕ} (P : Matrix (Fin D) (Fin n) K)
    (H : Matrix (Fin n) (Fin n) K) (XQ : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ) (h : IsQuotMetric P H XQ)
    (v : InfinitePlace K) : metOf (XQ v) = quotMetC (P.map v.embedding) (H.map v.embedding) := by
  unfold metOf quotMetC
  exact (h v).2
end Formalism.IndefR.CxPass.BlockMetrics
