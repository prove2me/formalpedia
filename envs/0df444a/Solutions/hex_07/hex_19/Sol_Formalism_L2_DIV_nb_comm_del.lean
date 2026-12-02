-- Prove2me | solution 1 for Formalism.L2.DIV.nb_comm_del
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:16:58.163638+00:00
-- url     : https://prove2.me/submissions/85c15fef-943e-4fa5-bc51-98277e04d812

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_81.hex_af.Thm_Formalism_L2_DIV_nb_delStd_eq
import Theorems.hex_b7.hex_9d.Thm_Formalism_L2_DIV_nb_nabStd_le_VV
import Theorems.hex_31.hex_9c.Thm_Formalism_L2_DIV_nb_VV_eq_word
import Theorems.hex_11.hex_c4.Thm_Formalism_L2_DIV_nb_nabStd_fg
import Theorems.hex_81.hex_43.Thm_Formalism_L2_DIV_nb_common
import Theorems.hex_19.hex_5a.Thm_Formalism_L2_DIV_delStd_le_nabStd
import Theorems.hex_3e.hex_68.Thm_Formalism_L2_DIV_lc_exists_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
namespace Formalism.L2.DIV
theorem _root_.solution (lam : ι → DomWeight n) : NbComm lam (delStd K lam) := by
  obtain ⟨c, hc, h⟩ := nb_common (nabStd K lam) (delStd K lam) (nb_nabStd_fg lam) (fun x hx => by
    refine lc_exists_smul_mem (delStd K lam) ?_
    rw [nb_delStd_eq, Submodule.span_span_of_tower, ← nb_VV_eq_word]
    exact nb_nabStd_le_VV lam x hx)
  exact ⟨c, hc, h, delStd_le_nabStd K lam⟩
end Formalism.L2.DIV
