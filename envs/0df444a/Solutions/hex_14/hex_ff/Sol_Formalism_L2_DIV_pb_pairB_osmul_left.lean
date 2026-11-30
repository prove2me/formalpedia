-- Prove2me | solution 1 for Formalism.L2.DIV.pb_pairB_osmul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:48:39.604364+00:00
-- url     : https://prove2.me/submissions/4d6a17bb-27c2-408c-b3a7-85762083b249

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Theorems.hex_3a.hex_dc.Thm_Formalism_L2_DIV_nb_osmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (lam : ι → DomWeight n) (s : 𝓞 K) (x y : MvPolynomial (ι × Fin n × Fin n) K) :
    pairB lam (s • x) y = s • pairB lam x y := by
  rw [Algebra.smul_def s (pairB lam x y), nb_osmul s x, map_smul, LinearMap.smul_apply, smul_eq_mul]
end Formalism.L2.DIV
