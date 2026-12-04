-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.densTh_of_ga
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:58:41.010432+00:00
-- url     : https://prove2.me/submissions/bf8b41e6-ea47-4b19-8495-913112f0f67a

import Definitions.hex_d2.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DensCongClose
import Definitions.hex_0e.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefDensTh
import Theorems.hex_1f.hex_f4.Thm_Formalism_L2_SG_Pf_Coef_densTh_of
import Theorems.hex_b4.hex_a7.Thm_Formalism_L2_SG_Pf_density_congruence_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.Coef
theorem _root_.solution {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    {δ : ∀ p : PlF D, (D.s.atP p).Fp} {L : Formalism.L2.SG.CntLocal.LocSp D M} {u u' : D.what₂.Word}
    (hG : GaPlusTh M δ u u') : FCount.DensTh M δ L u u' :=
  densTh_of Formalism.L2.SG.Pf.density_congruence_holds hG
end Formalism.L2.SG.Pf.Coef
