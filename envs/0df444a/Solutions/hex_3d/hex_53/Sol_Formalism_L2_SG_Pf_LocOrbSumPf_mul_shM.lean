-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbSumPf.mul_shM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:36:15.852171+00:00
-- url     : https://prove2.me/submissions/04d7b94f-86b8-4ca1-a0f5-9927519fd9f9

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Theorems.hex_39.hex_e8.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_mul_of_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LocOrbSumPf
theorem _root_.solution {δ : ∀ p : PlF D, (D.s.atP p).Fp} {T T' : ℕ} {p : PlF D} {w : Point D.host.E (D.R.rS + 1)}
    (l ρ : MatP D p) (hl : ∀ i, l i (Fin.last D.R.rS) = if i = Fin.last D.R.rS then 1 else 0)
    (hρ : ∀ j, ρ (Fin.last D.R.rS) j = if j = Fin.last D.R.rS then 1 else 0) :
    l * shM δ T T' p w * ρ = shM δ T T' p w :=
  mul_of_mul l ρ _ hl hρ
end Formalism.L2.SG.Pf.LocOrbSumPf
