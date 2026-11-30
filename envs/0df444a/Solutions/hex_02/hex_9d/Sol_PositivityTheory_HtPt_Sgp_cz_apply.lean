-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.cz_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:19:26.673072+00:00
-- url     : https://prove2.me/submissions/c100b0f9-435d-4ceb-a3c3-ca6b36da92df

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution (x : Fin n → 𝓞 E) (m : Ix E n) : cz x m = (RingOfIntegers.basis E).repr (x m.1) m.2 := rfl
end PositivityTheory.HtPt.Sgp
