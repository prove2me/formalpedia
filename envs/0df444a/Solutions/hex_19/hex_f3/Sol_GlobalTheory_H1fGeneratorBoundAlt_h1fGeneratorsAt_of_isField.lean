-- Prove2me | solution 1 for GlobalTheory.H1fGeneratorBoundAlt.h1fGeneratorsAt_of_isField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:09.646906+00:00
-- url     : https://prove2.me/submissions/319938ba-47d0-4973-a6b6-c184d4c1273a

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_25.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlochKatoGeneratorBound
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IotaInjOfTensorInj
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_H1fGeneratorsBis
import Definitions.hex_8c.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraTer
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Theorems.hex_c7.hex_4f.Thm_GlobalTheory_H1fGeneratorBoundAlt_deRhamLeAt_of_isField
import Theorems.hex_8c.hex_0d.Thm_GlobalTheory_H1fGeneratorBoundAlt_h1fGeneratorsAt_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.H1fGeneratorBoundAlt
open Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.IndefiniteRowSideFullHecke.GaloisLatticeModuleActions TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.H1fGeneratorBoundAlt
theorem _root_.solution (P : LocPrime l) (hF : IsField P.R.BdR) (hBK : BlochKatoAt P)
    (hfin : TateFiniteAt P) : H1fGeneratorBoundAt P :=
  h1fGeneratorsAt_of P hBK hfin (deRhamLeAt_of_isField P hF)
end GlobalTheory.H1fGeneratorBoundAlt
