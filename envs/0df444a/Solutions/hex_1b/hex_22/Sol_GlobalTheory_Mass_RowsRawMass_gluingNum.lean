-- Prove2me | solution 1 for GlobalTheory.Mass.RowsRawMass.gluingNum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:40:27.791672+00:00
-- url     : https://prove2.me/submissions/b417b430-2086-44ac-a795-fc6514f6995c

import Mathlib
import Definitions.hex_b9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfLiftNumberGenus
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardMiddleLatticesOverGenusLatticeStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenusStatement
import Definitions.hex_8a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameMiddleConjugateUnipotentStatement
import Definitions.hex_27.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularGe
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRowLatticeOrthogonalSplitPrimeStatement
import Definitions.hex_59.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsRawMassAndGenusMass
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cc.hex_f7.Thm_GlobalTheory_T_card_middleLattices_over_genus_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowsRawMass
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mass.RowsRawMass
theorem _root_.solution (D : D7) (u : D.what₂.Word) : GluingNumber D u := by
  intro hp h3 hs F0 he hz Λ hΛ
  exact GlobalTheory.T.card_middleLattices_over_genus_lattice D u hp h3 hs F0 he hz Λ hΛ
end GlobalTheory.Mass.RowsRawMass
