-- Prove2me | solution 1 for GlobalTheory.HeckeSplitRow.heckeSplitOne_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:13:55.844275+00:00
-- url     : https://prove2.me/submissions/d337f6cd-fc26-454e-be7f-8daa857f6b4b

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AgreementAtAlmostAllSplitPrimes
import Definitions.hex_19.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharCmEqOneOfTrivialDegreeOneStatement
import Definitions.hex_21.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EventuallyResidueDegreeOnePrimeMovedByGaloisStatement
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharEqOfSplitOfTied
import Theorems.hex_e0.hex_18.Thm_GlobalTheory_HeckeSplitRow_heckeCharEqOfSplit_of_tie
import Theorems.hex_45.hex_3f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AgreementAtAlmostAllSplitPrimes_agreeAtAlmostAllSplit_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitRow
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host
namespace GlobalTheory.HeckeSplitRow
theorem _root_.solution {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
    (A : NAut N) (h : HeckeCharTie N A) : GlobalTheory.ThetaExh.HeckeSplitOne N A := fun χ χ' hw =>
  heckeCharEqOfSplit_of_tie R H what₂ N A h χ χ' ((GlobalTheory.IndefiniteRowSideFullHecke.AgreementAtAlmostAllSplitPrimes.agreeAtAlmostAllSplit_iff A χ χ').2 hw)
end GlobalTheory.HeckeSplitRow
