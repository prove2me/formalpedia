-- Prove2me | solution 1 for GlobalTheory.SecGlue.Red.isCombIn_congr
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T16:35:13.805832+00:00
-- url     : https://prove2.me/submissions/9e37bc7e-1710-4fb2-a061-385e80c77201

import Mathlib
import Definitions.hex_04.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCombIn
import Definitions.hex_94.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapEqOfRed
import Definitions.hex_b8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineCombinationInChartSpecMapComp
import Definitions.hex_f1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineCombinationIndependentOfChartStatement
import Definitions.hex_30.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineCombinationSquareZeroLiftsChartStatement
import Definitions.hex_75.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineCombinationInChartSpecMapCompStatement
import Definitions.hex_29.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageEqOfSquareZeroThickeningStatement
import Definitions.hex_f8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomEqMulPowOfEqLocalizationAwayStatement
import Definitions.hex_9e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowCocycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecGlue GlobalTheory.SecGlue.Red
namespace GlobalTheory.SecGlue.Red
theorem _root_.solution {Y : Scheme.{0}} {V : Y.Opens} {S : Type} [CommRing S] {ι : Type} [Fintype ι]
    {u u' c c' : Sp S ⟶ Y} {w w' : ι → (Sp S ⟶ Y)} {a a' : ι → S} (hu : u = u') (hc : c = c')
    (hw : w = w') (ha : a = a') (h : IsCombIn V u c w a) : IsCombIn V u' c' w' a' := by
  subst hu hc hw ha; exact h
end GlobalTheory.SecGlue.Red
