-- Prove2me | solution 1 for P2M_GlobalTheory_SiegSharpCover_powBase___1bc4b9f50be0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:13:01.503868+00:00
-- url     : https://prove2.me/submissions/bbbc64c0-ab0a-4cb9-9ae1-b8878cdf9b5a

import Mathlib
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Definitions.hex_ec.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPolAVHypSRetract
import Definitions.hex_6f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectLoweredLevel
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelSmoothOfRelativeDimensionCharZero
import Definitions.hex_2e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothProjectiveStalkFactorial
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_79.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianScheme
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSharpGen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.SiegLev GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.SiegSharpCover
namespace GlobalTheory.SiegSharpCover
theorem _root_.solution {d m : ℕ} (hm : m ≠ 0) (hd : d ≠ 0) :
    ((powBase hm hd).ζ : cycAway (d * m)) = zetaAway (d * m) ^ m :=
  Units.val_pow_eq_pow_val _ _
end GlobalTheory.SiegSharpCover
