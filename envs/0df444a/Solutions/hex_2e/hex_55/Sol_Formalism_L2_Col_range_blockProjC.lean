-- Prove2me | solution 1 for Formalism.L2.Col.range_blockProjC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:40:47.766439+00:00
-- url     : https://prove2.me/submissions/ecc786ad-a194-4920-a7f8-3e6228b5380f

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_65.hex_80.Thm_Formalism_L2_Col_range_eigProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional K S.EqFun] (c : DecoPts S E n ST SG)
    (S0 : Set (HeightOneSpectrum (𝓞 E))) (hc : HeckeComm c S0) (hs : HeckeFieldsIn c S0) (t : ℕ)
    (bl : List (LevOff ST SG S0 → K)) (hb : BlockOk t bl) :
    LinearMap.range (blockProjC c S0 hc hs t bl hb) = blockSumC c S0 t bl hb :=
  range_eigProj hc hs _
end Formalism.L2.Col
