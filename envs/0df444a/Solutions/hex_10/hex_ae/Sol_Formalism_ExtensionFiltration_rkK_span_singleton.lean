-- Prove2me | solution 1 for Formalism.ExtensionFiltration.rkK_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T01:43:29.111581+00:00
-- url     : https://prove2.me/submissions/fc1d1c6a-d192-47d3-b1e5-b3d9e5a797c1

import Mathlib
import Definitions.hex_90.hex_92.Def_Formalism_MeanHeightDescent_MuMaxMinkowski
import Definitions.hex_44.hex_c2.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DiscreteSpanOfLinIndep
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_4d.hex_8b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_MuChar
import Definitions.hex_3f.hex_3c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HNStep
import Definitions.hex_27.hex_7c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SatBasic
import Definitions.hex_af.hex_15.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_ExistsSmulMemOfFinrankEq
import Definitions.hex_b4.hex_4c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_FinSup
import Definitions.hex_65.hex_16.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_RatioMax
import Definitions.hex_56.hex_bd.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DegSupermod
import Definitions.hex_5d.hex_6d.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_SpanMuMin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.ExtensionFiltration
open Formalism.HN
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] [AddCommGroup V]
  [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]
namespace Formalism.ExtensionFiltration
theorem _root_.solution (x : V) (hx : x ≠ 0) :
    rkK (K := K) (Submodule.span (𝓞 K) ({x} : Set V)) = 1 := by
  unfold rkK
  rw [Submodule.span_span_of_tower, finrank_span_singleton hx]
end Formalism.ExtensionFiltration
