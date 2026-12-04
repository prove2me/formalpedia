-- Prove2me | solution 1 for Formalism.L2.Col.hlat_mu_le_muMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:21:23.333338+00:00
-- url     : https://prove2.me/submissions/ea33b019-38b6-4c8c-b52d-0b02c4b38788

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Theorems.hex_43.hex_d1.Thm_Formalism_HN_muChar
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
namespace Formalism.L2.Col
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] (A : HLat K) (hX : FrameOK A) (hL : A.L.FG)
    (hne : A.L ≠ ⊥) : A.mu ≤ A.muMax := by
  have h1 := (Formalism.HN.plLat K A.V A.ι A.b A.X hX A.L hL).1
  have h2 := (Formalism.HN.muChar (𝓞 K) A.V _ (Formalism.HermitianLatticesTheory.realize A.b A.X) A.L h1 hne).2.2.2.2
  unfold HLat.mu HLat.muMax Formalism.HN.muDef Formalism.HN.muMaxDef
  linarith
end Formalism.L2.Col
