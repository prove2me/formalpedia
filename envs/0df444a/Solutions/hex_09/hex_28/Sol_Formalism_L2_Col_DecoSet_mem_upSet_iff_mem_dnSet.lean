-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.mem_upSet_iff_mem_dnSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:46:36.790367+00:00
-- url     : https://prove2.me/submissions/daea4603-99c2-4e5f-8c54-4fe82a483ab1

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_e4.hex_9a.Thm_Formalism_L2_Col_Deco_IsUp_isDn
import Theorems.hex_60.hex_9e.Thm_Formalism_L2_Col_Deco_IsDn_isUp
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution {P : ST} (hP : MoveHyp ST SG P) {q : 𝓞 E}
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) (d d' : DecoSet E n ST SG) :
    d' ∈ d.upSet P q ↔ d ∈ d'.dnSet P q := ⟨fun h => Deco.IsUp.isDn d.2 hP hq hq2 h, fun h => Deco.IsDn.isUp d.2 d'.2 hP hq hq2 h⟩
end DecoSet
end Formalism.L2.Col
