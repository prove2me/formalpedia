-- Prove2me | solution 1 for Formalism.L2.Col.Deco.up_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:05:59.26072+00:00
-- url     : https://prove2.me/submissions/0d007e17-b1ed-4709-81f9-5e34aa0417b3

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_d0.hex_89.Thm_Formalism_L2_Col_upA_congr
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
namespace Deco
theorem _root_.solution (d : Deco E n ST SG) (P : ST) (q : 𝓞 E) {x x' : Sp E n}
    (h : x - x' ∈ P.1.asIdeal • d.N) : d.up P q x = d.up P q x' := by
  have h' : upN P.1.asIdeal d.N x = upN P.1.asIdeal d.N x' := by
    unfold upN
    rw [upA_congr h]
  unfold Deco.up
  rw [h']
end Deco
end Formalism.L2.Col
