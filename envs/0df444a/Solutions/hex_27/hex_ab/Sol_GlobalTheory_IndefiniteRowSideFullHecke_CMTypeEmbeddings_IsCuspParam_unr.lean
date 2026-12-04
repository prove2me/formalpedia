-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings.IsCuspParam.unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:50:53.472691+00:00
-- url     : https://prove2.me/submissions/b0f568be-9573-4c04-a5f9-bd12ada494b3

import Mathlib
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host NumberField IsDedekindDomain
namespace GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
namespace IsCuspParam
theorem _root_.solution {D : D7} {S : GlobalTheory.HeightCounting.RowSide D} {σ : D.what₂.FT} {π : D.naut.CG D.R.r}
    (h : IsCuspParam D S σ π) (w : PlE D.host) (hw : ∀ k : Fin 2, w ∉ placesOver D.host.E (D.host.g k)) :
    D.naut.unr (D.naut.locG π w) := by
  by_cases hs : IsSplitPl D.host w
  · exact h.2.2.2.2.1 w hs hw
  · exact h.2.2.2.1 w hs
end IsCuspParam
end GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
