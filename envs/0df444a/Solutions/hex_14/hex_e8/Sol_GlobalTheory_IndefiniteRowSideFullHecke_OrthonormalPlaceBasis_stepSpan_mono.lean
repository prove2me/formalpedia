-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.stepSpan_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:45:39.304635+00:00
-- url     : https://prove2.me/submissions/48c865f1-e9e3-41cb-a854-67cf82b55eb4

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open Formalism.MainNotions.S
variable (B : RowsAut)
open NumberField Matrix
variable (B : _root_.Formalism.MainNotions.S.RowsAut)
namespace GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
namespace _root_.GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
theorem _root_.solution {P Q : ℕ} (h : P ≤ Q) :
    _root_.GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.VP B P ≤ _root_.GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.VP B Q :=
  Submodule.span_mono fun _ ⟨l, u, hl, hu, hy⟩ => ⟨l, u, hl.trans h, hu, hy⟩
end _root_.GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
end GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
