-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.admEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:55:14.255933+00:00
-- url     : https://prove2.me/submissions/3b3ba7a5-5607-454f-a52a-c357f7a9aa76

import Mathlib
import Definitions.hex_38.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleModelsOfHtBound
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmEx
import Theorems.hex_b3.hex_cc.Thm_GlobalTheory_ShFam_Pad_HTBound_htBound
import Theorems.hex_6d.hex_7b.Thm_GlobalTheory_ShFam_Pad_admEx_of_htBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
namespace GlobalTheory.ShFam.Pad
theorem _root_.solution {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j) (κ : Lv A) : AdmEx S κ :=
  admEx_of_htBound HTBound.htBound D A N j S κ
end GlobalTheory.ShFam.Pad
