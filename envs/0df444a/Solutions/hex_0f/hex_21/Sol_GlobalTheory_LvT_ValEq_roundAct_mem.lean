-- Prove2me | solution 1 for GlobalTheory.LvT.ValEq.roundAct_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:37:30.831851+00:00
-- url     : https://prove2.me/submissions/40138374-5f5c-4682-b7f0-a21af9ee0e09

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLaws
import Theorems.hex_18.hex_5f.Thm_Formalism_BasicNotions_bridge_round_square_holds
import Theorems.hex_51.hex_5f.Thm_Formalism_BasicNotions_factSqStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.ValEq
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
open Formalism.UG.P
namespace GlobalTheory.LvT.ValEq
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} (l : DomWeight n) (g : GL (Fin n) R)
    (f : MvPolynomial (Fin n × Fin n) R) (hf : f ∈ delSq R n l) : roundAct R n l g f ∈ delSq R n l := by
  rw [bridge_round_square_holds]
  exact (factSqStable R n l _).2 f hf
end GlobalTheory.LvT.ValEq
