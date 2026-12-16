-- Prove2me | solution 1 for GlobalTheory.T.exists_rational_frames_near_adelic_at_bad_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:52:56.515846+00:00
-- url     : https://prove2.me/submissions/6ea2f4d2-88f3-43c9-8d8d-6ac596a76518

import Mathlib
import Definitions.hex_53.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalFramesNearAdelicAtBadPrimes
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_83.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalFramesNearAdelicAtBadPrimesStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_5b.hex_b7.Thm_GlobalTheory_Mem_Col2_AdT_frNear_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (a : I.ι) (n : ℕ) (k : GL (Fin n) (AfE (I.rec7 l Z).host.F (I.rec7 l Z).host.E)), ∃ fb : SBof I a → GL (Fin n) (I.rec7 l Z).host.E, FrNear I l Z a k fb := by
  first | exact @GlobalTheory.Mem.Col2.AdT.frNear_exists | exact GlobalTheory.Mem.Col2.AdT.frNear_exists | (intros; apply GlobalTheory.Mem.Col2.AdT.frNear_exists <;> assumption)
end _root_.GlobalTheory.T
