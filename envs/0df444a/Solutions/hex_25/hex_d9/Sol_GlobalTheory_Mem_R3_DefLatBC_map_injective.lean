-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DefLatBC.map_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:44:28.555182+00:00
-- url     : https://prove2.me/submissions/e3e9275a-d3ed-43a1-aeb3-17151f45331f

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
import Theorems.hex_bb.hex_aa.Thm_GlobalTheory_IsolatedTheoremFive_target


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [Field K'] [StarRing K] [StarRing K']
omit [StarRing K] [StarRing K']
namespace GlobalTheory.Mem.R3.DefLatBC
theorem _root_.solution (φ : K →+* K') {n d : ℕ} (E : Matrix (Fin n) (Fin d) K) (hE : Function.Injective E.mulVec) :
    Function.Injective (E.map φ).mulVec := by
  first
  | exact @_root_.GlobalTheory.IsolatedTheoremFive.target
  | exact _root_.GlobalTheory.IsolatedTheoremFive.target
  | (apply _root_.GlobalTheory.IsolatedTheoremFive.target <;> assumption)
  | (intros; apply _root_.GlobalTheory.IsolatedTheoremFive.target <;> assumption)
  | (intros; apply @_root_.GlobalTheory.IsolatedTheoremFive.target <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.IsolatedTheoremFive.target ..)
end GlobalTheory.Mem.R3.DefLatBC
