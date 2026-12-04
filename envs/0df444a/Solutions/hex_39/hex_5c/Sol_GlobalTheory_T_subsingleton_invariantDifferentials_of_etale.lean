-- Prove2me | solution 1 for GlobalTheory.T.subsingleton_invariantDifferentials_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:53:13.102147+00:00
-- url     : https://prove2.me/submissions/159edfae-1e95-4ccf-901e-3b6b443b0482

import Mathlib
import Definitions.hex_4a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonInvariantDifferentialsOfEtale
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_57.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonInvariantDifferentialsOfEtaleStatement
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_PDivGroup_subsingleton_omega_of_isEt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k), G.IsEt → Subsingleton G.omega ∧ Subsingleton G.dual.dual.omega := by
  first | exact @GlobalTheory.PDivGroup.subsingleton_omega_of_isEt | exact GlobalTheory.PDivGroup.subsingleton_omega_of_isEt | (intros; apply GlobalTheory.PDivGroup.subsingleton_omega_of_isEt <;> assumption)
end _root_.GlobalTheory.T
