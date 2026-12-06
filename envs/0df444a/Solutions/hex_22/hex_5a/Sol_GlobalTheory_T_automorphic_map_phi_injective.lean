-- Prove2me | solution 1 for GlobalTheory.T.automorphic_map_phi_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:27:45.720794+00:00
-- url     : https://prove2.me/submissions/1ec558f7-f028-4980-8ef0-8ccbc531ad28

import Mathlib
import Definitions.hex_20.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicMapPhiInjective
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_78.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicMapPhiInjectiveStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_83.hex_4a.Thm_GlobalTheory_BCT_TrKer_Phi_injective
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, 1 ≤ n → ∀ (S : Set (Pl E)), IsSection S → ∀ (lam : InfinitePlace E → DomWeight n) (K' : ∀ w : Pl E, Subgroup (UL n w)), IsLevelFam (fun w : Pl E => MonoidHom.id (UL n w)) (KL n) K' → Function.Injective (Phi S lam K') := by
  first | exact @GlobalTheory.BCT.TrKer.Phi_injective | exact GlobalTheory.BCT.TrKer.Phi_injective | (intros; apply GlobalTheory.BCT.TrKer.Phi_injective <;> assumption)
end _root_.GlobalTheory.T
