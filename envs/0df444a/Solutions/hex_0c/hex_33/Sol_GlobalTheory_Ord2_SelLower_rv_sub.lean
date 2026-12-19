-- Prove2me | solution 1 for GlobalTheory.Ord2.SelLower.rv_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T16:33:28.352637+00:00
-- url     : https://prove2.me/submissions/740db342-3159-4106-acae-ec8131516d7b

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryInertiaIndependent
import Definitions.hex_f0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerModPrimePowInjectsResidualSelmer
import Theorems.hex_39.hex_12.Thm_GlobalTheory_Ord2_SelLower_rv_apply
import Theorems.hex_5e.hex_c8.Thm_GlobalTheory_Ord2_SelLower_subV
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.SelLower
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2.SelLower
theorem _root_.solution {c : Coef l} {n : ℕ} {a b : Fin 2 → Qbar l} (ha : ∀ i, a i ∈ c.O) (hb : ∀ i, b i ∈ c.O) :
    rv c n (a - b) = rv c n a - rv c n b := by
  funext i
  rw [rv_apply (subV ha hb)]
  show _ = rv c n a i - rv c n b i
  rw [rv_apply ha, rv_apply hb, ← map_sub]
  rfl
end GlobalTheory.Ord2.SelLower
