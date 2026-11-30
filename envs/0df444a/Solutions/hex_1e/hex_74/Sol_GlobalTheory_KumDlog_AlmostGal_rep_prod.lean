-- Prove2me | solution 1 for GlobalTheory.KumDlog.AlmostGal.rep_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:27:20.702844+00:00
-- url     : https://prove2.me/submissions/7ea33ac9-ee41-4aeb-8ec4-801af7d8198b

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_61.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaSubOneMemSpanGaloisDifferencesStatement
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_f8.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostGaloisCoordinates
import Theorems.hex_8d.hex_60.Thm_GlobalTheory_KumDlog_AlmostGal_rep_congr
import Theorems.hex_69.hex_04.Thm_GlobalTheory_KumDlog_AlmostGal_rep_const
import Theorems.hex_bd.hex_0d.Thm_GlobalTheory_KumDlog_AlmostGal_rep_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
noncomputable section
open GlobalTheory GlobalTheory.KumDlog GlobalTheory.KumDlog.AlmostGal
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {C : Subalgebra (O0 p) Ω} {H : Subgroup (Gal p Ω)}
namespace GlobalTheory.KumDlog.AlmostGal
theorem _root_.solution {α : Type*} (s : Finset α) (F : α → Gal p Ω → Ω)
    (hF : ∀ a ∈ s, Rep C H (F a)) : Rep C H (fun h => ∏ a ∈ s, F a h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (rep_const (H := H) C.one_mem)
  | insert a s ha ih =>
    refine rep_congr (rep_mul (hF a (by simp)) (ih fun b hb => hF b (by simp [hb])))
      fun h _ => ?_
    rw [Finset.prod_insert ha]
end GlobalTheory.KumDlog.AlmostGal
