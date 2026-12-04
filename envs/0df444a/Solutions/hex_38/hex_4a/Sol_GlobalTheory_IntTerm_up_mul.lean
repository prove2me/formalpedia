-- Prove2me | solution 1 for GlobalTheory.IntTerm.up_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:25:05.851307+00:00
-- url     : https://prove2.me/submissions/c37698e1-4564-464b-a1ca-c4bcc9b72a9a

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Theorems.hex_f2.hex_6a.Thm_GlobalTheory_IntTerm_up_tri
import Theorems.hex_8c.hex_81.Thm_GlobalTheory_IntTerm_mul_diag
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f9.hex_4f.Thm_GlobalTheory_SgGlob_IsoRig_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable {m : ℕ} {u v : Matrix (Fin m) (Fin m) E}
namespace GlobalTheory.IntTerm
theorem _root_.solution (hu : IsUp u) (hv : IsUp v) : IsUp (u * v) := fun i j =>
  ⟨fun h => (up_tri hu).mul (up_tri hv) h, fun h => by
    subst h; rw [mul_diag (up_tri hu) (up_tri hv), (hu i i).2 rfl, (hv i i).2 rfl, one_mul]⟩
end GlobalTheory.IntTerm
