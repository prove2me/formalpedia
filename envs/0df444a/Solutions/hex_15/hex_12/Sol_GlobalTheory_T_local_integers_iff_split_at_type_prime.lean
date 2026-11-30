-- Prove2me | solution 1 for GlobalTheory.T.local_integers_iff_split_at_type_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:14:17.601545+00:00
-- url     : https://prove2.me/submissions/c05305e3-24b5-46e3-a456-7071466f857e

import Mathlib
import Definitions.hex_fe.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIntegersIffSplitAtTypePrime
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_af.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIntegersIffSplitAtTypePrimeStatement
import Theorems.hex_27.hex_98.Thm_GlobalTheory_St_G_intV_iff_sp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (gp : Fin 2 → ℕ) (G : GLoc F E cm.sig gp), (∀ i, (gp i).Prime) → (∀ i, SplitsIn E (gp i)) → ∀ (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)) (hv : (gp i : 𝓞 F) ∈ v.asIdeal) (x : E ⊗[F] v.adicCompletion F), x ∈ intV E v ↔ (G.sp i v hv x).1 ∈ v.adicCompletionIntegers F ∧ (G.sp i v hv x).2 ∈ v.adicCompletionIntegers F := by
  first | exact @GlobalTheory.St.G.intV_iff_sp | exact GlobalTheory.St.G.intV_iff_sp | (intros; apply GlobalTheory.St.G.intV_iff_sp <;> assumption)
end _root_.GlobalTheory.T
