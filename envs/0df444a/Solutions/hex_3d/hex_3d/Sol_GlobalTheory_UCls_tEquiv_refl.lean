-- Prove2me | solution 1 for GlobalTheory.UCls.tEquiv_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:55:25.382061+00:00
-- url     : https://prove2.me/submissions/7341463d-dc07-49ec-b96d-88766a178e02

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_5d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivalenceGeneratedTorusRel
import Theorems.hex_9d.hex_05.Thm_GlobalTheory_UCls_isKM_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.AdLat GlobalTheory.UCls
noncomputable section
open GlobalTheory GlobalTheory.UCls
open scoped TensorProduct
open IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.UCls
theorem _root_.solution (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E)) (M : ℕ) (t : RA F E) :
    TEquiv c G L M t t :=
  ⟨1, by simp, 1, isKM_one c G L M, by simp [Algebra.TensorProduct.one_def.symm]⟩
end GlobalTheory.UCls
