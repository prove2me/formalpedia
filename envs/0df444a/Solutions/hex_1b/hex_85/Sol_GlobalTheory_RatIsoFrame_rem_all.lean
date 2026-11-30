-- Prove2me | solution 1 for GlobalTheory.RatIsoFrame.rem_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:59:26.731647+00:00
-- url     : https://prove2.me/submissions/1b418531-e777-43af-83a1-c4b6e5db5421

import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryHermFrameUnipotent
import Theorems.hex_ac.hex_ed.Thm_GlobalTheory_RatIsoFrame_rem_perp
import Theorems.hex_90.hex_78.Thm_GlobalTheory_RatIsoFrame_spanR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open scoped BigOperators
open GlobalTheory GlobalTheory.RatIsoFrame
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  (H : Formalism.HermitianLatticeCounting.S6.HermSpace K V) {r : ℕ}
namespace GlobalTheory.RatIsoFrame
theorem _root_.solution (e f e' f' : Fin r → V) (z z' : V) (he'e : ∀ a b, H.B (e' a) (e' b) = 0) (hf'f : ∀ a b, H.B (f' a) (f' b) = 0)
    (he'f : ∀ a b, H.B (e' a) (f' b) = if a = b then 1 else 0)
    (he'z : ∀ a, H.B (e' a) z' = 0) (hf'z : ∀ a, H.B (f' a) z' = 0) (hzz'0 : H.B z' z' ≠ 0)
    (hsp : ∀ a, e a ∈ Submodule.span K (Set.range e')) (hzd : z' - z ∈ Submodule.span K (Set.range e))
    (u : V) :
    (∀ a, H.B (u - crd H e' f' z' e' f' z' u) (e' a) = 0) ∧ (∀ a, H.B (u - crd H e' f' z' e' f' z' u) (f' a) = 0) ∧
      H.B (u - crd H e' f' z' e' f' z' u) z' = 0 ∧ (∀ a, H.B (u - crd H e' f' z' e' f' z' u) (e a) = 0) ∧
      H.B (u - crd H e' f' z' e' f' z' u) z = 0 := by
  obtain ⟨h1, h2, h3⟩ := rem_perp H e' f' z' he'e hf'f he'f he'z hf'z hzz'0 u
  have h4 : ∀ a, H.B (u - crd H e' f' z' e' f' z' u) (e a) = 0 :=
    fun a => spanR H (by rintro _ ⟨b, rfl⟩; exact h1 b) _ (hsp a)
  have h5 : H.B (u - crd H e' f' z' e' f' z' u) (z' - z) = 0 := spanR H (by rintro _ ⟨b, rfl⟩; exact h4 b) _ hzd
  refine ⟨h1, h2, h3, h4, ?_⟩
  have : H.B (u - crd H e' f' z' e' f' z' u) z = H.B (u - crd H e' f' z' e' f' z' u) z' - H.B (u - crd H e' f' z' e' f' z' u) (z' - z) := by
    rw [map_sub (H.B (u - crd H e' f' z' e' f' z' u)) z' z, sub_sub_cancel]
  rw [this, h3, h5, sub_zero]
end GlobalTheory.RatIsoFrame
