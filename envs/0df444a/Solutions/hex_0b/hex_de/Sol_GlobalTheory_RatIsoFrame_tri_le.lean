-- Prove2me | solution 1 for GlobalTheory.RatIsoFrame.tri_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:25:12.453571+00:00
-- url     : https://prove2.me/submissions/d0af8e61-8d3e-4740-8e27-390124ae1994

import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryHermFrameUnipotent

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
theorem _root_.solution (e : Fin r → V) (T : V →ₗ[K] V) (a : Fin r)
    (h : ∀ b < a, T (e b) - e b ∈ Submodule.span K (e '' {c | c < b})) :
    Submodule.span K (e '' {b | b < a}) ≤ (Submodule.span K (e '' {b | b < a})).comap T := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨b, hb, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  have : T (e b) = (T (e b) - e b) + e b := by abel
  rw [this]
  refine Submodule.add_mem _ ?_ (Submodule.subset_span ⟨b, hb, rfl⟩)
  exact Submodule.span_mono (Set.image_mono (f := e) (fun c (hc : c < b) => lt_trans hc hb)) (h b hb)
end GlobalTheory.RatIsoFrame
