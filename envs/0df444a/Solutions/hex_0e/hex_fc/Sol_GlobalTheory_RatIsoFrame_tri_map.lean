-- Prove2me | solution 1 for GlobalTheory.RatIsoFrame.tri_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:37:17.769715+00:00
-- url     : https://prove2.me/submissions/b88e41ce-8dd3-4ee0-9738-0f3208c37084

import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryHermFrameUnipotent
import Theorems.hex_0b.hex_de.Thm_GlobalTheory_RatIsoFrame_tri_le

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
theorem _root_.solution (e e' : Fin r → V) (T : V →ₗ[K] V) (hT : ∀ a, T (e' a) = e a)
    (h : ∀ a, e' a - e a ∈ Submodule.span K (e '' {b | b < a})) :
    ∀ a, T (e a) - e a ∈ Submodule.span K (e '' {b | b < a}) := by
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  have hle := tri_le e T a ih
  have : T (e a) - e a = -(T (e' a - e a)) := by rw [map_sub, hT]; abel
  rw [this]; exact Submodule.neg_mem _ (hle (h a))
end GlobalTheory.RatIsoFrame
