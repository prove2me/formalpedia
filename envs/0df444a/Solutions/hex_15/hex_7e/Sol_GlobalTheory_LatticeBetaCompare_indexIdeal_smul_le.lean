-- Prove2me | solution 1 for GlobalTheory.LatticeBetaCompare.indexIdeal_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:54.74418+00:00
-- url     : https://prove2.me/submissions/2a3f591d-89cf-403b-9295-64a0d42253ed

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ReflexNormIndexIdeal
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeBetaCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.GenusLatCompare
open scoped nonZeroDivisors Pointwise
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
omit [NumberField E]
namespace GlobalTheory.LatticeBetaCompare
theorem _root_.solution (L' L : Submodule (𝓞 E) (Fin n → E)) :
    indexIdeal L' L • detSpan L' ≤ detSpan L := by
  rw [indexIdeal, detSpan, Submodule.span_smul_span, Submodule.span_le]
  rintro _ ⟨a, ⟨g, hg, ha⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨fun i => g (v i), fun i => hg _ (hv i), ?_⟩
  have : (Matrix.of fun i j => g (v j) i) = LinearMap.toMatrix' g * Matrix.of fun i j => v j i := by
    ext i j
    rw [Matrix.of_apply, ← LinearMap.toMatrix'_mulVec]
    rfl
  rw [this, Matrix.det_mul, LinearMap.det_toMatrix', ← ha]
  rfl
end GlobalTheory.LatticeBetaCompare
