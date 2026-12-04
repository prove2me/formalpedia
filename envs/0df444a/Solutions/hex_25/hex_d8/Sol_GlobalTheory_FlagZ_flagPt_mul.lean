-- Prove2me | solution 1 for GlobalTheory.FlagZ.flagPt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:54:46.584814+00:00
-- url     : https://prove2.me/submissions/20ee5c82-558d-444a-a977-c83b3fce6aa3

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Theorems.hex_e2.hex_55.Thm_GlobalTheory_FlagZ_minor_mul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
open GlobalTheory GlobalTheory.FlagZ
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
  {A B : Type} [CommRing A] [CommRing B]
namespace GlobalTheory.FlagZ
theorem _root_.solution (g b : ι → GL (Fin N) A)
    (hb : ∀ k (i j : Fin N), (j : ℕ) < l k → (l k : ℕ) ≤ i → (b (a k)).1 i j = 0) :
    flagPt a l (g * b) = flagPt a l g := by
  refine ((flagPt_eq_iff a l _ _).2 fun k => ?_).symm
  have h (g : GL (Fin N) A) := minor_mul g.1 (b (a k)).1 (l k) (hb k)
  have hu : IsUnit ((b (a k)).1.submatrix (Fin.castLE (l k).is_le) (Fin.castLE (l k).is_le)).det := by
    refine Ideal.span_singleton_eq_top.1 (top_le_iff.1 ((span_plVec (b (a k)) (l k)).ge.trans ?_))
    refine Ideal.span_le.2 (Set.range_subset_iff.2 fun c => Ideal.mem_span_singleton.2 ?_)
    have := h 1 ((rowsEquiv _ _).symm c)
    rw [Units.val_one, one_mul] at this
    exact Dvd.intro_left _ this.symm
  exact ⟨hu.unit, fun I => (h _ I).trans (mul_comm _ _)⟩
end GlobalTheory.FlagZ
