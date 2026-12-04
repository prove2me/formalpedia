-- Prove2me | solution 1 for GlobalTheory.ParHecke.CosetSubL.exists_rowKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:21:24.885886+00:00
-- url     : https://prove2.me/submissions/938349af-72b7-494c-8c70-bc9cef54796f

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_47.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumIntegralIndicatorCosetsSubspacesContaining
import Theorems.hex_4a.hex_b9.Thm_GlobalTheory_ParHecke_CosetSubL_exists_gl_map_eq
import Theorems.hex_fa.hex_13.Thm_GlobalTheory_ParHecke_CosetSubL_rank_projE
import Theorems.hex_7e.hex_a4.Thm_GlobalTheory_ParHecke_CosetSubL_isUnit_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ParHecke GlobalTheory.ParHecke.CosetSubL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n m : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.ParHecke.CosetSubL
theorem _root_.solution (s : Finset n) (U : Submodule 𝓀[k] (n → 𝓀[k]))
    (hU : Module.finrank 𝓀[k] U + s.card = Fintype.card n) : ∃ κ : GL n 𝒪[k], rowKer s κ = U := by
  have h0 : Module.finrank 𝓀[k] (LinearMap.ker (projE 𝓀[k] s).mulVecLin) + s.card = Fintype.card n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (projE 𝓀[k] s).mulVecLin
    have h2 := rank_projE 𝓀[k] s
    rw [Matrix.rank] at h2
    rw [Module.finrank_fintype_fun_eq_card] at h1
    omega
  obtain ⟨g, hg⟩ := exists_gl_map_eq 𝒪[k] n U (LinearMap.ker (projE 𝓀[k] s).mulVecLin) (by omega)
  refine ⟨g⁻¹, ?_⟩
  have hinj : Function.Injective (red (k := k) g.1).mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_red g))
  rw [rowKer, inv_inv, mulVecLin_mul, LinearMap.ker_comp, ← hg, Submodule.comap_map_eq_of_injective hinj]
end GlobalTheory.ParHecke.CosetSubL
