-- Prove2me | solution 1 for GlobalTheory.ZH.WeightBundle.span_gens_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:36:25.448766+00:00
-- url     : https://prove2.me/submissions/9503941c-b0b8-486c-bdeb-40516a507900

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_69.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSpanRowsOfForallValuationRing
import Definitions.hex_f7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NsmulEqZeroOfCast
import Theorems.hex_8c.hex_b2.Thm_GlobalTheory_ZH_WeightBundle_sum_proj
import Theorems.hex_59.hex_99.Thm_GlobalTheory_ZH_WeightBundle_FF_mem
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WeightBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable (M : RatModel o Ω)
namespace GlobalTheory.ZH.WeightBundle
theorem _root_.solution [IsDomain o] {U₀ : M.Z.Opens} (hA : S.admitted M U₀) (z : M.Z) (hT : S.IsoFree (S.TT M z))
    (hF : ∀ c, S.FF (S.TT M z) c ≠ 0) {ξ : M.Z} (hξ : ξ ∈ U₀) :
    Submodule.span (M.O ξ) (gens S M z) =
      Submodule.span (M.O ξ) (Set.range fun i => Pi.single i (1 : Ω)) := by
  have hO : M.ringOn U₀ ≤ M.O ξ := RatModel.ringOn_le_O hξ
  have hR : S.R ≤ M.O ξ := hA.1.le.trans hO
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨c, k, x₀, i, hk, -, rfl⟩
    refine (RatModel.Lat.mem_const_iff M).2 fun j => ?_
    rw [div_eq_mul_inv]
    exact mul_mem (mul_mem (hR (S.th_mem _)) (hO (hA.1.FF_unit _ _ _ hT hk.1))) (Subalgebra.algebraMap_mem _ _)
  · rintro _ ⟨i, rfl⟩
    obtain ⟨x₀, hx⟩ := hA.1.div z
    have := Fintype.ofFinite (S.TT M z →+ ZMod S.N)
    have e : (Pi.single i (1 : Ω) : S.J → Ω) =
        ∑ c : S.TT M z →+ ZMod S.N, fun j => algebraMap o Ω (S.proj _ c j i) := by
      ext j
      rw [Finset.sum_apply, ← map_sum, ← Matrix.sum_apply, sum_proj S _ hT]
      simp [Matrix.one_apply, Pi.single_apply]
    show (Pi.single i (1 : Ω) : S.J → Ω) ∈ Submodule.span (M.O ξ) (gens S M z)
    rw [e]
    refine sum_mem fun c _ => ?_
    obtain ⟨k, hk⟩ := hA.2 _ c hT (hF c) z
    have hm : S.FF _ c k * (S.th x₀)⁻¹ ∈ M.O ξ := mul_mem (hR (FF_mem S _ _ _)) (hO (hA.1.th_unit _ hx.1))
    have e2 : (fun j => algebraMap o Ω (S.proj _ c j i)) = (⟨_, hm⟩ : M.O ξ) •
        fun j => S.th x₀ / S.FF _ c k * algebraMap o Ω (S.proj _ c j i) := by
      ext j
      have h1 := hx.1
      have h2 := hk.1
      simp only [Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul]
      field_simp
    rw [e2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, k, x₀, i, hk, hx, rfl⟩)
end GlobalTheory.ZH.WeightBundle
