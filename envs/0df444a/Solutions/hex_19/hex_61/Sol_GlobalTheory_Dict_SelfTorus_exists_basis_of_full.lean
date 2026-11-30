-- Prove2me | solution 1 for GlobalTheory.Dict.SelfTorus.exists_basis_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:44:18.723133+00:00
-- url     : https://prove2.me/submissions/cd72d300-a3b2-4c96-aeab-23a13bd0afdc

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PeriodTorusConstantEqBase
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_SW_TensLat_exists_mul_le
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.Dict.SelfTorus
noncomputable section
open GlobalTheory.PerTorus GlobalTheory.TorusAtAssembly
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
private theorem exists_int_ne_zero_smul_mem_of_span_eq_univ {L L' : Lt E r} (hfg : L.FG)
    (hsp : Submodule.span E (L' : Set (Fin r → E)) = ⊤) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ u ∈ L, (n : E) • u ∈ L' := by
  obtain ⟨N, hN, hNL⟩ := TensLat.exists_mul_le hfg hsp
  have hI : Ideal.span {N} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.absNorm_mem (Ideal.span {N}))
  refine ⟨(Ideal.absNorm (Ideal.span {N}) : ℤ),
    by exact_mod_cast mt Ideal.absNorm_eq_zero_iff.mp hI, fun u hu => ?_⟩
  have hcE : ((Ideal.absNorm (Ideal.span {N}) : ℤ) : E) = (c : E) * (N : E) := by
    have h := congrArg (fun z : 𝓞 E => (z : E)) hc
    push_cast at h ⊢
    exact h.symm
  rw [hcE, mul_smul]
  have h := L'.smul_mem c (hNL u hu)
  rw [← algebraMap_smul E c] at h
  exact h
end
end GlobalTheory.Dict.SelfTorus
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SelfTorus
noncomputable section
open GlobalTheory.PerTorus GlobalTheory.TorusAtAssembly
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {X : Data E r}
namespace GlobalTheory.Dict.SelfTorus
theorem _root_.solution {x : Frame X.Ψ r} (ho : X.IsOrtho x) {L : Lt E r} (hfg : L.FG)
    (hsp : Submodule.span E (L : Set (Fin r → E)) = ⊤) :
    ∃ b : Module.Basis (Fin (2 * Fintype.card (I2.Idx (dimPer X)))) ℝ (I2.Vsp (dimPer X)),
      ∀ y, y ∈ I2.lat b ↔ ∃ v ∈ L, scaled X x v = y := by
  classical

  obtain ⟨b₀, hb₀⟩ := GlobalTheory.PerTorus.exists_basis (X := X) (x := x) ho
  obtain ⟨n, hn, hnL⟩ := exists_int_ne_zero_smul_mem_of_span_eq_univ hfg X.Λ_span
  obtain ⟨m, hm, hmΛ⟩ := exists_int_ne_zero_smul_mem_of_span_eq_univ X.Λ_fg hsp
  have hsc : ∀ (k : ℤ) (v : Fin r → E), scaled X x ((k : E) • v) = k • scaled X x v := by
    intro k v
    rw [Int.cast_smul_eq_zsmul, map_zsmul]
  let M : Submodule ℤ (I2.Vsp (dimPer X)) := (L.toAddSubgroup.map (scaled X x)).toIntSubmodule
  have hM : ∀ y, y ∈ M ↔ ∃ v ∈ L, scaled X x v = y := fun y => AddSubgroup.mem_map
  have hsub : ∀ y ∈ M, n • y ∈ I2.lat b₀ := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := (hM y).1 hy
    exact (hb₀ _).2 ⟨(n : E) • v, hnL v hv, hsc n v⟩

  haveI : DiscreteTopology M := by
    let f : M → I2.lat b₀ := fun y => ⟨n • (y : I2.Vsp (dimPer X)), hsub y y.2⟩
    refine DiscreteTopology.of_continuous_injective (f := f) ?_ ?_
    · exact ((continuous_const_smul n).comp continuous_subtype_val).subtype_mk _
    · intro y y' h
      have h0 : n • (y : I2.Vsp (dimPer X)) = n • (y' : I2.Vsp (dimPer X)) := congrArg Subtype.val h
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ] at h0
      exact Subtype.ext (smul_right_injective _ (by exact_mod_cast hn : (n : ℝ) ≠ 0) h0)

  haveI : IsZLattice ℝ M := by
    refine ⟨eq_top_iff.2 ?_⟩
    rw [← ZSpan.span_top b₀]
    refine Submodule.span_le.2 fun z hz => ?_
    obtain ⟨v, hv, rfl⟩ := (hb₀ z).1 hz
    have h1 : m • scaled X x v ∈ M := (hM _).2 ⟨(m : E) • v, hmΛ v hv, hsc m v⟩
    have h2 : scaled X x v = ((m : ℝ)⁻¹) • (m • scaled X x v) := by
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm), one_smul]
    rw [SetLike.mem_coe, h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
  let bZ := Module.Free.chooseBasis ℤ M
  let bR := bZ.ofZLatticeBasis ℝ M
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) =
      Fintype.card (Fin (2 * Fintype.card (I2.Idx (dimPer X)))) := by
    rw [← Module.finrank_eq_card_basis bR, Module.finrank_eq_card_basis b₀]
  refine ⟨bR.reindex (Fintype.equivOfCardEq hcard), fun y => ?_⟩
  rw [← hM]
  show y ∈ Submodule.span ℤ (Set.range (bR.reindex _)) ↔ y ∈ M
  rw [Module.Basis.range_reindex, Module.Basis.ofZLatticeBasis_span]
end GlobalTheory.Dict.SelfTorus
