-- Prove2me | solution 1 for GlobalTheory.SW.Supp.row_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:46:17.238956+00:00
-- url     : https://prove2.me/submissions/ed16cb2b-1cb5-4c13-9182-49d561e6f64d

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionOverlapEqZeroOutsideLevel
import Theorems.hex_b9.hex_ac.Thm_GlobalTheory_SW_Base_mem_stdL
import Theorems.hex_23.hex_78.Thm_GlobalTheory_SW_Lev_loc_loc
import Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Supp
open Lev TensVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
variable {D : Level X}
namespace GlobalTheory.SW.Supp
theorem _root_.solution {M : ℕ} (hM : (M : 𝓞 E) ∈ D.𝔪) {Λ : Lt E n} (hΛ : Λ ∈ Vset E n M) {L : Lt E r}
    (hL : L ∈ D.lats) {y : Matrix (Fin n) (Fin r) E} (hy : y ∈ tens Λ (D.sh L)) (k : Fin n) :
    y k ∈ loc D.𝔪 (D.𝔪 • X.Λ) := by
  induction hy using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨v, hv, u, hu, rfl⟩ := hx
    obtain ⟨-, -, s, -, hs, h1, -⟩ := hΛ
    obtain ⟨-, t, ht, h2, -⟩ := hL
    obtain ⟨m, hm, m', hm', e⟩ := Ideal.isCoprime_iff_exists.1 D.cop
    have hs' : IsCoprime (Ideal.span {(s : 𝓞 E)}) D.𝔪 := by
      obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hs
      refine cop_iff.2 ⟨(a : 𝓞 E), (b : 𝓞 E) * M, Ideal.mul_mem_left _ _ hM, ?_⟩
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 E) hab
    have hu' : u ∈ loc D.𝔪 (D.𝔪 • X.Λ) :=
      loc_loc (s := m') (cop_iff.2 ⟨1, m, hm, by linear_combination e⟩)
        ⟨t, ht.of_mul_right_left, smul_map_mem LinearMap.id h2 (hu m' hm')⟩
    have hi : IsIntegral ℤ ((s : E) * v k) := (Base.mem_stdL _).1 (h1 v hv) k
    refine loc_loc hs' ?_
    have : (s : 𝓞 E) • vecMulVec v u k = (⟨_, hi⟩ : 𝓞 E) • u := by
      funext i
      exact (mul_assoc (s : E) (v k) (u i)).symm
    rw [this]
    exact Submodule.smul_mem _ _ hu'
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx
end GlobalTheory.SW.Supp
