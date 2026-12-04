-- Prove2me | Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T19:30:15.409609+00:00
-- url     : https://prove2.me/theorems/25bc651b-984e-52c9-910f-946812015e0b
-- title:
--   Mul Bound At Base Change
-- statement:
--   Definitions and structural lemmas for Mul Bound At Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtBaseChange.lean

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_df.hex_ef.Thm_GlobalTheory_Adelic_HeightExt_sum_comp_algebraMap
import Theorems.hex_43.hex_01.Thm_GlobalTheory_Adelic_projSys_indep
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c8.hex_a3.Thm_GlobalTheory_HermTools_isExtension_extMap
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_f2.hex_ff.Thm_GlobalTheory_HilbertSamuel_Data_finrank_V_baseChange
import Theorems.hex_9f.hex_44.Thm_GlobalTheory_HilbertSamuel_Data_nrm_toExtV
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_da.hex_53.Thm_GlobalTheory_Vanishing_VanishesTo_pullChart
import Theorems.hex_b8.hex_e3.Thm_GlobalTheory_Vanishing_germ_pullChart
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
namespace GlobalTheory.Vanishing
open H0
variable {Y T : Scheme.{0}} {k k' : Type} [CommRing k] [CommRing k'] {p : Y ⟶ Sp k} {q : T ⟶ Sp k'} {φ : k →+* k'}
  {r : T ⟶ Y} {P B N : LB Y} {P' B' N' : LB T} {O : Y.Opens} {W : T.Opens}
theorem pullChart_ofSec (a : ChartPull B' B r) (hq : r ≫ p = q ≫ spMap φ) (h : W ≤ r ⁻¹ᵁ O) (s : B.Sec) :
    pullChart a hq h (H0.ofSec p O s) = H0.ofSec q W (GlobalTheory.chartSec a s) :=
  LB.sec_ext fun i => fun_ext_ger fun z hz => by
    change germ i z hz.1 hz.2 _ = germ i z hz.1 hz.2 _
    rw [germ_pullChart, germ_ofSec]
    exact (congrArg _ (germ_ofSec _ _ _ _ s)).trans (ger_appLE r _ z hz.2 _).symm
theorem pullChart_mul (C : ProdChart P B N) (C' : ProdChart P' B' N') (a : ChartPull P' P r) (b : ChartPull B' B r)
    (c : ChartPull N' N r) (hC : ∀ t, ∃ s, a.idx (C'.a t) = C.a s ∧ b.idx (C'.b t) = C.b s ∧ c.idx (C'.c t) = C.c s)
    (hq : r ≫ p = q ≫ spMap φ) (h : W ≤ r ⁻¹ᵁ O) (σ : H0 p P O) (f : H0 p B O) :
    pullChart c hq h (C.mul σ f) = C'.mul (pullChart a hq h σ) (pullChart b hq h f) :=
  C'.sec_ext fun t z hz ha hb hc => by
    obtain ⟨s, e₁, e₂, e₃⟩ := hC t
    have key (y hy i j l) (e₁ : i = C.a s) (e₂ : j = C.b s) (e₃ : l = C.c s) (hi hj hl) :
        germ l y hy hl (C.mul σ f) = germ i y hy hi σ * germ j y hy hj f := by
      subst e₁ e₂ e₃
      exact C.germ_mul σ f s y hy hi hj hl
    rw [C'.germ_mul _ _ t z hz ha hb hc, germ_pullChart, germ_pullChart, germ_pullChart, ← map_mul]
    exact congrArg _ (key _ _ _ _ _ e₁ e₂ e₃ _ _ _)
end GlobalTheory.Vanishing
namespace GlobalTheory.HermTools
end GlobalTheory.HermTools
namespace GlobalTheory.Adelic.HermSys
variable {F : Type} [Field F] [NumberField F] {T : HermSys F} (E : Type) [Field E] [NumberField E] [Algebra F E]
theorem normAt_baseChange (τ : E →+* ℂ) (u : Fin T.N → F) :
    (T.baseChange E).normAt τ (fun j => algebraMap F E (u j)) = T.normAt (τ.comp (algebraMap F E)) u := rfl
theorem NormsLe.baseChange (h : T.NormsLe) : (T.baseChange E).NormsLe :=
  fun k τ => (normAt_baseChange E τ (T.w.col k)).trans_le (h k _)
end GlobalTheory.Adelic.HermSys
namespace GlobalTheory.HilbertSamuel
variable {F : Type} [Field F] [NumberField F]
theorem meanLog_baseChange (E : Type) [Field E] [NumberField E] [Algebra F E] (β : (F →+* ℂ) → ℝ) :
    meanLog E (fun τ => β (τ.comp (algebraMap F E))) = meanLog F β := by
  have h₁ : (Module.finrank F E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [meanLog, meanLog, ← Module.finrank_mul_finrank ℚ F E, Nat.cast_mul,
    Adelic.HeightExt.sum_comp_algebraMap fun σ => Real.log (β σ), mul_comm (Module.finrank ℚ F : ℝ),
    mul_div_mul_left _ _ h₁]
namespace Geo
variable (G : Geo F) (E : Type) [Field E] [NumberField E] [Algebra F E]
theorem toExt_mulW (j : ℕ) (u : Fin G.N → F) (f : G.Sec j) :
    G.toExt E (j + 1) (G.mulW j u f) = (G.baseChange E).mulW j (algebraMap F E ∘ u) (G.toExt E j f) := by
  refine (pullChart_mul _ (oneChart (isLB_tens (G.baseChange E).K.isLB (G.baseChange E).isLBA) (G.baseChange E).isLB
    (Nat.cast_succ j).symm) (GlobalTheory.chartPullPull G.L (G.fst E)) (G.chartAdj E j) (G.chartAdj E (j + 1))
    (fun t => ⟨((t.1.1 PUnit.unit, t.1.2 PUnit.unit), t.2 PUnit.unit), rfl, rfl, rfl⟩) _ le_rfl _ f).trans ?_
  refine congrArg (fun s => ProdChart.mul _ s _) ?_
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (map_smulₛₗ _ _ _).trans (congrArg _ (pullChart_ofSec _ _ _ (G.b k)))
def chartAdj₂ (j : ℕ) : ChartPull ((G.baseChange E).adj₂ j) (G.adj₂ j) (G.fst E) :=
  chartPullTwist (chartPullTens (GlobalTheory.chartPullPull G.K.bundle _) (GlobalTheory.chartPullPull G.L₂ _))
    (GlobalTheory.chartPullPull G.L _) (j + G.D)
def toExt₂ (j : ℕ) : H0 G.str (G.adj₂ j) ⊤ →ₛₗ[algebraMap F E]
    H0 (G.baseChange E).str ((G.baseChange E).adj₂ j) ⊤ :=
  pullChart (G.chartAdj₂ E j) (G.isPullback_fst E).w le_top
end Geo
namespace Data
variable {X : Data F} (E : Type) [Field E] [NumberField E] [Algebra F E]
variable (X) in

theorem toExtV_mem {j : ℕ} {x : X.V j} (hx : x ∈ X.M j) : X.toExtV E j x ∈ (X.baseChange E).M j :=
  (Submodule.subset_span ⟨x, hx, rfl⟩ : extMap (X.toExt E j) (X.V j) x ∈
    Submodule.span (𝓞 E) (extMap (X.toExt E j) (X.V j) '' X.M j))
theorem MulStable.baseChange (h : X.MulStable) : (X.baseChange E).MulStable := fun j hj w hw f hf => by
  let X' := X.baseChange E
  let S := (X'.M (j + 1)).map ((X'.V (j + 1)).subtype.restrictScalars (𝓞 E))
  change X'.mulW j w f ∈ S
  induction hw using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [← algebraMap_smul E, map_smul, LinearMap.smul_apply, algebraMap_smul]; exact S.smul_mem _ ha
  | mem w hw =>
    obtain ⟨k, rfl⟩ := hw
    induction hf using Submodule.span_induction with
    | zero => exact (map_zero (X'.mulW j _)).symm ▸ zero_mem _
    | add a b _ _ ha hb => exact (map_add (X'.mulW j _) _ _).symm ▸ add_mem ha hb
    | smul c a _ ha =>
      exact (map_smul (X'.mulW j _) (algebraMap _ E c) _).symm ▸ S.smul_mem c ha
    | mem f hf =>
      obtain ⟨f, hf, rfl⟩ := hf
      obtain ⟨g, hg, e⟩ := h j hj _ (Submodule.subset_span ⟨k, rfl⟩) f hf
      exact ⟨_, X.toExtV_mem E hg, (congrArg (X.toExt E (j + 1)) e).trans (X.toExt_mulW E j _ _)⟩
variable (X) in

theorem latRank_M_baseChange (j : ℕ) : latRank E ((X.baseChange E).M j) = latRank F (X.M j) := by
  rw [latRank_M, latRank_M, finrank_V_baseChange]
theorem ShortFamily.baseChange {j : ℕ} {Λ : ℝ} (h : X.ShortFamily j Λ) : (X.baseChange E).ShortFamily j Λ := by
  obtain ⟨v, h₁, h₂, h₃⟩ := h
  have e := X.latRank_M_baseChange E j
  exact ⟨fun i => X.toExtV E j (v (i.cast e)), fun i => X.toExtV_mem E (h₁ _),
    ((X.isExtension_extMap E j).indep _ v h₂).comp _ (Fin.cast_injective e),
    fun i τ => (X.nrm_toExtV E j τ _).trans_le (h₃ _ _)⟩
theorem ShortFamilyMean.baseChange {j : ℕ} {Λ : ℝ} (h : X.ShortFamilyMean j Λ) :
    (X.baseChange E).ShortFamilyMean j Λ := by
  obtain ⟨v, h₁, h₂, h₃⟩ := h
  have e := X.latRank_M_baseChange E j
  refine ⟨fun i => X.toExtV E j (v (i.cast e)), fun i => X.toExtV_mem E (h₁ _),
    ((X.isExtension_extMap E j).indep _ v h₂).comp _ (Fin.cast_injective e), fun i => le_of_eq_of_le ?_ (h₃ (i.cast e))⟩
  exact (congrArg _ (funext fun τ => X.nrm_toExtV E j τ _)).trans
    (meanLog_baseChange E fun σ => (X.nm j).nrm σ (v (i.cast e)))
end Data
end GlobalTheory.HilbertSamuel


