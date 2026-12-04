-- Prove2me | solution 1 for GlobalTheory.ZH.LinkMatrix.mem_span_pullM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:14:34.99494+00:00
-- url     : https://prove2.me/submissions/93aaf33c-6b9c-4590-9a56-eecca91b9242

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_d8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleAdaptedBasisLinkMatrix
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_0b.hex_e0.Thm_GlobalTheory_EmbPull_exists_pow_extend_secM
import Theorems.hex_a8.hex_fc.Thm_GlobalTheory_VVRank_exists_basis
import Theorems.hex_d3.hex_13.Thm_GlobalTheory_VVRank_pullM_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LinkMatrix
open GlobalTheory.VVRank GlobalTheory.EmbPull GlobalTheory.FieldBaseChange
namespace GlobalTheory.ZH.LinkMatrix
theorem _root_.solution (hS : SecBaseChangeAnySt) {S : Scheme.{0}} (P : PolAV S) (n : ℕ) (hn : 1 ≤ n)
    {T T' : Over S} [IsAffine T.left] [IsAffine T'.left] (p : T'.left) (hp : ∀ q, q = p) (h : T' ⟶ T)
    (x : SecM P.A P.L n T') : x ∈ Submodule.span Γ(T'.left, ⊤) (Set.range (pullM P.A P.L n h)) := by
  obtain ⟨V, hV, b, hb⟩ := hS S P n hn (T.hom (h.left p))
  obtain ⟨f, hf, hpf⟩ := (isAffineOpen_top T.left).exists_basicOpen_le (V := T.hom ⁻¹ᵁ V) ⟨h.left p, hV⟩ trivial
  let W := T.left.basicOpen f
  let l : overRes W ⟶ overRes (T := baseOver S) V := Over.homMk
    (IsOpenImmersion.lift V.ι (W.ι ≫ T.hom) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact hf y.2)) ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (IsOpenImmersion.lift_fac _ _ _))
  let k₀ : T'.left ⟶ W.toScheme := IsOpenImmersion.lift W.ι h.left (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      rw [hp y]
      exact hpf)
  have hk₀ : k₀ ≫ W.ι = h.left := IsOpenImmersion.lift_fac _ _ _
  let k : T' ⟶ overRes W := Over.homMk k₀ (by
    change k₀ ≫ W.ι ≫ T.hom = T'.hom
    rw [← Category.assoc, hk₀, Over.w])
  have hk : k ≫ overResι W = h := Over.OverMorphism.ext hk₀
  obtain ⟨c, hc⟩ := exists_basis P n b hb T' (k ≫ l)
  have hu : IsUnit (h.left.appTop.hom f) := by
    refine T'.left.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y _ => ?_
    have : y ∈ T'.left.basicOpen (h.left.appTop.hom f) := by
      rw [← Scheme.preimage_basicOpen_top, hp y]; exact hpf
    exact (Scheme.mem_basicOpen_top _ _ _).1 this
  rw [← c.sum_repr x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  obtain ⟨m, u, hu'⟩ := exists_pow_extend_secM P n f (pullM P.A P.L n l (SecM.ofSec P.A (b i)))
  have e₁ := congrArg (pullM P.A P.L n k) hu'
  rw [LinearMap.map_smulₛₗ, pullM_comp _ P.isLB, pullM_comp _ P.isLB, hk, ← hc] at e₁
  have e₂ : k.left.appTop.hom ((overResι W).left.appTop.hom (f ^ m)) = h.left.appTop.hom f ^ m :=
    (congrArg (fun q => q.left.appTop.hom (f ^ m)) hk).trans (map_pow h.left.appTop.hom f m)
  rw [e₂] at e₁
  obtain ⟨v, hv⟩ := (hu.pow m).exists_left_inv
  have : c i = v • pullM P.A P.L n h u := by rw [e₁, smul_smul, hv, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
end GlobalTheory.ZH.LinkMatrix
