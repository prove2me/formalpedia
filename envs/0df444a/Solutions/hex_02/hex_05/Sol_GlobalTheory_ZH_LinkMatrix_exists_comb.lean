-- Prove2me | solution 1 for GlobalTheory.ZH.LinkMatrix.exists_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:45:43.39648+00:00
-- url     : https://prove2.me/submissions/96c5e2e2-1491-4a52-97e7-36bc6aeab31d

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
import Theorems.hex_a5.hex_e2.Thm_P2M_GlobalTheory_ZH_LinkMatrix_gs_sum__3c81a7c8c762
import Theorems.hex_05.hex_a1.Thm_GlobalTheory_ZH_LinkMatrix_mem_span_pullM
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_0e.hex_5d.Thm_GlobalTheory_EmbPull_gs_pullTo
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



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
theorem _root_.solution (hS : SecBaseChangeAnySt) {R K : Type} [CommRing R] [Field K] (P : PolAV (Sp R)) (n : ℕ)
    (hn : 1 ≤ n) {J : Type} [Fintype J] (s : J → LB.Sec (LPow P.A P.L n (baseOver (Sp R))))
    (hs : ∀ σ : LB.Sec (LPow P.A P.L n (baseOver (Sp R))), ∃ c : J → Γ((baseOver (Sp R)).left, ⊤),
      ∀ j, σ.f j = ∑ i, liftFun P.A _ (c i) * (s i).f j)
    (y : R →+* K) {Y : Scheme.{0}} {g : Y ⟶ P.A.left} {π : Y ⟶ Sp K} (H : IsPullback g π P.A.hom (spMap y)) :
    ∃ h : Y ⟶ (baseOver (Sp R) ⊗ P.A).left, h ≫ (snd (baseOver (Sp R)) P.A).left = g ∧
      ∀ t : LB.Sec (LB.LinComb P.L (K := Fin 1) (fun _ => g) (fun _ => (n : ℤ))), ∃ b : J → K,
        ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (j : Fin 1 → P.L.ι), r z ∈ LB.wchart P.L (fun _ => g) j →
          gs r z (LB.wchart P.L (fun _ => g) j) (t.f j) = ∑ i, constVal (r ≫ π) z (b i) *
            gs (r ≫ h) z (LB.wchart P.L (fun _ => (snd (baseOver (Sp R)) P.A).left) j) ((s i).f j) := by
  let T : Over (Sp R) := Over.mk (spMap y)
  have : IsAffine T.left := inferInstanceAs (IsAffine (Sp K))
  have : IsAffine (baseOver (Sp R)).left := inferInstanceAs (IsAffine (Sp R))
  let h₀ : T ⟶ baseOver (Sp R) := Over.homMk (spMap y) (Category.comp_id _)
  let θ : Y ≅ (T ⊗ P.A).left := H.flip.isoPullback
  have θ₁ : θ.hom ≫ (fst T P.A).left = π := H.flip.isoPullback_hom_fst
  have θ₂ : θ.hom ≫ (snd T P.A).left = g := H.flip.isoPullback_hom_snd
  have θ₃ : θ.inv ≫ g = (snd T P.A).left := H.flip.isoPullback_inv_snd
  refine ⟨θ.hom ≫ (h₀ ▷ P.A).left, by rw [Category.assoc, whisker_snd_left, θ₂], fun t => ?_⟩
  let t' : LB.Sec (LPow P.A P.L n T) := pullTo t θ.inv (fun _ => θ₃)
  have m₁ := mem_span_pullM hS P n hn (T' := T) (IsLocalRing.closedPoint K)
    (fun q => Subsingleton.elim (α := PrimeSpectrum K) _ _) h₀ (SecM.ofSec P.A t')
  have m₂ : SecM.ofSec P.A t' ∈ Submodule.span Γ(T.left, ⊤)
      (Set.range fun i => pullM P.A P.L n h₀ (SecM.ofSec P.A (s i))) := by
    refine Submodule.span_le.2 ?_ m₁
    rintro _ ⟨u, rfl⟩
    obtain ⟨c, hc⟩ := hs (SecM.toSec P.A u)
    have : u = ∑ i, c i • SecM.ofSec P.A (s i) := by
      refine Subtype.ext (funext fun j => ?_)
      rw [Submodule.coe_sum, Finset.sum_apply]
      exact hc j
    rw [this, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [LinearMap.map_smulₛₗ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m₂
  have bij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv
  choose b hb using fun i => bij.2 (c i)
  refine ⟨b, fun Z r z j hz => ?_⟩
  have hz' : (r ≫ θ.hom) z ∈ LB.wchart P.L (fun _ : Fin 1 => (snd T P.A).left) j :=
    wchart_le_of_eq θ.hom (fun _ => θ₂) j hz
  have e₁ := gs_pullTo t θ.inv (fun _ => θ₃) (r ≫ θ.hom) z j hz'
  rw [Category.assoc, θ.hom_inv_id, Category.comp_id] at e₁
  have e₂ : t'.f j = ∑ i, liftFun P.A _ (c i) * (pullS P.A n h₀ (s i)).f j := by
    have := congrArg (fun q => q.1 j) hc
    simp only [Submodule.coe_sum] at this
    exact this.symm.trans (Finset.sum_apply _ _ _)
  refine e₁.symm.trans ((congrArg (gs (r ≫ θ.hom) z _) e₂).trans ?_)
  refine (gs_sum' _ z _ hz' _).trans (Finset.sum_congr rfl fun i _ => (gs_mul _ z _ hz' _ _).trans
    (congrArg₂ (· * ·) ?_ ?_))
  · rw [← hb, ← θ₁, ← Category.assoc]
    exact gs_const (fst T P.A).left (r ≫ θ.hom) z _ hz' (b i)
  · rw [← Category.assoc]
    exact gs_pullTo (s i) _ _ (r ≫ θ.hom) z j hz'
end GlobalTheory.ZH.LinkMatrix
