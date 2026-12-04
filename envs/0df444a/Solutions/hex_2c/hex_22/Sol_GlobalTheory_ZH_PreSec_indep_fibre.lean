-- Prove2me | solution 1 for GlobalTheory.ZH.PreSec.indep_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:51:29.785775+00:00
-- url     : https://prove2.me/submissions/9ca466c0-91ff-4f5b-b084-92fbe1a5fc73

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_a4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsFSum
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_8c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ISupNonzeroLocusSecComb
import Theorems.hex_ac.hex_64.Thm_GlobalTheory_ZH_PreSec_eq_zero_of_valR
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_26.hex_94.Thm_GlobalTheory_SecAff_isPullSec_iff
import Theorems.hex_9d.hex_71.Thm_GlobalTheory_SecAff_map_mem_span
import Theorems.hex_ed.hex_0f.Thm_GlobalTheory_SecAff_pull_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_66.hex_51.Thm_GlobalTheory_Specialise_Specializes_valR_eq
import Theorems.hex_b3.hex_95.Thm_GlobalTheory_Specialise_exists_lift
import Theorems.hex_de.hex_7e.Thm_GlobalTheory_exists_sections_span_affine
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_isReduced_scheme_of_smooth_of_isIntegrallyClosed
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
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PreSec
open GlobalTheory.Points GlobalTheory.ExpansionLinear
open GlobalTheory.SecAff
namespace GlobalTheory.ZH.PreSec
theorem _root_.solution (hS : SecBaseChangeSt) {S : Scheme.{0}} [IsLocallyNoetherian S] [IsAffine S] (P : PolAV S) {n : ℕ}
    (hn : 1 ≤ n) {J : Type} [Fintype J] (hJ : Fintype.card J = n ^ P.g)
    (s : J → LB.Sec (LPow P.A P.L n (baseOver S)))
    (hs : ∀ σ : LB.Sec (LPow P.A P.L n (baseOver S)), ∃ c : J → Γ((baseOver S).left, ⊤),
      ∀ j, σ.f j = ∑ i, liftFun P.A _ (c i) * (s i).f j)
    {K : Type} [Field K] [IsAlgClosed K] (x : Sp K ⟶ S) (c : J → K)
    (hc : ∀ (r : Sp K ⟶ (baseOver S ⊗ P.A).left) (j), r ≫ (fst (baseOver S) P.A).left = x →
      ⊤ ≤ r ⁻¹ᵁ (LPow P.A P.L n (baseOver S)).U j → ∑ l, c l * valR r _ ((s l).f j) = 0) : c = 0 := by
  obtain ⟨V, hV, b, hb⟩ := hS S P n hn (x (IsLocalRing.closedPoint K))
  obtain ⟨t₀, ht₀⟩ := exists_lift (T := baseOver S) (T' := Over.mk x) (Over.homMk x (Category.comp_id _)) V
    (fun y => by rw [Subsingleton.elim (α := PrimeSpectrum K) y (IsLocalRing.closedPoint K)]; exact hV)
  let t : Spec (CommRingCat.of K) ⟶ (overRes (T := baseOver S) V).left := t₀.left
  have ht : (baseAt t).hom = x := Over.w t₀
  have hA : IsAffine (baseAt t).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of K)))
  have : Nontrivial Γ((baseAt t).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  obtain ⟨h₁, h₂⟩ := hb K t (fun i => SecM.toSec P.A (pull P.A P.L n (homAt t) (SecM.ofSec P.A (b i))))
    (fun i => (isPullSec_iff P.A P.L n _ _ _).2 rfl)
  have hrk := (Module.finrank_eq_card_basis (Module.Basis.mk h₁ h₂.ge)).trans (Fintype.card_fin _)
  let k : baseAt t ⟶ baseOver S := Over.homMk (baseAt t).hom (Category.comp_id _)
  obtain ⟨m, b₀, hb₀⟩ := GlobalTheory.exists_sections_span_affine hS S P n hn ⊤ (isAffineOpen_top S)
  obtain ⟨e, -⟩ := exists_lift (T := baseOver S) (𝟙 _) ⊤ (fun _ => trivial)
  have h₃ := hb₀ (baseAt t) (k ≫ e) (fun i => SecM.toSec P.A (pull P.A P.L n (k ≫ e) (SecM.ofSec P.A (b₀ i))))
    (fun i => (isPullSec_iff P.A P.L n _ _ _).2 rfl)
  have hcomb : ∀ (T : Over S) (d : J → Γ(T.left, ⊤)) (v : J → SecM P.A P.L n T) (j),
      (∑ l, d l • v l).1 j = ∑ l, liftFun P.A _ (d l) * (v l).1 j := fun T d v j => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    rfl
  have h₄ : ⊤ ≤ Submodule.span Γ((baseAt t).left, ⊤)
      (Set.range fun l => pull P.A P.L n k (SecM.ofSec P.A (s l))) := by
    refine h₃.ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨d, hd⟩ := hs (SecM.toSec P.A (pull P.A P.L n e (SecM.ofSec P.A (b₀ i))))
    have := map_mem_span (pull P.A P.L n k) (fun l => SecM.ofSec P.A (s l)) (pull P.A P.L n e (SecM.ofSec P.A (b₀ i)))
      ((Submodule.mem_span_range_iff_exists_fun _).2
        ⟨d, Subtype.ext (funext fun j => (hcomb _ d _ j).trans (hd j).symm)⟩)
    rw [pull_pull] at this
    exact this
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank h₄ (hJ.trans hrk.symm)
  have := P.isAb.smooth
  have hsm : Smooth (fst (baseAt t) P.A).left := inferInstanceAs (Smooth (pullback.fst (baseAt t).hom P.A.hom))
  have : IsReduced (baseAt t ⊗ P.A).left := isReduced_scheme_of_smooth_of_isIntegrallyClosed K (fst (baseAt t) P.A).left
  have h0 := Fintype.linearIndependent_iff.1 hli (fun l => (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (c l))
    (Subtype.ext (funext fun j => (hcomb _ _ _ j).trans (eq_zero_of_valR (K := K) (fst (baseAt t) P.A).left _ _
      fun p hp hU => ?_)))
  · funext l
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).1
      ((h0 l).trans (map_zero _).symm)
  refine Eq.trans ?_ (hc (p ≫ (k ▷ P.A).left) j ?_ (le_preimage_comp p _ (chart_le P.A P.L n k j) hU))
  · refine (valR_eq p _ hU _).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => (map_mul _ _ _).trans ?_))
    refine congrArg₂ (· * ·) ((valR_eq p _ hU _).symm.trans ?_) ((valR_eq p _ hU _).symm.trans
      (valR_appLE p _ (chart_le P.A P.L n k j) hU _))
    exact valR_constFn_of_section (fst (baseAt t) P.A).left p hp _ hU (c l)
  · rw [Category.assoc, whisker_fst_left, ← Category.assoc, hp, Category.id_comp]
    exact ht
end GlobalTheory.ZH.PreSec
