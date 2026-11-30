-- Prove2me | solution 1 for GlobalTheory.existsUnique_extension_of_finite_specializations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:28:38.002996+00:00
-- url     : https://prove2.me/submissions/7343971e-d87a-4a03-954b-1b9a3795f149

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteOfIsClosedOfFiniteInterClosedPoints
import Theorems.hex_f3.hex_a8.Thm_GlobalTheory_finite_of_isClosed_of_finite_inter_closedPoints
import Theorems.hex_71.hex_40.Thm_GlobalTheory_finite_pullback_over_closedPoint
import Theorems.hex_56.hex_ae.Thm_GlobalTheory_locallyQuasiFinite_of_finite_fibres_closedPoints
import Theorems.hex_84.hex_17.Thm_GlobalTheory_isIso_of_isProper_of_quasiFinite_of_birational
import Theorems.hex_34.hex_5d.Thm_GlobalTheory_jacobsonSpace_of_locallyOfFiniteType_int
import Theorems.hex_ff.hex_31.Thm_GlobalTheory_padicAlgCl_integral_points
import Theorems.hex_a4.hex_c5.Thm_GlobalTheory_subset_of_isOpen_of_closedPoints
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
local notation "OO" p:max => (Valuation.valuationSubring (Valued.v : Valuation (PadicAlgCl p) NNReal))
local notation "cPt" p:max => (IsLocalRing.closedPoint (OO p) : Sp (OO p))
local notation "gPt" p:max => spMap (ValuationSubring.subtype (OO p))
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ Sp ℤ) [Flat π] [LocallyOfFiniteType π] [QuasiCompact π], IsNormalScheme X → ∀ (Z P : Scheme.{0}) (s : X ⟶ Z) (t : P ⟶ Z) [IsProper t] (G : P.Opens) (U : X.Opens) (φ : U.toScheme ⟶ P), (U : Set X).Nonempty → φ ≫ t = U.ι ≫ s → (∀ σ : X, IsClosed ({σ} : Set X) → ∃ F : Set P, F.Finite ∧ F ⊆ G ∧ ∀ (p : ℕ) [Fact p.Prime] (a : Sp (OO p) ⟶ X) (a₀ : Sp (PadicAlgCl p) ⟶ U.toScheme) (b : Sp (OO p) ⟶ P), a (cPt p) = σ → a₀ ≫ U.ι = gPt p ≫ a → gPt p ≫ b = a₀ ≫ φ → b ≫ t = a ≫ s → b (cPt p) ∈ F) → ∃! Φ : X ⟶ G.toScheme, U.ι ≫ Φ ≫ G.ι = φ ∧ Φ ≫ G.ι ≫ t = s := by
  intro X _ π _ _ _ hX Z P s t _ G U φ hU hφ H
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have : Nonempty U.toScheme := hU.to_subtype
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : QuasiCompact U.ι := inferInstance
  have : IsDominant U.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]; exact U.isOpen.dense hU⟩
  let Γ := graphClosure s t U.ι φ hφ.symm
  let f : Γ ⟶ X := graphClosure.fst s t U.ι φ hφ.symm
  let g : Γ ⟶ P := graphClosure.snd s t U.ι φ hφ.symm
  let j : U.toScheme ⟶ Γ := graphClosure.incl s t U.ι φ hφ.symm
  have hjf : j ≫ f = U.ι := graphClosure.incl_fst ..
  have hjg : j ≫ g = φ := graphClosure.incl_snd ..
  have hfg : f ≫ s = g ≫ t := graphClosure.condition ..
  have : Flat (j ≫ f ≫ π) := by rw [reassoc_of% hjf]; infer_instance
  have : Flat (f ≫ π) := flat_of_schemeDominant_of_isDedekindDomain j _
  have : JacobsonSpace Γ := jacobsonSpace_of_locallyOfFiniteType_int (f ≫ π)
  choose F hF hFG hFH using H
  have hcl (z : Γ) (hz : IsClosed ({z} : Set Γ)) : IsClosed ({f z} : Set X) := by
    simpa using f.isClosedMap _ hz
  have key (z : Γ) (hz : IsClosed ({z} : Set Γ)) : g z ∈ F (f z) (hcl z hz) := by
    obtain ⟨p, hp, y, hy, hyU⟩ := padicAlgCl_integral_points.1 Γ (f ≫ π) z hz j.opensRange
      (Set.range_nonempty _)
    obtain ⟨l, e⟩ : ∃ l, l ≫ j = gPt p ≫ y := ⟨_, IsOpenImmersion.lift_fac j (gPt p ≫ y) hyU⟩
    have := hFH (f z) (hcl z hz) p (y ≫ f) l (y ≫ g)
      ((Scheme.Hom.comp_apply _ _ _).trans (congrArg f hy))
      (by rw [← reassoc_of% e, hjf]) (by rw [← reassoc_of% e, hjg]) (by simp [hfg])
    exact ((Scheme.Hom.comp_apply y g _).trans (congrArg g hy)) ▸ this
  have : LocallyQuasiFinite f := by
    refine locallyQuasiFinite_of_finite_fibres_closedPoints f fun y hy ↦ ?_
    refine finite_of_isClosed_of_finite_inter_closedPoints
      ((hcl y hy).preimage f.continuous) ?_
    refine ((finite_pullback_over_closedPoint π s t (f y) (hcl y hy) (hF _ (hcl y hy))).preimage
      (graphClosure.ι s t U.ι φ hφ.symm).isClosedEmbedding.injective.injOn).subset ?_
    rintro z ⟨hz, hz'⟩
    have hz₁ : f z = f y := hz
    have h₂ := key z hz'
    refine ⟨?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply]; exact hz₁
    · rw [← Scheme.Hom.comp_apply]
      have : ∀ (x : X) (hx : IsClosed ({x} : Set X)), f z = x → g z ∈ F x hx := by
        rintro _ _ rfl; exact h₂
      exact this _ _ hz₁
  have : IsIso f := isIso_of_isProper_of_quasiFinite_of_birational f (fun x ↦ (hX x).2) U ‹_›
  have hG : Set.range (inv f ≫ g) ⊆ Set.range G.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact subset_of_isOpen_of_closedPoints isOpen_univ (g ⁻¹ᵁ G).isOpen
      (fun z hz _ ↦ hFG _ _ (key z hz)) (Set.mem_univ _)
  have e := IsOpenImmersion.lift_fac G.ι (inv f ≫ g) hG
  have e' : U.ι ≫ inv f = j := by simp [hjf]
  refine ⟨IsOpenImmersion.lift G.ι (inv f ≫ g) hG, ⟨?_, ?_⟩, fun Φ hΦ ↦ ?_⟩
  · rw [e, reassoc_of% e', hjg]
  · rw [reassoc_of% e, ← hfg, IsIso.inv_hom_id_assoc]
  · rw [← cancel_mono G.ι, e]
    refine ext_of_isDominant_of_isSeparated t ?_ U.ι ?_
    · rw [Category.assoc, hΦ.2, Category.assoc, ← hfg, IsIso.inv_hom_id_assoc]
    · rw [hΦ.1, reassoc_of% e', hjg]
end GlobalTheory
