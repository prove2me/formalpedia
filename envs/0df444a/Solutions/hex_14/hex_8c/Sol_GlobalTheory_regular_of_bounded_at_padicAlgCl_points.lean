-- Prove2me | solution 1 for GlobalTheory.regular_of_bounded_at_padicAlgCl_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:35:28.929117+00:00
-- url     : https://prove2.me/submissions/d618e993-f143-4248-b856-97a5464c43a7

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueExtensionOfForallNormLeOne
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Theorems.hex_8b.hex_a8.Thm_GlobalTheory_BoundedRegular_valF_mul_valF_eq_one
import Theorems.hex_ae.hex_dd.Thm_GlobalTheory_BoundedRegular_exists_point_norm_valF_eq
import Theorems.hex_2e.hex_5e.Thm_GlobalTheory_BoundedRegular_existsUnique_resG_eq
import Theorems.hex_3f.hex_59.Thm_GlobalTheory_exists_germToFunctionField_eq_of_mem_range_stalk
import Theorems.hex_42.hex_a1.Thm_GlobalTheory_exists_prime_residueField_eq_zero
import Theorems.hex_8d.hex_b5.Thm_GlobalTheory_mem_range_stalk_of_forall_norm_le_one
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
open BoundedRegular
namespace GlobalTheory
theorem _root_.solution :
    (∀ (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ Sp ℤ) [Flat π] [LocallyOfFiniteType π] (x : X),
      IsClosed ({x} : Set X) → IsIntegrallyClosed (X.presheaf.stalk x) →
      ∀ (U : X.Opens) (φ : Γ(X, U)), (U : Set X).Nonempty →
      (∀ (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ X), y (cPt p) = x →
        Set.range (gPt p ≫ y) ⊆ U → ‖valF (gPt p ≫ y) U φ‖ ≤ 1) →
      ∃ (W : X.Opens) (ψ : Γ(X, W)), x ∈ W ∧
        resG X (inf_le_left : W ⊓ U ≤ W) ψ = resG X (inf_le_right : W ⊓ U ≤ U) φ) ∧
    (∀ (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ Sp ℤ) [Flat π] [LocallyOfFiniteType π],
      ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X → ∀ (U W : X.Opens) (h : U ≤ W) (φ : Γ(X, U)),
      (U : Set X).Nonempty →
      ((∀ (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ X), y (cPt p) ∈ W →
        Set.range (gPt p ≫ y) ⊆ U → ‖valF (gPt p ≫ y) U φ‖ ≤ 1) →
          ∃! ψ : Γ(X, W), resG X h ψ = φ) ∧
      (IsUnit φ → (∀ (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ X), y (cPt p) ∈ W →
        Set.range (gPt p ≫ y) ⊆ U → ‖valF (gPt p ≫ y) U φ‖ = 1) →
          ∃ ψ : Γ(X, W), IsUnit ψ ∧ resG X h ψ = φ)) := by
  refine ⟨fun X _ π _ _ x hx hn U φ hU H => ?_, fun X _ π _ _ hX U W h φ hU =>
    ⟨existsUnique_resG_eq π hX h φ hU, fun hφ H => ?_⟩⟩
  · haveI : Nonempty U := hU.to_subtype
    obtain ⟨p, hp, hpx⟩ := exists_prime_residueField_eq_zero π hx
    haveI : Fact p.Prime := ⟨hp⟩
    have hm := mem_range_stalk_of_forall_norm_le_one π hx hpx (φ := φ) fun K _ y hy hyx => by
      obtain ⟨y', h1, h2, h3⟩ := exists_point_norm_valF_eq K y U hy φ
      rw [← h3]
      exact H p y' (h1.trans hyx) h2
    obtain ⟨V, hV, s, hxV, -, hs⟩ :=
      exists_germToFunctionField_eq_of_mem_range_stalk hm (W := ⊤) trivial
    have hg : ∀ (W : X.Opens) [Nonempty W], genericPoint X ∈ W := fun W h =>
      ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using h)
    haveI : Nonempty (V ⊓ U : X.Opens) := ⟨⟨_, hg V, hg U⟩⟩
    refine ⟨V, s, hxV, X.germToFunctionField_injective (V ⊓ U) ?_⟩
    exact (X.presheaf.germ_res_apply (homOfLE inf_le_left) _ _ s).trans
      (hs.trans (X.presheaf.germ_res_apply (homOfLE inf_le_right) _ _ φ).symm)
  · haveI : Nonempty U := hU.to_subtype
    obtain ⟨φ', hφ'⟩ := hφ.exists_right_inv
    obtain ⟨ψ, hψ, -⟩ := existsUnique_resG_eq π hX h φ hU fun p _ y h1 h2 => (H p y h1 h2).le
    obtain ⟨ψ', hψ', -⟩ := existsUnique_resG_eq π hX h φ' hU fun p _ y h1 h2 => by
      have e := congrArg norm (valF_mul_valF_eq_one _ U h2 hφ')
      rw [norm_mul, H p y h1 h2, _root_.one_mul, norm_one] at e
      exact e.le
    refine ⟨ψ, IsUnit.of_mul_eq_one ψ' (map_injective_of_isIntegral X (homOfLE h) ?_), hψ⟩
    change resG X h (ψ * ψ') = resG X h 1
    rw [map_mul, hψ, hψ', hφ', map_one]
end GlobalTheory
