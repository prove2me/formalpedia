-- Prove2me | solution 1 for GlobalTheory.LineFinite.exists_two_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:41:42.287129+00:00
-- url     : https://prove2.me/submissions/4c1c9b7a-dc3e-4d15-89cf-5dff6de23635

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_d4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TopologicalKrullDimLeOfFiniteCommonZeros
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyIntegralOfIsIntegralOfIsAlgClosed
import Definitions.hex_35.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LinearMapCompEqOnSmulOfEq
import Theorems.hex_6d.hex_7a.Thm_GlobalTheory_LineFinite_eq_or_eq_of_dim_le_one
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_LineFinite_exists_not_isClosed
import Theorems.hex_06.hex_0e.Thm_GlobalTheory_LineFinite_infinite_closure_inter
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open TopologicalSpace
open GlobalTheory GlobalTheory.LineFinite
namespace GlobalTheory.LineFinite
theorem _root_.solution {A A' : Type*} [TopologicalSpace A] [TopologicalSpace A'] [NoetherianSpace A']
    [QuasiSober A'] [T0Space A'] [JacobsonSpace A] {φ : A' → A} (hφ : Continuous φ)
    (hirr : ∀ W : Set A, IsClosed W → IsIrreducible W → IsIrreducible (φ ⁻¹' W))
    (hfib : ∀ y : A, IsClosed ({y} : Set A) → (φ ⁻¹' {y}).Subsingleton) {X Z : Set A} (hX : IsClosed X)
    (hZ : Z.Finite) (hd : topologicalKrullDim (φ ⁻¹' X) ≤ 1) {Z' : Set A'} (hZ' : IsClosed Z') (hle : Z' ⊆ φ ⁻¹' X)
    (hi : Z'.Infinite) : ∃ y₁ y₂ : A, y₁ ≠ y₂ ∧ IsClosed ({y₁} : Set A) ∧ IsClosed ({y₂} : Set A) ∧ y₁ ∈ X ∧ y₁ ∉ Z ∧
      φ ⁻¹' {y₁} ⊆ Z' ∧ φ ⁻¹' {y₂} ⊆ Z' := by
  obtain ⟨p, hp, hpc⟩ := exists_not_isClosed hZ' hi
  have hq : ¬ IsClosed ({φ p} : Set A) := fun h => hpc (by
    have := h.preimage hφ
    rwa [(hfib _ h).eq_singleton_of_mem (show p ∈ φ ⁻¹' {φ p} from rfl)] at this)
  have hWX : closure {φ p} ⊆ X := closure_minimal (Set.singleton_subset_iff.2 (hle hp)) hX
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober (hirr _ isClosed_closure (isIrreducible_singleton (x := φ p)).closure)
    (isClosed_closure.preimage hφ)
  obtain ⟨c, hc, hcp⟩ : ∃ c, p ⤳ c ∧ p ≠ c := by
    by_contra hn
    push Not at hn
    refine hpc (closure_subset_iff_isClosed.1 fun c hc => ?_)
    exact (hn c (specializes_iff_mem_closure.2 hc)).symm
  have e : ζ = p := (eq_or_eq_of_dim_le_one hd (hWX hζ.mem) (hle hp) (hle (hc.mem_closed hZ' hp))
    (hζ.specializes (subset_closure (s := {φ p}) rfl)) hc).resolve_right hcp
  subst e
  have hsub : ∀ y ∈ closure {φ ζ}, φ ⁻¹' {y} ⊆ Z' := fun y hy a ha =>
    (hζ.specializes (show φ a ∈ closure {φ ζ} from (show φ a = y from ha) ▸ hy)).mem_closed hZ' hp
  obtain ⟨y₁, h₁, y₂, h₂, hne⟩ := ((infinite_closure_inter hq).sdiff hZ).nontrivial
  exact ⟨y₁, y₂, hne, h₁.1.2, h₂.1.2, hWX h₁.1.1, h₁.2, hsub _ h₁.1.1, hsub _ h₂.1.1⟩
end GlobalTheory.LineFinite
