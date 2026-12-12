-- Prove2me | Definitions.hex_0f.hex_74.Def_LPCA_Solutions_LPCA_CechVariableNaturality_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_CechVariableNaturality_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:49:30.598149+00:00
-- url     : https://prove2.me/theorems/0f74ec53-c654-545d-a691-e9cbac2eba8e
-- title:
--   Čech Variable Naturality — Theorem 2.5 development
-- statement:
--   Selected constructions and results for Čech variable naturality, part of the development underlying the vertex-prime structure theorem (Theorem 2.5). The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   The link identification of Čech terms (for a Čech variable set T with i ∉ T) preserves multiplication by x_j for every j ≠ i whenever the source degree a and the target degree a + e_j have positive i-coordinate; on the link side both degrees have their i-coordinate set to zero.
--
--   The deletion identification of Čech terms (for a Čech variable set T with i ∉ T) preserves multiplication by x_j whenever both the source degree a and the target degree a + e_j have i-coordinate zero (so j ≠ i).
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_CechVariableNaturality.lean, selected declarations in lines 61–135; source SHA-256 51ddc5d922fdf0465129a0f9a395a6f170505490ed479411727ffd8cd12657a1; exact-source certificate Sapelo2 job 50985839.

import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic
import Definitions.hex_3d.hex_dd.Def_LPCA
import Definitions.hex_fb.hex_d4.Def_LPCA_Solutions_LPCA_CechDifferential_Defs
import Definitions.hex_ce.hex_0c.Def_LPCA_Solutions_LPCA_CechDifferential_MinusOne20261025_Defs
import Definitions.hex_28.hex_44.Def_LPCA_Solutions_LPCA_CechNaturality_Defs
import Definitions.hex_8b.hex_6d.Def_LPCA_Solutions_LPCA_CechTerms_Defs
import Definitions.hex_0a.hex_cd.Def_LPCA_Solutions_LPCA_CechTerms_MinusOne20261025_Defs
import Definitions.hex_d9.hex_97.Def_LPCA_Solutions_LPCA_CechTerms_SixOne20261024_Defs
import Definitions.hex_71.hex_56.Def_LPCA_Solutions_LPCA_CechVariableNaturality_Defs
import Definitions.hex_bc.hex_ae.Def_LPCA_Solutions_LPCA_CechVariableNaturality_SixOne20261024_Defs
import Definitions.hex_ef.hex_19.Def_LPCA_Solutions_LPCA_GradedLocalizationMaps_Defs
import Definitions.hex_ae.hex_30.Def_LPCA_Solutions_LPCA_LocalizationConsequences_Defs
import Definitions.hex_e0.hex_7d.Def_LPCA_Solutions_LPCA_LocalizationMaps_Defs
import Definitions.hex_16.hex_49.Def_LPCA_Solutions_LPCA_LocalizedBasis_Defs
import Definitions.hex_97.hex_26.Def_LPCA_Solutions_LPCA_LocalizedDimension_Defs
import Definitions.hex_0e.hex_34.Def_LPCA_Solutions_LPCA_VariableMultiplication_SixOne20261024_Defs
import Definitions.hex_81.hex_aa.Def_LPCA_Solutions_LPCA_VertexSplitting_Defs
import Definitions.hex_17.hex_b9.Def_LPCA_Solutions_LPCA_VertexSplitting_MinusOne20261025_Defs

set_option autoImplicit false

namespace LPCA

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]





theorem increment_update
    (a b : V → ℤ) (i j : V) (hji : j ≠ i)
    (hab : ∀ v, b v = a v + if v = j then 1 else 0) :
    ∀ v, Function.update b i 0 v =
      Function.update a i 0 v + if v = j then 1 else 0 := by
  intro v
  by_cases hvi : v = i
  · subst v
    simp [Ne.symm hji]
  · simpa only [Function.update_of_ne hvi] using hab v

/-- The deletion identification preserves the genuine action of every variable
whose increment stays in i-degree zero. -/
theorem zeroDegree_actualVariable_compatibility
    (K : Complex V) (i : V) (T : Finset V) (a b : V → ℤ) (j : V) (p : ℕ)
    (hab : ∀ v, b v = a v + if v = j then 1 else 0)
    (hT : i ∉ T) (ha : a i = 0) (hb : b i = 0)
    (y : LocalizedCechTerm k K T a p) :
    zeroDegreeActualTermEquiv k K i T b p hT hb
      (actualTermVariableMap k K T a b j p hab y) =
    actualTermVariableMap k (deletion K i) T a b j p hab
      (zeroDegreeActualTermEquiv k K i T a p hT ha y) := by
  classical
  apply (actualTermEquivModel k (deletion K i) T b p).injective
  change actualToModel k (deletion K i) T b p _ =
    actualToModel k (deletion K i) T b p _
  rw [zeroDegreeActualTermEquiv_coordinates]
  funext G
  change actualToModel k K T b p (actualTermVariableMap k K T a b j p hab y)
      ((zeroDegreeBasisEquiv K i T b p hT hb).symm G) = _
  rw [actualTermVariableMap_coordinates, actualTermVariableMap_coordinates]
  change (if hc : LocalizationCriterion K G.1 a then
    (pieceCoordinateEquiv k K G.1 a hc).symm (y ⟨G.1, G.2.1, G.2.2.1⟩) else 0) = _
  have hiF : i ∉ G.1 := fun hiF => hT (G.2.1 hiF)
  by_cases hc : LocalizationCriterion K G.1 a
  · have hc' := (criterion_zero_degree K i G.1 a hiF ha).mp hc
    simp only [dif_pos hc, dif_pos hc']
    exact (congrFun (zeroDegreeActualTermEquiv_coordinates k K i T a p hT ha y)
      ⟨G.1, G.2.1, G.2.2.1, hc'⟩).symm
  · have hc' : ¬ LocalizationCriterion (deletion K i) G.1 a :=
      fun h => hc ((criterion_zero_degree K i G.1 a hiF ha).mpr h)
    simp only [dif_neg hc, dif_neg hc']

/-- The link identification preserves multiplication by x_j for j different
from i, across the actual homogeneous pieces. -/
theorem positiveDegree_actualVariable_compatibility
    (K : Complex V) (i : V) (T : Finset V) (a b : V → ℤ) (j : V) (p : ℕ)
    (hji : j ≠ i) (hab : ∀ v, b v = a v + if v = j then 1 else 0)
    (hT : i ∉ T) (ha : 0 < a i) (hb : 0 < b i)
    (y : LocalizedCechTerm k K T a p) :
    positiveDegreeActualTermEquiv k K i T b p hT hb
      (actualTermVariableMap k K T a b j p hab y) =
    actualTermVariableMap k (link K {i}) T (Function.update a i 0)
      (Function.update b i 0) j p (increment_update a b i j hji hab)
      (positiveDegreeActualTermEquiv k K i T a p hT ha y) := by
  classical
  apply (actualTermEquivModel k (link K {i}) T (Function.update b i 0) p).injective
  change actualToModel k (link K {i}) T (Function.update b i 0) p _ =
    actualToModel k (link K {i}) T (Function.update b i 0) p _
  rw [positiveDegreeActualTermEquiv_coordinates]
  funext G
  change actualToModel k K T b p (actualTermVariableMap k K T a b j p hab y)
      ((positiveDegreeBasisEquiv K i T b p hT hb).symm G) = _
  rw [actualTermVariableMap_coordinates, actualTermVariableMap_coordinates]
  change (if hc : LocalizationCriterion K G.1 a then
    (pieceCoordinateEquiv k K G.1 a hc).symm (y ⟨G.1, G.2.1, G.2.2.1⟩) else 0) = _
  have hiF : i ∉ G.1 := fun hiF => hT (G.2.1 hiF)
  by_cases hc : LocalizationCriterion K G.1 a
  · have hc' := (criterion_positive_degree K i G.1 a hiF ha).mp hc
    simp only [dif_pos hc, dif_pos hc']
    exact (congrFun (positiveDegreeActualTermEquiv_coordinates k K i T a p hT ha y)
      ⟨G.1, G.2.1, G.2.2.1, hc'⟩).symm
  · have hc' : ¬ LocalizationCriterion (link K {i}) G.1 (Function.update a i 0) :=
      fun h => hc ((criterion_positive_degree K i G.1 a hiF ha).mpr h)
    simp only [dif_neg hc, dif_neg hc']

end LPCA


