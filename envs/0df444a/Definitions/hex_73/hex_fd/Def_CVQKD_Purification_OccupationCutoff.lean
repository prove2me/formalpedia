-- Prove2me | Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
-- name    : CVQKD_Purification_OccupationCutoff
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:53.608847+00:00
-- url     : https://prove2.me/theorems/73fd6a14-a2b3-562a-bf8d-fe7032bd2c06
-- title:
--   CVQKD definitions for Purification / OccupationCutoff
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.OccupationCutoff` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `CutoffIndex`, `cutoffCoordinates`, `cutoffInclude`, `cutoffIncludeLinear`, `cutoffIncludeLinear_inner`, `cutoffInclude_apply`, `cutoffInclude_coordinates`, `cutoffInclude_eq_sum`, `cutoffIndex_finite`, `cutoffIndex_fintype`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.OccupationCutoff` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/OccupationCutoff.lean#L11-L75

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_06.hex_e0.Def_CVQKD_Invariant_CutoffContinuity
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant
variable (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)

abbrev CutoffIndex := {d : Occupation M // d.degree ≤ K}

instance cutoffIndex_finite : Finite (CutoffIndex M K) :=
  (Finsupp.finite_of_degree_le (σ := M) K).to_subtype

instance cutoffIndex_fintype : Fintype (CutoffIndex M K) := Fintype.ofFinite _

instance cutoffIndex_nonempty : Nonempty (CutoffIndex M K) := ⟨⟨0, by simp⟩⟩

def photonCutoff : Space M →L[ℂ] Space M :=
  occupationProjection (fun d : Occupation M => d.degree ≤ K)

def cutoffIncludeLinear : EuclideanSpace ℂ (CutoffIndex M K) →ₗ[ℂ] Space M where
  toFun x := ∑ a, x a • occupationKet a.val
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem cutoffIncludeLinear_inner (x y : EuclideanSpace ℂ (CutoffIndex M K)) :
    inner ℂ (cutoffIncludeLinear M K x) (cutoffIncludeLinear M K y) = inner ℂ x y := by
  simp only [cutoffIncludeLinear, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, occupationKet_inner, Subtype.val_inj,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    PiLp.inner_apply, RCLike.inner_apply]

/-- Actual occupation inclusion, with no change of Hilbert-space norm. -/
def cutoffInclude : EuclideanSpace ℂ (CutoffIndex M K) →ₗᵢ[ℂ] Space M :=
  (cutoffIncludeLinear M K).isometryOfInner (cutoffIncludeLinear_inner M K)

theorem cutoffInclude_eq_sum (x : EuclideanSpace ℂ (CutoffIndex M K)) :
    cutoffInclude M K x = ∑ a, x a • occupationKet a.val := rfl

theorem cutoffInclude_apply (x : EuclideanSpace ℂ (CutoffIndex M K)) (d : Occupation M) :
    cutoffInclude M K x d = if h : d.degree ≤ K then x ⟨d,h⟩ else 0 := by
  simp only [cutoffInclude_eq_sum, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, occupationKet_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hd
  · rw [Finset.sum_eq_single (⟨d,hd⟩ : CutoffIndex M K)]
    · simp
    · intro a _ ha
      have hne : a.val ≠ d := fun h => ha (Subtype.ext h)
      simp [Ne.symm hne]
    · simp
  · apply Finset.sum_eq_zero
    intro a _
    have hne : a.val ≠ d := fun h => hd (h ▸ a.property)
    simp [Ne.symm hne]

theorem photonCutoff_include (x : EuclideanSpace ℂ (CutoffIndex M K)) :
    photonCutoff M K (cutoffInclude M K x) = cutoffInclude M K x := by
  apply lp.ext
  funext d
  simp only [photonCutoff, occupationProjection_apply, cutoffInclude_apply]
  split_ifs <;> rfl

/-- Coordinates of the actual cutoff, used also for supported side-information
operators once the finite-input Hilbert direct-sum bridge is proved. -/
def cutoffCoordinates (x : Space M) : EuclideanSpace ℂ (CutoffIndex M K) :=
  WithLp.toLp 2 (fun a => x a.val)

theorem cutoffInclude_coordinates (x : Space M) :
    cutoffInclude M K (cutoffCoordinates M K x) = photonCutoff M K x := by
  apply lp.ext
  funext d
  simp only [cutoffInclude_apply, photonCutoff, occupationProjection_apply]
  split_ifs <;> rfl

end CVQKD.Purification


