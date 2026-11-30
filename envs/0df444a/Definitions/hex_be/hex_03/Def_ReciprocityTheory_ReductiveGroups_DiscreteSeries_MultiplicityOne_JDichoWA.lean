-- Prove2me | Definitions.hex_be.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoWA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoWA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:47:38.303889+00:00
-- url     : https://prove2.me/theorems/be03245f-77b8-4213-845e-3b3355902cde
-- title:
--   JDicho WA
-- statement:
--   Definitions and structural lemmas for JDicho WA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDichoWA.lean

import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace MatrixSubsetMeasurability
variable {k r : ℕ} {U : Set (Mat k r)}
def SG (_hU : IsClosedSubgroup U) : Type := {x : Mt k r // (Matrix.of x : Mat k r) ∈ U}
def mat {hU : IsClosedSubgroup U} (g : SG hU) : Mat k r := Matrix.of g.1
def mk (hU : IsClosedSubgroup U) (A : Mat k r) (hA : A ∈ U) : SG hU := ⟨Matrix.of.symm A, hA⟩
variable {hU : IsClosedSubgroup U}
instance : One (SG hU) := ⟨mk hU 1 hU.one_mem⟩
instance : Mul (SG hU) := ⟨fun a b => mk hU (mat a * mat b) (hU.mul_mem _ a.2 _ b.2)⟩
instance : Inv (SG hU) := ⟨fun a => mk hU (mat a)⁻¹ (hU.inv_mem _ a.2)⟩
theorem ext' {a b : SG hU} (h : mat a = mat b) : a = b := by
  exact Subtype.ext (Matrix.of.injective h)
instance : Group (SG hU) :=
  Group.ofLeftAxioms (fun a b c => ext' (Matrix.mul_assoc (mat a) (mat b) (mat c)))
    (fun a => ext' (Matrix.one_mul (mat a)))
    (fun a => ext' (Matrix.nonsing_inv_mul (mat a) (hU.unit _ a.2)))
instance : TopologicalSpace (SG hU) := instTopologicalSpaceSubtype
instance : MeasurableSpace (SG hU) := Subtype.instMeasurableSpace
instance : BorelSpace (SG hU) :=
  inferInstanceAs (BorelSpace ({x : Mt k r | (Matrix.of x : Mat k r) ∈ U} : Set (Mt k r)))
theorem continuous_matrix_of_Mt : Continuous (fun x : Mt k r => (Matrix.of x : Mat k r)) :=
  continuous_matrix (fun i j => (continuous_apply j).comp (continuous_apply i))
theorem continuous_mat : Continuous (fun g : SG hU => mat g) := by
  exact continuous_matrix_of_Mt.comp continuous_subtype_val
instance : ContinuousMul (SG hU) := by
  refine ⟨Continuous.subtype_mk ?_ _⟩
  exact (continuous_mat.comp continuous_fst).matrix_mul (continuous_mat.comp continuous_snd)
instance : ContinuousInv (SG hU) := by
  refine ⟨Continuous.subtype_mk ?_ _⟩
  have h : (fun a : SG hU => (mat a)⁻¹) = fun a => (mat a).det⁻¹ • (mat a).adjugate := by
    funext a; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  show Continuous fun a : SG hU => (mat a)⁻¹
  rw [h]
  exact ((continuous_mat.matrix_det).inv₀ fun a => (hU.unit _ a.2).ne_zero).smul continuous_mat.matrix_adjugate
instance : IsTopologicalGroup (SG hU) := {}
def nu (hU : IsClosedSubgroup U) (μ : Measure (Mt k r)) : Measure (SG hU) := μ.comap (fun g : SG hU => g.1)
end MatrixSubsetMeasurability
end ReciprocityTheory.ChartRestriction.DS.Mult1


