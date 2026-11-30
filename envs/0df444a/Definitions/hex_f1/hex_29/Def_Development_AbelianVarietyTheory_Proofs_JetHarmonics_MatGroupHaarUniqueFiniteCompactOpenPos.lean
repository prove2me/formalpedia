-- Prove2me | Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:49:29.638774+00:00
-- url     : https://prove2.me/theorems/f12988ef-98d3-4dcb-8ccc-52a5d91532b2
-- title:
--   Mat Group Haar Unique Finite Compact Open Pos
-- statement:
--   Definitions and structural lemmas for Mat Group Haar Unique Finite Compact Open Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MatGroupHaarUniqueFiniteCompactOpenPos.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.MatHaar
open PI Topology
variable {m : ℕ}
abbrev Mx (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
def invA (x : MtM m) : MtM m := Matrix.of.symm ((Matrix.of x : Mx m)⁻¹)
def mulA (p : MtM m × MtM m) : MtM m := (Matrix.of p.1 : Mx m) * (Matrix.of p.2 : Mx m)
def adjA (x : MtM m) : MtM m := (Matrix.of x : Mx m).adjugate
def detA (x : MtM m) : ℂ := (Matrix.of x : Mx m).det
theorem detA_cont : Continuous (detA (m := m)) := Continuous.matrix_det (continuous_id (X := Mx m))
theorem adjA_cont : Continuous (adjA (m := m)) := Continuous.matrix_adjugate (continuous_id (X := Mx m))
theorem invA_smul : (invA : MtM m → MtM m) = fun x => (detA x)⁻¹ • adjA x := by
  funext x
  show (Ring.inverse (Matrix.of x : Mx m).det • (Matrix.of x : Mx m).adjugate : Mx m) = _
  rw [Ring.inverse_eq_inv']; rfl
theorem invA_contOn : ContinuousOn (invA : MtM m → MtM m) {x | detA x ≠ 0} := by
  rw [invA_smul]
  exact (detA_cont.continuousOn.inv₀ (fun x hx => hx)).smul adjA_cont.continuousOn
theorem mulA_cont : Continuous (mulA : MtM m × MtM m → MtM m) := by
  unfold mulA
  exact Continuous.matrix_mul (A := fun p : MtM m × MtM m => (Matrix.of p.1 : Mx m))
    (B := fun p : MtM m × MtM m => (Matrix.of p.2 : Mx m)) continuous_fst continuous_snd
theorem isUnit_det {G : Set (Mx m)} (hG : IsMatGroup G) {a : Mx m} (ha : a ∈ G) : IsUnit a.det :=
  Matrix.isUnit_det_of_right_inverse (hG.2.2.2 a ha).2
def amb (G : Set (Mx m)) : Set (MtM m) := {x | Matrix.of x ∈ G}
theorem amb_closed {G : Set (Mx m)} (hG : IsMatGroup G) : IsClosed (amb G) := hG.1
def Grp (G : Set (Mx m)) (_hG : IsMatGroup G) : Type := {x : MtM m // x ∈ amb G}
variable {G : Set (Mx m)} {hG : IsMatGroup G}
instance : TopologicalSpace (Grp G hG) := inferInstanceAs (TopologicalSpace {x : MtM m // x ∈ amb G})
instance : MeasurableSpace (Grp G hG) := inferInstanceAs (MeasurableSpace {x : MtM m // x ∈ amb G})
instance : BorelSpace (Grp G hG) := inferInstanceAs (BorelSpace {x : MtM m // x ∈ amb G})
instance : SecondCountableTopology (Grp G hG) :=
  inferInstanceAs (SecondCountableTopology {x : MtM m // x ∈ amb G})
instance : T2Space (Grp G hG) := inferInstanceAs (T2Space {x : MtM m // x ∈ amb G})
def inc (x : Grp G hG) : MtM m := x.1
theorem inc_closedEmb : IsClosedEmbedding (inc : Grp G hG → MtM m) :=
  (amb_closed hG).isClosedEmbedding_subtypeVal
instance : LocallyCompactSpace (Grp G hG) := inc_closedEmb.locallyCompactSpace
instance : Group (Grp G hG) where
  mul a b := ⟨mulA (a.1, b.1), hG.2.2.1 _ a.2 _ b.2⟩
  one := ⟨(1 : Mx m), hG.2.1⟩
  inv a := ⟨invA a.1, (hG.2.2.2 _ a.2).1⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc (Matrix.of a.1 : Mx m) (Matrix.of b.1) (Matrix.of c.1))
  one_mul a := Subtype.ext (Matrix.one_mul (Matrix.of a.1 : Mx m))
  mul_one a := Subtype.ext (Matrix.mul_one (Matrix.of a.1 : Mx m))
  inv_mul_cancel a := Subtype.ext (Matrix.nonsing_inv_mul (Matrix.of a.1 : Mx m) (isUnit_det hG a.2))
instance : IsTopologicalGroup (Grp G hG) where
  continuous_mul := by
    refine Continuous.subtype_mk (mulA_cont.comp ?_) _
    exact (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact invA_contOn.comp_continuous continuous_subtype_val (fun x => (isUnit_det hG x.2).ne_zero)
def pull (hG : IsMatGroup G) (μ : Measure (MtM m)) : Measure (Grp G hG) := μ.comap inc
def haar0 (hG : IsMatGroup G) : Measure (Grp G hG) := Measure.haar
instance : (haar0 hG).IsHaarMeasure := inferInstanceAs (Measure.IsHaarMeasure Measure.haar)
end GlobalTheory.MatHaar
end


