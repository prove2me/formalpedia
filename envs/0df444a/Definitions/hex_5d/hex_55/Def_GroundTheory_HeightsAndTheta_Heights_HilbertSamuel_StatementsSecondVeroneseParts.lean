-- Prove2me | Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:55:35.134254+00:00
-- url     : https://prove2.me/theorems/5d55b256-f081-515e-9c44-18279e969c8f
-- title:
--   Statements Second Veronese Parts
-- statement:
--   Definitions and structural lemmas for Statements Second Veronese Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSecondVeroneseParts.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
noncomputable section
namespace Veronese
abbrev Idx (D : ℕ) : Type := {p : Fin (D + 1) × Fin (D + 1) // p.1 ≤ p.2}
def Fld (D : ℕ) : Type := FractionRing (MvPolynomial (Fin (D + 1)) ℚ)
instance instField (D : ℕ) : Field (Fld D) :=
  inferInstanceAs (Field (FractionRing (MvPolynomial (Fin (D + 1)) ℚ)))
instance instCharZero (D : ℕ) : CharZero (Fld D) :=
  inferInstanceAs (CharZero (FractionRing (MvPolynomial (Fin (D + 1)) ℚ)))
instance instAlgebra (D : ℕ) : Algebra (MvPolynomial (Fin (D + 1)) ℚ) (Fld D) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin (D + 1)) ℚ) (FractionRing (MvPolynomial (Fin (D + 1)) ℚ)))
instance instIsFractionRing (D : ℕ) : IsFractionRing (MvPolynomial (Fin (D + 1)) ℚ) (Fld D) :=
  Localization.isLocalization
def t (D : ℕ) (i : Fin (D + 1)) : Fld D := algebraMap (MvPolynomial (Fin (D + 1)) ℚ) (Fld D) (X i)
def x (D : ℕ) : Ix (Idx D) → Fld D := fun q => t D q.2.1.1 * t D q.2.1.2
def map (D : ℕ) (w : Fin (D + 1) → ℂ) : Ix (Idx D) → ℂ := fun q => w q.2.1.1 * w q.2.1.2
def wt {D : ℕ} (q : Ix (Idx D)) : ℝ := if q.2.1.1 = q.2.1.2 then 1 else 2
def scale (D : ℕ) (z : Ix (Idx D) → ℂ) : Ix (Idx D) → ℂ := fun q => (Real.sqrt (wt q) : ℂ) * z q
theorem wt_pos {D : ℕ} (q : Ix (Idx D)) : 0 < wt q := by
  unfold wt
  split_ifs <;> norm_num
theorem scale_ne_zero {D : ℕ} {z : Ix (Idx D) → ℂ} (hz : z ≠ 0) : scale D z ≠ 0 := by
  intro h
  apply hz
  funext q
  have h1 := congrFun h q
  have h2 : (Real.sqrt (wt q) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (wt_pos q)).ne'
  simpa [scale, h2] using h1
def metric (D : ℕ) : ConeMetric ℂ (Ix (Idx D)) where
  ρ z := (fsMetric (Ix (Idx D))).ρ (scale D z)
  pos z hz := (fsMetric (Ix (Idx D))).pos _ (scale_ne_zero hz)
  smul c z := by
    have : scale D (c • z) = c • scale D z := by
      funext q
      simp only [scale, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, (fsMetric (Ix (Idx D))).smul]
def gram (D n : ℕ) {r : ℕ} (b : Fin r → MvPolynomial (Ix (Idx D)) ℚ) : Matrix (Fin r) (Fin r) ℝ :=
  fun k l => (1 / 2) *
    ((∫ p : CP D, pairVal (metric D) n (b k) (b l) (map D p.rep) ∂CP.fsMeasure D).re +
      (∫ p : CP D, pairVal (metric D) n (b k) (b l) (conjPt (map D p.rep)) ∂CP.fsMeasure D).re)
open Classical in

def chi (D n : ℕ) : ℝ :=
  if h : ∃ p : (Σ r : ℕ, Fin r → MvPolynomial (Ix (Idx D)) ℚ), IsSecBasis (x D) n p.2 then
    -(1 / 2) * Real.log (gram D n h.choose.2).det
  else 0
end Veronese
open Veronese
def VeroneseArith.Statement : Prop :=
  ∀ D : ℕ, 1 ≤ D → IsArithVar (ι := GlobalTheory (Idx D)) (coordIdeal ℤ (Veronese.x D)) (D + 1)
def VeroneseSemipos.Statement : Prop :=
  ∀ D : ℕ, IsSemipositiveRel (ι := GlobalTheory (Idx D)) ⊥ (coordIdeal ℤ (Veronese.x D))
    (HermLine.ofCone (Veronese.metric D))
def VeroneseResolution.Statement : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ (J : Ideal (MRing (GlobalTheory (Idx D))))
    (R : AnRes (ι := GlobalTheory (Idx D)) (coordIdeal ℤ (Veronese.x D)) J D)
    (_ : MeasurableSpace R.X) (_ : BorelSpace R.X) (dV : Measure R.X),
    IsSmoothVolume R.A dV ∧
    ∀ g : (Ix (Idx D) → ℂ) → ℂ, (∀ (c : ℂ) (z : Ix (Idx D) → ℂ), c ≠ 0 → g (c • z) = g z) →
      ∫ y, g (R.lift y y) ∂dV = ∫ p : CP D, g (Veronese.map D p.rep) ∂CP.fsMeasure D
def VeroneseChi.Statement : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ n : ℕ, Veronese.chi D n = chiP D (2 * n)
def VeroneseTop.Statement : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ I : AllFam, I.IsFamily →
    top I (Veronese.x D) (Veronese.metric D) D = 2 ^ (D + 1) * hhOf I D
def VeroneseGenDeg.Statement : Prop :=
  ∀ D : ℕ, 1 ≤ D → genDeg (ι := GlobalTheory (Idx D)) (coordIdeal ℤ (Veronese.x D)) D 1 = 2 ^ D
example : (1 : ℕ) ≤ 1 := le_rfl
example (D : ℕ) : CharZero (Veronese.Fld D) := inferInstance
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


