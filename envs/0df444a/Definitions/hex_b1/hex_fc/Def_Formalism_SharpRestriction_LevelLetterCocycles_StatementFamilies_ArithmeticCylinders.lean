-- Prove2me | Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:42:24.614807+00:00
-- url     : https://prove2.me/theorems/b1fc2fbb-1c39-441d-bd60-942d5ca45691
-- title:
--   Arithmetic Cylinders
-- statement:
--   Definitions and structural lemmas for Arithmetic Cylinders, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementFamilies/ArithmeticCylinders.lean

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ArithmeticCylinders
open Formalism.BasicNotions Formalism.MainNotions Filter Topology
variable {D : D7}
def TieCount (A : AllRows D) (n₀ : ℕ) (Alev C₃ cb : ℝ) : Prop :=
  ∃ b h : ℝ,
    (∀ (k : Fin 2) (S : Set (Tup D k)),
      Formalism.MainNotions.PlaceDegreeData.HidaSetting A.B.I n₀ Alev b A.B.lam A.B.μf A.B.g (D.host.g (1 - k)) (A.eT (cyl D k S)) ∧
      Formalism.MainNotions.PlaceDegreeData.CountData A.B.I A.B.lam A.B.σ A.B.w A.B.σs A.B.tens A.B.μf A.B.fund A.B.R
        (A.eT (cyl D k S)) (A.ReT (cyl D k S))) ∧
    (∀ v, Formalism.QuantumDeterminants.GapAtLeast (A.B.I.ε v) (A.B.lam v) h) ∧
    C₃ * (A.B.I.n : ℝ) ^ 19 * (A.B.I.f : ℝ) ^ 5 * Real.log (b * A.B.I.rd) ≤ h ∧
    Real.log (A.B.I.f : ℝ) ≤ Real.sqrt (A.B.I.n : ℝ) ∧
    Real.log (Real.log b) ≤ cb * (A.B.I.n : ℝ) * (A.B.I.f : ℝ) * Real.log (A.B.I.n : ℝ) ∧
    0 < A.B.I.Dstar (Formalism.MainNotions.PlaceDegreeData.fdegAll A.B.I A.B.σ A.B.w) A.B.μf A.B.fund A.B.e
variable (D)
def adm1 (n₀ : ℕ) (Alev C₃ c₃ cb : ℝ) : Prop := Formalism.MainNotions.PlaceDegreeData.PointsLemma D n₀ Alev C₃ c₃ cb
def Adm2 (A : AllRows D) (n₀ : ℕ) (Alev C₃ c₃ cb CL : ℝ) : Prop :=
  adm1 D n₀ Alev C₃ c₃ cb ∧ PlaceLawIdempotents A CL ∧ DimEqTotalCount A ∧ DimEqGoodCount A ∧ LabelCountGoodInjective A ∧ TieCount A n₀ Alev C₃ cb ∧ TieAdmG D
def Conclusion2Family {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Conclusion2 (Fm.D x i) C c (o x)
def FamilyExpDeficitBound' {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ExpDeficitBound (Fm.D x i) x Fm.ez
def ParO {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) (k : Fin 2),
    ((Fm.D x i).R.r : ℝ) ^ 2 ≤ δ * ((Fm.D x i).host.g k : ℝ)
def ParX {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∀ (C c : ℝ) (o : ℝ → ℝ), 0 < c → Tendsto o atTop (𝓝 0) →
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, C * br2 (Fm.D x i) c (o x) ≤ Real.exp (-(x ^ (Fm.ez / 7)))
def KudlaFamilyStatement {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (A : ∀ x (i : Fm.Ix x), AllRows (Fm.D x i)) : Prop :=
  (∀ (c₀ c₂ c₁ : ℝ) (x : ℝ) (i : Fm.Ix x), Stmt (Fm.D x i) c₀ c₂ c₁) ∧
  ∀ (n₀ : ℕ) (Alev C₃ c₃ cb CL x₂ : ℝ), 0 < c₃ →
    (∀ x ≥ x₂, ∀ i : Fm.Ix x, Adm2 (Fm.D x i) (A x i) n₀ Alev C₃ c₃ cb CL) → ParO Fm →
      Conclusion2Family Fm ∧ (ParX Fm → FamilyExpDeficitBound' Fm)
def FamilyLocalShareBound {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (eV : ∀ x (i : Fm.Ix x), VecAt (Fm.D x i)) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, LocalShareBound (Fm.D x i) (eV x i) C c (o x)
def FamilyLocalShareExpBound {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (eV : ∀ x (i : Fm.Ix x), VecAt (Fm.D x i)) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, LocalShareExpBound (Fm.D x i) (eV x i) x Fm.ez
def FamilyLocalShareBoundsOfLocalLaw {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (eV : ∀ x (i : Fm.Ix x), VecAt (Fm.D x i)) : Prop :=
  ∀ CL x₂ : ℝ,
    (∀ x ≥ x₂, ∀ i : Fm.Ix x, lawL (Fm.D x i) (eV x i) CL ∧ TieAdmG (Fm.D x i)) → ParO Fm →
      FamilyLocalShareBound Fm eV ∧ (ParX Fm → FamilyLocalShareExpBound Fm eV)
end Formalism.MainNotions.ArithmeticCylinders


