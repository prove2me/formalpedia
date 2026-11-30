-- Prove2me | Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyGtAnOfToric
-- name    : Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyGtAnOfToric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:04:34.656227+00:00
-- url     : https://prove2.me/theorems/ca06e275-9a84-40bf-af31-58382972769e
-- title:
--   Nonempty Gt An Of Toric
-- statement:
--   Definitions and structural lemmas for Nonempty Gt An Of Toric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/NonemptyGtAnOfToric.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CardLeOfLinearIndependentTheta
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk


set_option autoImplicit false
noncomputable section
namespace GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
instance neZero_level_A : NeZero l.A := ⟨l.A_pos.ne'⟩
instance neZero_level_M : NeZero l.M := ⟨by have := l.three_le; omega⟩
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
structure GtAn₀ [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] {b : O →+* ℂ}
    (a : ArcIn D l β ℂ b) extends @GtDict (𝓞 E) _ H.starRing _ _ a.D₀ a.mod a.oa where

  be_eq : letI := H.starRing; ∀ x y, a.be (eX x) (eX y) = A.be x y
structure GtAn [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] {b : O →+* ℂ}
    (a : ArcIn D l β ℂ b) extends GtAn₀ a where

  sec : letI := H.starRing; toGtAn₀.toGtDict.SecFn
def AnArc.ofForm (O : Type) [CommRing O] [StarRing O] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    [Module O X] (be : LinearMap.BilinForm ℤ X) (symm : ∀ x y, be x y = be y x) (pos : ∀ x, x ≠ 0 → 0 < be x x)
    (adj : ∀ (a : O) y x, be (a • y) x = be y (star a • x)) (even : ∀ x, (2 : ℤ) ∣ be x x) : AnArc O where
  gB := 0
  abelian₂ := ⊥
  discrete := inferInstance
  full := Subsingleton.elim _ _
  Hm := 0
  Hm_herm := Matrix.isHermitian_zero
  Hm_pos z hz := absurd (Subsingleton.elim _ _) hz
  Ef := 0
  Ef_eq l m := by simp [hermForm]
  Ef_bij := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  chi _ := 1
  chi_norm _ := norm_one
  chi_add l m := by simp [hermForm]
  chi_neg _ := rfl
  F := ⟨⟨⟨fun _ => 0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩, rfl, fun _ _ => Subsingleton.elim _ _⟩
  F_mem a l _ := Subsingleton.elim (α := Fin 0 → ℂ) _ _
  F_adj a z w := by simp [hermForm]
  X := X
  ct := 0
  ct_smul _ _ := Subsingleton.elim _ _
  T := 0
  T_symm _ _ := rfl
  T_adj _ _ _ := rfl
  psi _ := 1
  psi_neg _ := rfl
  psi_add _ _ := by simp
  be := be
  be_symm := symm
  be_pos := pos
  be_adj := adj
  be_even := even
omit [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] in

example (τ₀ : ℂ) : ∃ (_ : Algebra (FractionRing ℂ) ℂ) (_ : IsScalarTower ℂ (FractionRing ℂ) ℂ),
    Nonempty (ToricDict.tate τ₀).SecFn :=
  letI := FractionRing.liftAlgebra ℂ ℂ
  haveI := FractionRing.isScalarTower_liftAlgebra ℂ ℂ
  ⟨_, this, ⟨ToricDict.secFn (AnArc.tate τ₀) _ (ToricDict.algebraMap_psiFrac _) _⟩⟩
namespace GtAn₀
variable {b : O →+* ℂ} {a : ArcIn D l β ℂ b} (Λ : GtAn₀ a)
def y : letI := H.starRing; Λ.A.La →ₗ[𝓞 E] a.D₀.X :=
  letI := H.starRing; Λ.eX.toLinearMap ∘ₗ Λ.A.yLin
def Lifts {k : ℕ} [NeZero k] (p : Out.QkPt a.D₀ (FractionRing ℂ) k) : letI := H.starRing; Λ.A.La → Prop :=
  letI := H.starRing
  fun la => ∀ q', QkExt (algebraMap _ ℂ) p q' → Out.QkPt.Equiv a.D₀ ℂ (Λ.toGtDict.qk k la) q'
end GtAn₀
abbrev GtAn.fn {b : O →+* ℂ} {a : ArcIn D l β ℂ b} (Λ : GtAn a) (j : ℕ) [NeZero j] : letI := H.starRing
    ∀ α : Λ.A.X, a.D₀.SecB j (Λ.eX α) ≃ Λ.A.Theta j α :=
  letI := H.starRing; Λ.sec.fn j
end GlobalTheory


