-- Prove2me | solution 1 for GlobalTheory.AnArc.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:55:11.944867+00:00
-- url     : https://prove2.me/submissions/d39003af-7fa4-4b61-922a-512a122d31c2

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CardLeOfLinearIndependentTheta
import Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyGtAnOfToric
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory
namespace AnArc
theorem _root_.solution {O : Type} [CommRing O] [StarRing O] (A : AnArc O) (j : ℕ) [NeZero j] :
    ∃ (C : Type) (_ : Fintype C) (rep : C → A.X), ∀ α₀, ∃! t, ∃ mu, rep t = α₀ + j • mu := by
  classical
  set S : Submodule ℤ A.X := LinearMap.range ((j : ℤ) • LinearMap.id) with hS
  have hmem : ∀ mu : A.X, j • mu ∈ S := fun mu => ⟨mu, by simp⟩
  have htor : Module.IsTorsion ℤ (A.X ⧸ S) := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
    refine ⟨⟨(j : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast NeZero.ne j)⟩, ?_⟩
    show (j : ℤ) • Submodule.Quotient.mk x = (0 : A.X ⧸ S)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, natCast_zsmul]
    exact hmem x
  have : Finite (A.X ⧸ S) := Module.finite_of_fg_torsion _ htor
  refine ⟨A.X ⧸ S, Fintype.ofFinite _, fun t => Quotient.out t, fun α₀ => ⟨Submodule.Quotient.mk α₀, ?_, ?_⟩⟩
  · have h : Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk α₀ : A.X ⧸ S)) =
        (Submodule.Quotient.mk α₀ : A.X ⧸ S) := Quotient.out_eq _
    rw [Submodule.Quotient.eq] at h
    obtain ⟨mu, hmu⟩ := h
    refine ⟨mu, ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply, natCast_zsmul] at hmu
    rw [hmu]; abel
  · rintro t ⟨mu, hmu⟩
    have hmu' : Quotient.out t = α₀ + j • mu := hmu
    have h : (Submodule.Quotient.mk (Quotient.out t) : A.X ⧸ S) = t := Quotient.out_eq _
    rw [← h, hmu', Submodule.Quotient.eq, add_sub_cancel_left]
    exact hmem mu
end AnArc
end GlobalTheory
