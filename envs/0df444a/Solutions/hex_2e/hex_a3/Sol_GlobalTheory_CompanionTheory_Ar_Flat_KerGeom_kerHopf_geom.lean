-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.KerGeom.kerHopf_geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:56:22.802129+00:00
-- url     : https://prove2.me/submissions/f9eb124f-7260-4303-a615-27575f4b6e70

import Mathlib
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_80.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperGroupGermFiniteSubscheme
import Theorems.hex_28.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_KerGeom_ker_data
import Theorems.hex_c7.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_KerGeom_exists_hopf
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.KerGeom
open PositivityTheory.Xgn.JetKernelRank Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.GermD ReciprocityTheory.ChartRestriction.G.DVR TensorProduct Algebra.TensorProduct TrivSqZeroExt
local notation "hm" φ:max => Formalism.L2.Pj.homAt (𝟙 (Sp _)) φ
namespace GlobalTheory.CompanionTheory.Ar.Flat.KerGeom
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (t : SAB H (Sp k)), IsProper t.G.hom → Out.KTriv t.G t.PP.L → ∀ (d : ℕ) (g : GermAt t (𝟙 (Sp k)) d) (a : 𝓞 E) (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A] (i : Sp A ⟶ t.G.left), IsPullback i (spMap (algebraMap k A)) (t.act.act a).left (η[t.G]).left →
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra k A') (_ : Coalgebra.IsCocomm k A') (_ : Module.Finite k A'),
    Module.finrank k A' = Module.finrank k A ∧
    ∃ (D : LinearMap.ker (Matrix.toLin' (rho g.B a)) →ₗ[k] (A' →ₗ[k] k))
    (T : LinearMap.ker (Matrix.toLin' (rho g.B (star a))) →ₗ[k] A'),
    Function.Injective D ∧ Function.Injective T ∧
    (∀ u f f', D u (f * f') = D u f * Coalgebra.counit (R := k) f' + Coalgebra.counit (R := k) f * D u f') ∧
    (∀ z, Coalgebra.comul (R := k) (T z) = T z ⊗ₜ[k] (1 : A') + (1 : A') ⊗ₜ[k] T z) ∧
    ∀ (u : LinearMap.ker (Matrix.toLin' (rho g.B a))) (z : LinearMap.ker (Matrix.toLin' (rho g.B (star a)))),
    (z : Fin d → k) ⬝ᵥ (bil (g.B.ad a) 1 1).transpose.mulVec (u : Fin d → k) = 0 → D u (T z) = 0 := by
  intro E _ _ _ H _ hs k _ _ p _ _ t hpr hK d g a A _ _ _ i hp
  have := t.act.hom a
  let V := LinearMap.ker (Matrix.toLin' (rho g.B a))
  let V' := LinearMap.ker (Matrix.toLin' (rho g.B (star a)))
  let bU := Module.finBasis k V
  let bV := Module.finBasis k V'
  have lu : LinearIndependent k fun j => (bU j : Fin d → k) :=
    bU.linearIndependent.map' V.subtype (Submodule.ker_subtype _)
  have lv : LinearIndependent k fun i => (bV i : Fin d → k) :=
    bV.linearIndependent.map' V'.subtype (Submodule.ker_subtype _)
  have hu : ∀ j, (rho g.B a).mulVec (bU j : Fin d → k) = 0 := fun j => by
    have := (bU j).2
    rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this
  have hv : ∀ i, (rho g.B (H.bar a)).mulVec (bV i : Fin d → k) = 0 := fun i => by
    have := (bV i).2
    rwa [LinearMap.mem_ker, Matrix.toLin'_apply, hs] at this
  obtain ⟨κ, h₁, h₂, Δ, e, f, D₀, hΔ, he, hf, hfi, hD, hli, hP⟩ :=
    ker_data E H hs k t hpr hK d g a A i hp _ _ lu lv hu hv
  let P : V →ₗ[k] V' →ₗ[k] k := LinearMap.mk₂ k
    (fun u z => (u : Fin d → k) ⬝ᵥ (bil (g.B.ad a) 1 1).mulVec (z : Fin d → k))
    (fun _ _ _ => by simp [add_dotProduct]) (fun _ _ _ => by simp [smul_dotProduct])
    (fun _ _ _ => by simp [Matrix.mulVec_add, dotProduct_add])
    (fun _ _ _ => by simp [Matrix.mulVec_smul, dotProduct_smul])
  obtain ⟨A', i₁, i₂, i₃, i₄, hr, D, T, hDi, hTi, hder, hprim, hpair⟩ :=
    exists_hopf h₁ h₂ Δ hΔ e he bV bU f hf hfi D₀ hD hli P hP
  refine ⟨A', i₁, i₂, i₃, i₄, hr, D, T, hDi, hTi, hder, hprim, fun u z h => ?_⟩
  rw [hpair]
  change (u : Fin d → k) ⬝ᵥ (bil (g.B.ad a) 1 1).mulVec (z : Fin d → k) = 0
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  exact h
end GlobalTheory.CompanionTheory.Ar.Flat.KerGeom
