-- Prove2me | Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:17:09.525184+00:00
-- url     : https://prove2.me/theorems/ada8e765-60d1-5a75-a883-62fc75f771dc
-- title:
--   Is Pol Lattice Plane
-- statement:
--   Definitions and structural lemmas for Is Pol Lattice Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/IsPolLatticePlane.lean

import Mathlib
import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_47.hex_95.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NonemptyLinearEquivOfPiFinPowFinite
import Definitions.hex_89.hex_ab.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__FarguesHodgeTate_f90cb4c2f3d1a659
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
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
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HT
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
def IsPointOf {C O : Type} [Field C] [CommRing O] [Algebra O C] {E : Type} [Field E] [NumberField E]
    {c : E ≃+* E} {κ : O} {N : ℕ} {La : Type} [AddCommGroup La] [Module (𝓞 E) La]
    {L : Type} [AddCommGroup L] [Module O L] (p : ℕ)
    (der : ∀ n, (LevGrp La p n → O) → Module.Dual O L → Prop) (EF : La →ₗ[ℤ] La →ₗ[ℤ] ℤ) (ζ : ℕ → Oˣ)
    (ρL : 𝓞 E →+* Module.End O L) (u : Fin N → La)
    (P : HTPoint C O c κ N (C ⊗[ℤ] La) (C ⊗[O] Module.Dual O L)) : Prop :=
  (∀ i, P.t i = 1 ⊗ₜ u i) ∧ (∀ (a : 𝓞 E) (x : La), P.ρ a (1 ⊗ₜ x) = 1 ⊗ₜ (a • x)) ∧
  (∀ x y : La, P.e (1 ⊗ₜ x) (1 ⊗ₜ y) = (EF x y : C)) ∧
  P.om = LinearMap.range (TensorProduct.mk O C (Module.Dual O L) 1) ∧
  (∀ (a : 𝓞 E) (w : Module.Dual O L),
    P.ρΩ a (1 ⊗ₜ w) = 1 ⊗ₜ (w ∘ₗ ρL (RingOfIntegers.mapRingEquiv c a))) ∧
  ∀ (n : ℕ) (x : La) (f : LevGrp La p n → O) (w : Module.Dual O L),
    (∀ b, f (lev p n b) = ((ζ n ^ EF x b : Oˣ) : O)) → der n f w →
      ∃ y ∈ P.om, P.ht (1 ⊗ₜ x) = 1 ⊗ₜ w + (p ^ n) • y
def IsHTConst {C O : Type} [Field C] [CommRing O] [Algebra O C] (v : Valuation C NNReal) (p : ℕ) (κ : O) : Prop :=
  algebraMap O C κ ≠ 0 ∧ v (algebraMap O C κ) ^ (p - 1) ≤ v (p : C)
structure IsPolLattice {E : Type} [Field E] [NumberField E] (c : E ≃+* E) (p : ℕ) {La : Type} [AddCommGroup La]
    [Module (𝓞 E) La] (EF : La →ₗ[ℤ] La →ₗ[ℤ] ℤ) {N : ℕ} (u : Fin N → La) : Prop where
  free : Module.Free ℤ La
  finite : Module.Finite ℤ La
  alt : ∀ x, EF x x = 0
  unimod : Function.Bijective EF
  adj : ∀ (a : 𝓞 E) x y, EF (a • x) y = EF x (RingOfIntegers.mapRingEquiv c a • y)
  rank : Module.finrank ℤ La = N * Module.finrank ℚ E
  span : ∀ x : La, ∃ (a : Fin N → 𝓞 E) (x' : La), x = ∑ i, a i • u i + p • x'
def PointHT : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal)
    (O : Type) [CommRing O] [IsDomain O] [Algebra O C], v.Integers O → v (p : C) < 1 →
    IsAdicComplete (Ideal.span {(p : O)}) O →
    ∀ (E : Type) [Field E] [NumberField E] (c : E ≃+* E), (∀ x, c (c x) = x) →
    ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (G : Over S) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G →
    ∀ (y : Spec (CommRingCat.of O) ⟶ S) (La : Type) [AddCommGroup La] [Module (𝓞 E) La]
      (EF : La →ₗ[ℤ] La →ₗ[ℤ] ℤ) (N : ℕ) (u : Fin N → La), IsPolLattice c p EF u →
    ∀ (X : TorsTower p G y La) (L : Type) [AddCommGroup L] [Module O L] (M : LieModel G y L)
      (act : 𝓞 E → (G ⟶ G)) (ρL : 𝓞 E →+* Module.End O L), (∀ a, IsMonHom (act a)) → M.IsActOf act ρL →
      (∀ a : 𝓞 E, X.Induces (act a) (DistribMulAction.toAddMonoidHom La a)) →
      2 * Module.finrank O L = Module.finrank ℤ La →
    ∀ ζ : ℕ → Oˣ, (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) → (∀ n, ζ (n + 1) ^ p = ζ n) → X.PairingRegular EF ζ →
    ∀ κ : O, IsHTConst v p κ →
      ∃ P : HTPoint C O c κ N (C ⊗[ℤ] La) (C ⊗[O] Module.Dual O L), IsPointOf p (X.IsDer M) EF ζ ρL u P
namespace PointTest
def toInt : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
def planeForm : (Fin 2 → 𝓞 ℚ) →ₗ[ℤ] (Fin 2 → 𝓞 ℚ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => toInt (x 0 * y 1 - x 1 * y 0)) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {v : Valuation C NNReal} {p : ℕ}
end PointTest
end GlobalTheory.CompanionTheory.Ar.HT


