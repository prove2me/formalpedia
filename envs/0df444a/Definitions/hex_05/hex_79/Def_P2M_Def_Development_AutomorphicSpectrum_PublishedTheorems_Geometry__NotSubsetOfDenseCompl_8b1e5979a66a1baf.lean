-- Prove2me | Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
-- name    : P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T06:31:48.556478+00:00
-- url     : https://prove2.me/theorems/05793c23-d401-5d0e-b46c-3154d46d99f9
-- title:
--   Not Subset Of Dense Compl
-- statement:
--   Definitions and structural lemmas for Not Subset Of Dense Compl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/Geometry₂/NotSubsetOfDenseCompl.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_50.hex_aa.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsEmptyOfEffCartierBot_aede151d28a98fb7
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
namespace GlobalTheory.CompanionTheory.Hypotheses₂
namespace SncBlowup
def IsSncCentre {X : Scheme.{0}} (E : Closeds X) (Z : X.IdealSheafData) : Prop :=
  ∀ x ∈ Z.support, ∃ (U : X.affineOpens) (hx : x ∈ U.1) (n : ℕ) (z : Fin n → Γ(X, U.1)) (J J' : Finset (Fin n)),
    FinalTheorems.Rsp (X.presheaf.stalk x) n (fun i => X.presheaf.germ U.1 x hx (z i)) ∧
      (Scheme.IdealSheafData.vanishingIdeal E).ideal U = Ideal.span {∏ j ∈ J, z j} ∧
      Z.ideal U = Ideal.span (z '' (J' : Set (Fin n)))
def totalTransform {X X' : Scheme.{0}} (π : X' ⟶ X) (Z : X.IdealSheafData) (E : Closeds X) : Closeds X' :=
  (E ⊔ Z.support).preimage π.continuous
inductive IsSncBlowupSeq {S X : Scheme.{0}} (g : X ⟶ S) (E : Closeds X) :
    ∀ {X' : Scheme.{0}}, (X' ⟶ X) → Closeds X' → Prop

  | id : IsSncBlowupSeq g E (𝟙 X) E

  | step {X₁ X₂ : Scheme.{0}} {s : X₁ ⟶ X} {E₁ : Closeds X₁} (Z : X₁.IdealSheafData) (π : X₂ ⟶ X₁) :
      IsSncBlowupSeq g E s E₁ → Smooth (s ≫ g) → Smooth (Z.subschemeι ≫ s ≫ g) → IsSncCentre E₁ Z →
      FinalTheorems.Blowup π Z → IsSncBlowupSeq g E (π ≫ s) (totalTransform π Z E₁)
section Line
open GlobalTheory.Principalise GlobalTheory.Principalise.Model
variable (k : Type) [Field k]
abbrev coord : Γ(Sp (Polynomial k), ⊤) :=
  (Scheme.ΓSpecIso (.of (Polynomial k))).commRingCatIsoToRingEquiv.symm Polynomial.X
instance smooth_line : Smooth (spMap (Polynomial.C : k →+* Polynomial k)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 (⟨inferInstance, inferInstance⟩ : Algebra.Smooth k (Polynomial k))
end Line
end SncBlowup
open SncBlowup
def PrincipalisationCharZero : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (d : ℕ) (X : Scheme.{0}) (g : X ⟶ Sp k),
    SmoothOfRelativeDimension d g → QuasiCompact g → IsSeparated g →
    ∀ (I : X.IdealSheafData) (E : Closeds X),
      (∀ C ∈ irreducibleComponents X, ¬ C ⊆ (I.support : Set X)) →
      (∀ x ∈ E, FinalTheorems.SncAt (Scheme.IdealSheafData.vanishingIdeal E) x) →
      ∃ (X' : Scheme.{0}) (s : X' ⟶ X) (E' : Closeds X'),
        IsSncBlowupSeq g E s E' ∧ Smooth (s ≫ g) ∧
        FinalTheorems.EffCartier (I.comap s) ∧ FinalTheorems.Snc (Scheme.IdealSheafData.vanishingIdeal (I.comap s).support) ∧
        IsIso (s ∣_ I.support.compl)
namespace SncBlowup
end SncBlowup
end GlobalTheory.CompanionTheory.Hypotheses₂


