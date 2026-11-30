-- Prove2me | Definitions.hex_cc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrModelOfNumberFieldPlace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:24:49.629132+00:00
-- url     : https://prove2.me/theorems/cc2efdf4-ba5f-550e-9d27-78f3f7019913
-- title:
--   Dvr Model Of Number Field Place
-- statement:
--   Definitions and structural lemmas for Dvr Model Of Number Field Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DvrModelOfNumberFieldPlace.lean

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_f4.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteTypeOverIntegersModel
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_7a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperPullbackLineBundle
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Flat.LocModel
section Scheme
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
end Scheme
end GlobalTheory.CompanionTheory.Ar.Flat.LocModel
namespace GlobalTheory.CompanionTheory.Ar.Flat.LocModel
section Base
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
end Base
section Place
variable {F' : Type} [Field F'] [NumberField F'] (v : HeightOneSpectrum (𝓞 F'))
noncomputable abbrev intAt : Subring F' := (v.valuation F').integer
theorem isUnit_intAt {a : intAt v} (h : v.valuation F' (a : F') = 1) : IsUnit a := by
  have h0 : (a : F') ≠ 0 := fun h' => by simp [h'] at h
  have hi : v.valuation F' (a : F')⁻¹ ≤ 1 := by rw [map_inv₀, h, inv_one]
  exact IsUnit.of_mul_eq_one (⟨(a : F')⁻¹, hi⟩ : intAt v) (Subtype.ext (mul_inv_cancel₀ h0))
noncomputable def intMap : 𝓞 F' →+* intAt v :=
  (algebraMap (𝓞 F') F').codRestrict (intAt v) fun a => v.valuation_le_one a
noncomputable instance : Algebra (𝓞 F') (intAt v) := (intMap v).toAlgebra
theorem coe_algebraMap_intAt (a : 𝓞 F') : ((algebraMap (𝓞 F') (intAt v) a : intAt v) : F') = algebraMap (𝓞 F') F' a :=
  rfl
instance : IsLocalization.AtPrime (intAt v) v.asIdeal where
  map_units := by
    rintro ⟨y, hy⟩
    apply isUnit_intAt
    rw [coe_algebraMap_intAt]
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem v).2 hy
  surj := by
    rintro ⟨a, ha⟩
    obtain ⟨n, d, e⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v a ha
    exact ⟨⟨n, d⟩, Subtype.ext e⟩
  exists_of_eq := by
    intro a b h
    refine ⟨1, ?_⟩
    have h' := congrArg Subtype.val h
    rw [coe_algebraMap_intAt, coe_algebraMap_intAt] at h'
    simpa using (FaithfulSMul.algebraMap_injective (𝓞 F') F') h'
end Place
end GlobalTheory.CompanionTheory.Ar.Flat.LocModel


