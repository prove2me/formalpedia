-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TsField.exists_mu_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:35:59.224162+00:00
-- url     : https://prove2.me/submissions/e3c913de-ec6e-4929-9e46-9dae532a33ac

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_aa.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompactCentralizerTranslate
import Definitions.hex_82.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSurjectiveZmodOfNeZero
import Definitions.hex_8d.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotient
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_TsField_exists_span_of_coideal
import Theorems.hex_f3.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_TsField_exists_ringHom_of_point
import Theorems.hex_82.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_TsField_exists_killing_ideal
import Theorems.hex_c2.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_TsField_killing_ideal_coideal
import Theorems.hex_9a.hex_f8.Thm_GlobalTheory_CompanionTheory_QuotPrime_exists_surjective_zmod_of_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TsField
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X]
  {k : Type} [Field k]
namespace GlobalTheory.CompanionTheory.Ar.TsField
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsSeparated G.hom] (X : Type) [AddCommGroup X]
    [Module.Finite ℤ X] (u : splitTorus S X ⟶ G) [IsMonHom u] (k : Type) [Field k] (b : Sp k ⟶ S)
    (M : LieModel (splitTorus S X) b (X →+ k)), IsCocharLie M → ∀ δ : X →+ k, δ ≠ 0 → M.pt δ ≫ u = 1 →
    ∃ (l : ℕ) (_ : l.Prime) (ψ : X →+ ZMod l), Function.Surjective ψ ∧ KillsOver u ψ.ker b := by
  intro S G _ _ X _ _ u _ k _ b M hM δ hδ hu
  obtain ⟨J, hJ⟩ := exists_killing_ideal (k := k) u b
  obtain ⟨h1, h2⟩ := killing_ideal_coideal b u J hJ
  obtain ⟨Y, hY⟩ := exists_span_of_coideal k X J h1 h2
  have hmain : ∀ (A : Type) [CommRing A] (g : k →+* A) (a : Sp A ⟶ S), a = spMap g ≫ b →
      ∀ t : Over.mk a ⟶ splitTorus S X, (t ≫ u = 1 ↔ ∀ y ∈ Y, charVal t y = 1) := by
    intro A _ g a ha t
    obtain ⟨ρ, hρ, hv⟩ := exists_ringHom_of_point (k := k) g t
    rw [hJ A ρ a (by rw [hρ, ha]) t (fun χ => (hv χ).symm), hY, Ideal.span_le]
    constructor
    · intro h y hy
      have h0 : ρ (AddMonoidAlgebra.single y 1 - 1) = 0 := h ⟨y, hy, rfl⟩
      rwa [map_sub, map_one, hv, sub_eq_zero] at h0
    · rintro h _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, hv, h y hy, sub_self]
  have hδY : ∀ y ∈ Y, δ y = 0 := by
    intro y hy
    have h0 := (hmain (DualNumber k) (algebraMap k (DualNumber k)) _ rfl (M.pt δ)).1 hu y hy
    rw [hM δ y] at h0
    simpa using congrArg TrivSqZeroExt.snd h0
  obtain ⟨l, hl, ψ, hs, hψ⟩ := GlobalTheory.CompanionTheory.QuotPrime.exists_surjective_zmod_of_ne_zero k X Y δ hδ hδY
  exact ⟨l, hl, ψ, hs, fun A _ g t ht => (hmain A g _ rfl t).2 fun y hy => ht y (hψ y hy)⟩
end GlobalTheory.CompanionTheory.Ar.TsField
