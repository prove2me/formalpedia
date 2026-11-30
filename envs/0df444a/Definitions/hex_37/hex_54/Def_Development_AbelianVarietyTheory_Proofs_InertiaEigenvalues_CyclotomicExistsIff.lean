-- Prove2me | Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:20.111108+00:00
-- url     : https://prove2.me/theorems/3754eb42-7221-5afa-95bc-e5e52dc464a1
-- title:
--   Cyclotomic Exists Iff
-- statement:
--   Definitions and structural lemmas for Cyclotomic Exists Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
section Subst
variable {k : Type} [Field k]
theorem coe_ne {f : k⟦X⟧} (h : f ≠ 0) : (f : k⸨X⸩) ≠ 0 := fun e =>
  h (HahnSeries.ofPowerSeries_injective (e.trans (map_zero _).symm))
def substHom (f : k⟦X⟧) (h0 : PowerSeries.constantCoeff f = 0) (h1 : f ≠ 0) : k⸨X⸩ →+* k⸨X⸩ :=
  IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : k⟦X⟧))
    (g := (HahnSeries.ofPowerSeries ℤ k).comp
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0) : k⟦X⟧ →ₐ[k] k⟦X⟧).toRingHom)
    (by
      rintro ⟨_, n, rfl⟩
      refine IsUnit.mk0 _ ?_
      simp only [map_pow]
      refine pow_ne_zero _ ?_
      simpa [PowerSeries.substAlgHom_X] using coe_ne h1)
end Subst
section Frob
variable (k : Type) [Field k] (l : ℕ) [hl : Fact l.Prime]
def assembleX (y : Fin l → k⸨X⸩) : k⸨X⸩ := ∑ j : Fin l, vv k ^ (j : ℕ) * OnePlusPowerCharacters.phiPi k l (y j)
end Frob
section Ring
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
end Ring
section Mod
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
end Mod
def LemmaPsiEtale : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [CharP k l], 5 ≤ l →
  ∀ (R : RingPG k l) (ι : k⸨X⸩ →ₐ[k] k⸨X⸩), OnePlusPowerCharacters.IsCyclotomic R ι →
    Function.Bijective (OnePlusPowerCharacters.assemble k l) ∧
    ∃ ψ : k⸨X⸩ →ₗ[k] k⸨X⸩, OnePlusPowerCharacters.IsPsi l ι ψ ∧ OnePlusPowerCharacters.PsiRing R ψ ∧
      ∀ (n : ℕ) [NeZero n] (V : Type) [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
        [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
        [FiniteDimensional k⸨X⸩ V] (D : ModPG R n V) (i : ZMod n),
        ∃ Ψ : V →ₗ[k] V, OnePlusPowerCharacters.PsiMod l ψ (D.φ i) (D.γ (i - 1)) (D.γ i) Ψ
end GlobalTheory.PsiLemmaCompare


