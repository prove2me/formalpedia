-- Prove2me | Definitions.hex_e7.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_TwoLe
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_TwoLe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:33:13.509784+00:00
-- url     : https://prove2.me/theorems/e7b5fae0-3572-54d2-a190-954bd247ab36
-- title:
--   Two Le
-- statement:
--   Definitions and structural lemmas for Two Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/SelmerOrderCounts/TwoLe.lean

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace UpperTheory.V.ZK.Ct
structure Dat (Y I : Type) [AddCommGroup Y] [AddCommGroup I] where

  g : Module.End ℤ Y

  gI : Module.End ℤ I

  d : Y →ₗ[ℤ] I

  n : ℕ

  a : ℕ
  comm : ∀ y, d (g y) = gI (d y)
  g_pow : g ^ n = 1
  gI_pow : gI ^ n = 1
  n_pos : 0 < n
  two_le : 2 ≤ a
  tf : ∀ (m : ℤ) (x : I), m ≠ 0 → m • x = 0 → x = 0
def mt (Y : Type) [AddCommGroup Y] (m : ℕ) : Submodule ℤ Y :=
  LinearMap.range ((m : ℤ) • (LinearMap.id : Y →ₗ[ℤ] Y)) ⊔ Submodule.torsion ℤ Y
namespace Dat
variable {Y I : Type} [AddCommGroup Y] [AddCommGroup I] (D : Dat Y I)
def del : Module.End ℤ Y := D.g - (D.a : ℤ) • 1
def delI : Module.End ℤ I := D.gI - (D.a : ℤ) • 1
def nm : Module.End ℤ Y := ∑ j ∈ Finset.range D.n, ((D.a : ℤ) ^ j) • D.g ^ (D.n - j)
def U : Submodule ℤ Y := (LinearMap.range D.delI).comap D.d
abbrev W : Type := D.U ⧸ (LinearMap.range D.del ⊔ Submodule.torsion ℤ Y).submoduleOf D.U
abbrev EQ : Type :=
  LinearMap.ker D.d ⧸ ((LinearMap.ker D.d).map D.del ⊔ Submodule.torsion ℤ Y).submoduleOf (LinearMap.ker D.d)
abbrev ClQ : Type := I ⧸ (LinearMap.range D.d ⊔ LinearMap.range D.delI)
def SelInv (l : ℕ) : Set (Y ⧸ mt Y l) :=
  {x | ∃ y : Y, Submodule.Quotient.mk y = x ∧ D.g y - y ∈ mt Y l ∧ ∃ i : I, D.d y = (l : ℤ) • i}
end Dat
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
structure IsDat (γ : F ≃ₐ[L] F) (a : ℕ) (D : Dat (Additive Fˣ) (HeightOneSpectrum (𝓞 F) →₀ ℤ)) : Prop where
  n_eq : D.n = orderOf γ
  a_eq : D.a = a
  g_eq : ∀ α : Fˣ, D.g (Additive.ofMul α) = Additive.ofMul (actU γ⁻¹ α)
  gI_eq : ∀ 𝔡 P, D.gI 𝔡 P = 𝔡 (actP γ P)
  d_eq : ∀ (α : Fˣ) P, D.d (Additive.ofMul α) P = ordP P α
def SelL (l : ℕ) (L : Type) [Field L] [NumberField L] : Set (Lˣ ⧸ (powMonoidHom l : Lˣ →* Lˣ).range) :=
  {x | ∃ y : Lˣ, QuotientGroup.mk y = x ∧
    ∀ p : HeightOneSpectrum (𝓞 L), (l : 𝓞 L) ∉ p.asIdeal → (l : ℤ) ∣ ordP p y}
end UpperTheory.V.ZK.Ct
end


