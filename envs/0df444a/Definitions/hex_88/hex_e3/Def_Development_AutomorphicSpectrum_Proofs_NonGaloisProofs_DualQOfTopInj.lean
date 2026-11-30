-- Prove2me | Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
-- name    : Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:14:25.520115+00:00
-- url     : https://prove2.me/theorems/88e349e9-9bc1-56b3-9040-320664e8feac
-- title:
--   Dual QOf Top Inj
-- statement:
--   Definitions and structural lemmas for Dual QOf Top Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/DualQOfTopInj.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_a3.hex_89.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsPerfectCharacterQuotient
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
import Definitions.hex_e4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCocycle
import Definitions.hex_69.hex_72.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCoboundaryStatement
import Definitions.hex_24.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicCupTwoCochainLocallyConstant
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
namespace GlobalTheory.CompanionTheory.LocDual.Q
section Defs
variable (G : Type) [Group G] [TopologicalSpace G] (N : ℕ) (χ : G →* (ZMod N)ˣ)
def TopChars : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module (ZMod N) M] [Finite M] (z : G × G → M), IsLocallyConstant z →
    (∀ g h k, (χ g : ZMod N) • z (h, k) - z (g * h, k) + z (g, h * k) - z (g, h) = 0) →
    (∀ ψ : M →+ ZMod N, ∃ f : G → ZMod N, IsLocallyConstant f ∧
      ∀ g h, (χ g : ZMod N) * f h - f (g * h) + f g = ψ (z (g, h))) →
    ∃ f : G → M, IsLocallyConstant f ∧ ∀ g h, (χ g : ZMod N) • f h - f (g * h) + f g = z (g, h)
def PairLeft : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Finite W] (a : G → W →+ W), (∀ m, a 1 m = m) →
    (∀ g h m, a (g * h) m = a g (a h m)) → (∀ m, IsLocallyConstant fun g => a g m) →
  ∀ (W' : Type) [AddCommGroup W'] [Finite W'] (a' : G → W' →+ W'), (∀ m, a' 1 m = m) →
    (∀ g h m, a' (g * h) m = a' g (a' h m)) → (∀ m, IsLocallyConstant fun g => a' g m) →
  ∀ P : W →+ W' →+ ZMod N, (∀ x, (∀ y, P x y = 0) → x = 0) → (∀ y, (∀ x, P x y = 0) → y = 0) →
    (∀ g x y, P (a g x) (a' g y) = (χ g : ZMod N) * P x y) →
  ∀ S : AddSubgroup (G → W), (∀ m : W, (fun g => a g m - m) ∈ S) →
    (∀ s ∈ S, (IsLocallyConstant s ∧ ∀ g h, s (g * h) = s g + a g (s h))) →
  ∀ c : G → W, (IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + a g (c h)) →
    (∀ c' : G → W', (IsLocallyConstant c' ∧ ∀ g h, c' (g * h) = c' g + a' g (c' h)) →
      (∀ s ∈ S, (∃ f : G → ZMod N, IsLocallyConstant f ∧
        ∀ g h, (χ g : ZMod N) * f h - f (g * h) + f g = P (s g) (a' g (c' h)))) →
      (∃ f : G → ZMod N, IsLocallyConstant f ∧
        ∀ g h, (χ g : ZMod N) * f h - f (g * h) + f g = P (c g) (a' g (c' h)))) → c ∈ S
def PairRight : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Finite W] (a : G → W →+ W), (∀ m, a 1 m = m) →
    (∀ g h m, a (g * h) m = a g (a h m)) → (∀ m, IsLocallyConstant fun g => a g m) →
  ∀ (W' : Type) [AddCommGroup W'] [Finite W'] (a' : G → W' →+ W'), (∀ m, a' 1 m = m) →
    (∀ g h m, a' (g * h) m = a' g (a' h m)) → (∀ m, IsLocallyConstant fun g => a' g m) →
  ∀ P : W →+ W' →+ ZMod N, (∀ x, (∀ y, P x y = 0) → x = 0) → (∀ y, (∀ x, P x y = 0) → y = 0) →
    (∀ g x y, P (a g x) (a' g y) = (χ g : ZMod N) * P x y) →
  ∀ S : AddSubgroup (G → W'), (∀ m : W', (fun g => a' g m - m) ∈ S) →
    (∀ s ∈ S, (IsLocallyConstant s ∧ ∀ g h, s (g * h) = s g + a' g (s h))) →
  ∀ c' : G → W', (IsLocallyConstant c' ∧ ∀ g h, c' (g * h) = c' g + a' g (c' h)) →
    (∀ c : G → W, (IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + a g (c h)) →
      (∀ s ∈ S, (∃ f : G → ZMod N, IsLocallyConstant f ∧
        ∀ g h, (χ g : ZMod N) * f h - f (g * h) + f g = P (c g) (a' g (s h)))) →
      (∃ f : G → ZMod N, IsLocallyConstant f ∧
        ∀ g h, (χ g : ZMod N) * f h - f (g * h) + f g = P (c g) (a' g (c' h)))) → c' ∈ S
end Defs
section Act
variable {G : Type} [Group G] {LL O V : Type} [Field LL] [CommRing O] [Algebra O LL] [AddCommGroup V] [Module LL V]
  [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
end Act
section Core
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
end Core
end GlobalTheory.CompanionTheory.LocDual.Q


