-- Prove2me | Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T08:54:03.267717+00:00
-- url     : https://prove2.me/theorems/41801f5a-0e02-58d3-983c-e42a8a7523ee
-- title:
--   Hecke Tate Functional Equation CM
-- statement:
--   Definitions and structural lemmas for Hecke Tate Functional Equation CM, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/HeckeTateFunctionalEquationCM.lean

import Mathlib
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBase
import Definitions.hex_61.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndex
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_c0.hex_62.Thm_GlobalTheory_StdAdelicChar_existsUnique_isStdChar
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_StdCharUnique_existsUnique_isStdChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (AF psiV)
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
namespace GlobalTheory.HeckeEps
variable {E : Type} [Field E] [NumberField E]
variable (E) in

def stdChar : AddChar (AF E) ℂ := (GlobalTheory.StdCharUnique.existsUnique_isStdChar E).exists.choose
def psiAt (w : HeightOneSpectrum (𝓞 E)) (x : w.adicCompletion E) : ℂ := psiV E (stdChar E) w x
def diffExp (w : HeightOneSpectrum (𝓞 E)) : ℕ := multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E))
open Classical in

def gaussTerm (χ : HChar E) (w : HeightOneSpectrum (𝓞 E)) (c : Eˣ) (y : E) : ℂ :=
  if h : y = 0 then 0 else
    (((χ.locK w (Units.mk0 y h))⁻¹ : ℂˣ) : ℂ) * psiAt w (algebraMap E (w.adicCompletion E) (y / c))
def gaussSumAt (χ : HChar E) (w : HeightOneSpectrum (𝓞 E)) (a : ℕ) (c : Eˣ) : ℂ :=
  ∑ᶠ y : (𝓞 E ⧸ w.asIdeal ^ a)ˣ, gaussTerm χ w c ((Quotient.out (y : 𝓞 E ⧸ w.asIdeal ^ a) : 𝓞 E) : E)
def locEps (χ : HChar E) (w : HeightOneSpectrum (𝓞 E)) (a : ℕ) (s : ℂ) : ℂ :=
  ((χ.locK w (unif w ^ (a + diffExp w)) : ℂˣ) : ℂ) *
    ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ (-s * ((a + diffExp w : ℕ) : ℂ)) *
    ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ ((diffExp w : ℂ) / 2) *
    if a = 0 then 1 else gaussSumAt χ w a (unif w ^ (a + diffExp w))
def finEps (χ : HChar E) (a : HeightOneSpectrum (𝓞 E) →₀ ℕ) (s : ℂ) : ℂ := ∏ᶠ w, locEps χ w (a w) s
def archEps {I : Type} [Fintype I] (n : I → ℤ) : ℂ := (-Complex.I) ^ (∑ i, (n i).natAbs)
instance finite_units_quot (w : HeightOneSpectrum (𝓞 E)) (a : ℕ) : Finite (𝓞 E ⧸ w.asIdeal ^ a)ˣ := by
  have : Finite (𝓞 E ⧸ w.asIdeal ^ a) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ w.ne_bot)
  infer_instance
end GlobalTheory.HeckeEps
namespace GlobalTheory.Published
open GlobalTheory.HeckeEps
def HeckeEntire : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ) (m : I → ℤ) (χ : HChar E),
    IsCMType φ → IsUnitary χ → HasInf χ φ m → (∃ i, m i ≠ 0) → ∃ Λ, IsHeckeL χ Λ
def HeckeTateFunctionalEquation : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (I : Type) [Fintype I] (φ : I → E →+* ℂ), IsCMType φ →
    ∀ (χ : HChar E) (n : I → ℤ) (a : HeightOneSpectrum (𝓞 E) →₀ ℕ), IsUnitary χ → Formalism.L2.Host.HChar.HasInf χ φ n →
      (∃ i, n i ≠ 0) → (∀ w, ExpAt χ w (a w)) →
        ∃ Λ Λ' : ℂ → ℂ, IsCompletedL χ n Λ ∧ IsCompletedL χ⁻¹ (fun i => -n i) Λ' ∧
          ∀ s : ℂ, Λ s = archEps n * finEps χ a s * Λ' (1 - s)
def HeckeTateFunctionalEquationCM : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ) (m : I → ℤ) (χ : HChar E)
    (a : HeightOneSpectrum (𝓞 E) →₀ ℕ) (Λ Λ' : ℂ → ℂ), IsCMType φ → IsUnitary χ → HasInf χ φ m → (∃ i, m i ≠ 0) →
      (∀ w, ExpAt χ w (a w)) → IsHeckeL χ Λ → IsHeckeL χ⁻¹ Λ' → ∀ s : ℂ,
        (∀ (i : I) (k : ℕ), s + ((|m i| : ℤ) : ℂ) ≠ -k) → (∀ (i : I) (k : ℕ), 1 - s + ((|m i| : ℤ) : ℂ) ≠ -k) →
          LInf m s * Λ s = Complex.I ^ (∑ i, (2 * m i).natAbs) * finEps χ a s * (LInf m (1 - s) * Λ' (1 - s))
end GlobalTheory.Published
end


