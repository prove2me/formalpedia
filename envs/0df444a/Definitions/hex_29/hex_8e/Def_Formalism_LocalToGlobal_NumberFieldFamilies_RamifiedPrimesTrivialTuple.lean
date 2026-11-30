-- Prove2me | Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:45:30.618145+00:00
-- url     : https://prove2.me/theorems/298ec498-1951-4399-b279-54ac6ba5d7ef
-- title:
--   Ramified Primes Trivial Tuple
-- statement:
--   Definitions and structural lemmas for Ramified Primes Trivial Tuple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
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
namespace Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
def QpSet (Tp : TupTied D C nch) (μ : D.what₂.Tup) : Set ℕ :=
  {p | p.Prime ∧ ∃ w, OverP D.host p w ∧ ¬ (Tp.xi μ).UnrAt w}
def QPlSet (Tp : TupTied D C nch) (μ : D.what₂.Tup) : Set (HeightOneSpectrum (𝓞 D.host.F)) :=
  {v | Tp.InQ' μ v}
def XiRamFin (Tp : TupTied D C nch) : Prop :=
  ∀ μ, (QpSet Tp μ).Finite ∧ (QPlSet Tp μ).Finite
def XiUnrG (Tp : TupTied D C nch) : Prop :=
  ∀ μ i w, OverP D.host (D.host.g i) w → (Tp.xi μ).UnrAt w
def QDegOne (Tp : TupTied D C nch) : Prop :=
  ∀ μ v, Tp.InQ' μ v → (Ideal.absNorm v.asIdeal).Prime
def QpOf (Tp : TupTied D C nch) (hf : XiRamFin Tp) (μ : D.what₂.Tup) : Finset ℕ := (hf μ).1.toFinset
def QPlOf (Tp : TupTied D C nch) (μ : D.what₂.Tup) : Type := {v : HeightOneSpectrum (𝓞 D.host.F) // Tp.InQ' μ v}
@[instance_reducible] def finQOf (Tp : TupTied D C nch) (hf : XiRamFin Tp) (μ : D.what₂.Tup) : Fintype (QPlOf Tp μ) := (hf μ).2.fintype
def qvOf (Tp : TupTied D C nch) (μ : D.what₂.Tup) (v : QPlOf Tp μ) : ℕ := Ideal.absNorm v.1.asIdeal
def mult (P : HeightOneSpectrum (𝓞 D.host.E)) (I : Ideal (𝓞 D.host.E)) : ℕ :=
  Multiset.count P.asIdeal (UniqueFactorizationMonoid.normalizedFactors I)
def vddOf (pr : ℕ → D.what₂.Tau → HeightOneSpectrum (𝓞 D.host.E)) (p : ℕ) (τ : D.what₂.Tau) : ℝ :=
  if p.Prime then
    (mult (pr p τ) (differentIdeal ℤ (𝓞 D.host.E)) : ℝ) / (mult (pr p τ) (Ideal.span {((p : ℕ) : 𝓞 D.host.E)}) : ℝ)
  else 0
def XiRamFinE (Tp : TupTied D C nch) : Prop :=
  ∀ μ, {w : HeightOneSpectrum (𝓞 D.host.E) | ¬ (Tp.xi μ).UnrAt w}.Finite
structure ConjAt (D : D7) where
  M : ℕ → Type
  [instM : ∀ j, NormedAddCommGroup (M j)]
  [instMi : ∀ j, InnerProductSpace ℂ (M j)]
  [instMf : ∀ j, FiniteDimensional ℂ (M j)]
  T : ℕ → Type
  [instT : ∀ j, NormedAddCommGroup (T j)]
  [instTi : ∀ j, InnerProductSpace ℂ (T j)]
  [instTf : ∀ j, FiniteDimensional ℂ (T j)]
  th : ∀ j, T j →ₗ[ℂ] M j
  part : ∀ j, D.what₂.FT → Submodule ℂ (M j)
attribute [instance] ConjAt.instM ConjAt.instMi ConjAt.instMf ConjAt.instT ConjAt.instTi ConjAt.instTf
def lamAt (A : ConjAt D) (j : ℕ) (π : D.what₂.FT) : ℝ :=
  (LinearMap.trace ℂ (A.M j) (A.th j ∘ₗ LinearMap.adjoint (A.th j) ∘ₗ
    ((A.part j π).starProjection : A.M j →ₗ[ℂ] A.M j))).re / (Module.finrank ℂ (A.part j π) : ℝ)
open Classical in

def logLamOf (A : (D.what₂.LL →+* ℂ) → ConjAt D) (j : ℕ) (π : D.what₂.FT) (e : D.what₂.LL →+* ℂ) : ℝ :=
  if e = D.what₂.embLL then Real.log (D.what₂.lamP D.what₂.mu0 j π) else Real.log (lamAt (A e) j π)
end Formalism.L2.Fam.DivCQ
end


