-- Prove2me | Definitions.hex_2f.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_KillTransferAlt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_KillTransferAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:27:25.255862+00:00
-- url     : https://prove2.me/theorems/2fd5c5d8-120c-5222-a671-ea16d1268845
-- title:
--   Kill Transfer Alt
-- statement:
--   Definitions and structural lemmas for Kill Transfer Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CharpolyFromTrace/KillTransferAlt.lean

import Definitions.hex_28.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_LimitEig
import Definitions.hex_43.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial
open GlobalTheory.WeilDeligne GlobalTheory.Cong
namespace UpperTheory.Gal.NearKilling
section Weil
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
structure IneRel (x y : WD h) : Prop where
  pol : ∀ s, x.charPol (ineIncl h s) = y.charPol (ineIncl h s)
  eig : ∀ ξ, EigZero y ξ → EigZero x ξ
end Weil
def KillTransfer : Prop :=
  ∀ (I V V' : Type) [Group I] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V'] (ρ : Representation ℂ I V) (ρ' : Representation ℂ I V'), (Set.range ρ).Finite →
    (∀ s, LinearMap.trace ℂ V (ρ s) = LinearMap.trace ℂ V' (ρ' s)) →
    ∀ x : MonoidAlgebra ℂ I, ρ'.asAlgebraHom x = 0 → ρ.asAlgebraHom x = 0
def SplitOff : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (z : WDRep h V) (c : G E Ω → ℂ) (γ : ↥(Ine (F := E) A)) (q : ℂ[X]), q.eval (c γ) ≠ 0 →
    (∀ (g : Weil h) (s : ↥(Ine (F := E) A)), c (ineConj g s) = c s) →
    (∀ s : ↥(Ine (F := E) A), (z.ρ (ineIncl h s) - c s • 1) * aeval (z.ρ (ineIncl h γ)) q = 0) →
    (∀ s : ↥(Ine (F := E) A), aeval (z.ρ (ineIncl h γ)) q * (z.ρ (ineIncl h s) - c s • 1) = 0) →
    (∀ v, (∀ s : ↥(Ine (F := E) A), z.ρ (ineIncl h s) v = c s • v) → z.N v = 0) →
    UpperTheory.GalN.SplW c ((z.ρ (ineIncl h γ)).charpoly.rootMultiplicity (c γ)) (WD.mk z)
def SplOfRel : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (x y : WD h), IneRel x y →
    ∀ (u : WD h) (c : G E Ω → ℂ) (t : ℕ), ∀ γ ∈ Ine (F := E) A, ((y.lpSum u).inePol γ).rootMultiplicity (c γ) ≤ t →
      UpperTheory.GalN.SplW c t (y.lpSum u) → UpperTheory.GalN.SplW c t (x.lpSum u)
def CommWild : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (s s' : G E Ω), s ∈ Ine (F := E) A →
    s' ∈ Ine (F := E) A → ∀ z : Ω, z ≠ 0 → A.valuation ((s * s' * s⁻¹ * s'⁻¹) z / z - 1) < 1
def AwOfRel : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (x y : WD h), x.lpDim = y.lpDim → (y.unr → x = y) →
    (UpperTheory.GalS.TmW y → IneRel x y) → UpperTheory.GalS.Aw x y
end UpperTheory.Gal.NearKilling


