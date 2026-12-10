-- Prove2me | Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T08:30:27.325496+00:00
-- url     : https://prove2.me/theorems/ecd2b27d-9cb3-510b-8b0e-68ed03b04474
-- title:
--   No Mon Multideg
-- statement:
--   Definitions and structural lemmas for No Mon Multideg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
section Fock
variable {R : Type} [CommRing R] {σ : Type}
end Fock
section Split
variable {T : Type} [Fintype T] {r K : ℕ}
end Split
section Mon
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
def tvar (v : TL J nL r × Fin (r + K)) : TV n' (m + 1) := (posOf n' (posTL Fr v.1), Fin.cast hk.symm v.2)
def joinE (bp : TL J nL r × Fin r →₀ ℕ) (bn : TL J nL r × Fin K →₀ ℕ) : TL J nL r × Fin (r + K) → ℕ :=
  fun v => Fin.addCases (fun a => bp (v.1, a)) (fun b => bn (v.1, b)) v.2
def bigE (rho : TL J nL r × Fin (r + K) → ℕ) (bp : TL J nL r × Fin r →₀ ℕ) (bn : TL J nL r × Fin K →₀ ℕ) :
    TL J nL r × Fin (r + K) → ℕ :=
  fun v => rho v + lowP Fr p v.1 * joinE nL bp bn v
def bigM (rho : TL J nL r × Fin (r + K) → ℕ) (bp : TL J nL r × Fin r →₀ ℕ) (bn : TL J nL r × Fin K →₀ ℕ) :
    TV n' (m + 1) →₀ ℕ :=
  Finsupp.mapDomain (tvar Fr hk nL) (Finsupp.equivFunOnFinite.symm (bigE Fr p nL rho bp bn))
def mPl (bp : TL J nL r × Fin r →₀ ℕ) : TV n' (m + 1) →₀ ℕ :=
  ∑ v : TL J nL r × Fin r, Finsupp.single (plVar Fr hk nL v.1 v.2) (lowP Fr p v.1 * bp v)
def mNo (bn : TL J nL r × Fin K →₀ ℕ) : TV n' (m + 1) →₀ ℕ :=
  ∑ v : TL J nL r × Fin K, Finsupp.single (noVar Fr hk nL v.1 v.2) (lowP Fr p v.1 * bn v)
variable {Fr p hk nL}
end Mon
end Formalism.MainNotions.Proposition5Numerics


