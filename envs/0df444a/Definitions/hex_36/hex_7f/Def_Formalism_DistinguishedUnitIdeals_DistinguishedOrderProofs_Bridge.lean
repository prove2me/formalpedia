-- Prove2me | Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:05:46.448346+00:00
-- url     : https://prove2.me/theorems/367f89d4-b3df-47e1-a919-8264995be920
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Bridge.lean

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
namespace BR
section den
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL]
end den
section retr
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {r : ℕ}
end retr
section lin
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
def St (m m' : ℤ) (W : Submodule LL D) (i : ℤ) : Submodule LL D :=
  if i < m then ⊥ else if i < m' then W else ⊤
def Wp (W : Submodule LL D) (i : ℤ) : Submodule LL D := if i < 0 then ⊥ else W
variable {r : ℕ} (lam : Fin r → D)
def Fy (LL : Type) {Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D]
    [Module LL D] {r : ℕ} (lam : Fin r → D) (x : Fin r → PowerSeries Ks) : Amb LL Ks D :=
  ∑ k, HahnSeries.ofPowerSeries ℤ Ks (x k) • cstD Ks (lam k)
end lin
end BR
namespace BR
section kill
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
def ev (Ks : Type) [CommRing Ks] [Algebra LL Ks] (f : D →ₗ[LL] LL) : (Ks ⊗[LL] D) →ₗ[LL] Ks :=
  (TensorProduct.rid LL Ks).toLinearMap ∘ₗ LinearMap.lTensor Ks f
end kill
section split
variable {O : Type} [CommRing O] {r : ℕ}
def sv (O : Type) [CommRing O] {r : ℕ} (k : Fin r) : Fin r → O := fun j => if k = j then 1 else 0
def ex (g : (Fin r → O) →ₗ[O] (Fin r → O)) (z : Fin r → PowerSeries O) : Fin r → PowerSeries O :=
  ∑ k, z k • cst (g (sv O k))
end split
section theta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL] {D : Type} [AddCommGroup D]
  [Module LL D] {r : ℕ}
end theta
end BR
namespace BR
section core
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL] {Ks : Type} [CommRing Ks]
  [Algebra LL Ks] {D : Type} [AddCommGroup D] [Module LL D] {r : ℕ}
def FA (LL : Type) [Field LL] {Ks : Type} [CommRing Ks] [Algebra LL Ks] {D : Type} [AddCommGroup D]
    [Module LL D] (lam : Fin r → D) (ρ : PowerSeries O →+* PowerSeries Ks)
    (y : Fin r → PowerSeries O) : Amb LL Ks D :=
  Fy LL lam fun k => ρ (y k)
variable (lam : Fin r → D) (ρ : PowerSeries O →+* PowerSeries Ks)
variable {lam} {ρ}
end core
end BR
namespace BR
section model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {B : E.Base O}
  {n : ℕ} {V : Type} [AddCommGroup V] [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n}
  {ell : ℕ} {H : ℕ → ℕ} {r : ℕ} {S : E.LevelData L c ell (abelian₂ B.p H ell) r} {LL : Type} [Field LL]
  [Algebra O LL] {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D] {R : LevelModel S LL Ks Δ D} {η : ℕ} {kind : ℕ → Kind}
  {b : ℕ → ℕ} {lam : Fin r → D} {U : ℕ → Submodule O (Fin r → O)}
end model
end BR
end Formalism.ExponentWindows.G


