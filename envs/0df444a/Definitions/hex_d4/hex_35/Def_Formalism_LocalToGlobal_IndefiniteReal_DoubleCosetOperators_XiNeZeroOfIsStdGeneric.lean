-- Prove2me | Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
-- name    : Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T17:49:22.104024+00:00
-- url     : https://prove2.me/theorems/d435152f-2d9e-5694-83f2-784dcacb9f9a
-- title:
--   Xi Ne Zero Of Is Std Generic
-- statement:
--   Definitions and structural lemmas for Xi Ne Zero Of Is Std Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
namespace Formalism.IndefR.NX
def mulC {q : ℕ} (c : ZMod q) : Multiplicative (ZMod q) →* Multiplicative (ZMod q) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft c)
section Gen
variable {ι : Type} [Fintype ι] (p : ι → ℕ) (r : ℕ)
def thXi {K : Type} [Field K] (ξ : ∀ x, ZMod (p x)) (θ : ∀ x, Multiplicative (ZMod (p x)) →* Kˣ) :
    ∀ x, Multiplicative (ZMod (p x)) →* Kˣ :=
  fun x => (θ x).comp (mulC (ξ x))
def psiXi {K : Type} [Field K] (ξ : ∀ x, ZMod (p x)) (θ : ∀ x, Multiplicative (ZMod (p x)) →* Kˣ) : Uup p r →* Kˣ :=
  psiStd p r (thXi p ξ θ)
variable {p r}
end Gen
section Rec
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
def U (N : NData R H what₂) : Subgroup (G0g N) :=
  Uup (fun kv : (Σ k : Fin 2, N.PlG k) => H.g kv.1) R.r
def psiUOf (N : NData R H what₂) {K : Type} [Field K] (ξ : ∀ kv : (Σ k : Fin 2, N.PlG k), ZMod (H.g kv.1))
    (θ : ∀ k : Fin 2, Multiplicative (ZMod (H.g k)) →* Kˣ) : U N →* Kˣ :=
  psiXi (fun kv : (Σ k : Fin 2, N.PlG k) => H.g kv.1) R.r ξ (fun kv => θ kv.1)
def thSide {K : Type} [Field K] (g : Fin 2 → ℕ) (θ : ∀ k : Fin 2, Multiplicative (ZMod (g k)) →* Kˣ) (b : Bool) :
    ∀ k : Fin 2, Multiplicative (ZMod (g k)) →* Kˣ :=
  fun k => if b then θ k else (θ k)⁻¹
def psiUD (D : D7) (i : D.ntw.Tw) (θ : ∀ k : Fin 2, Multiplicative (ZMod (D.host.g k)) →* (FractionRing (D.ntw.O i))ˣ)
    (b : Bool) : U D.nd →* (FractionRing (D.ntw.O i))ˣ :=
  psiUOf D.nd (xiRed D) (thSide D.host.g θ b)
def XiRedNZ (D : D7) : Prop := ∀ kv : (Σ k : Fin 2, D.nd.PlG k), xiRed D kv ≠ 0
end Rec
section PerPlace
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
def psiUPl (N : NData R H what₂) {K : Type} [Field K]
    (ψ : ∀ kv : (Σ k : Fin 2, N.PlG k), Multiplicative (ZMod (H.g kv.1)) →* Kˣ) : U N →* Kˣ :=
  psiStd (fun kv : (Σ k : Fin 2, N.PlG k) => H.g kv.1) R.r ψ
def psiUPlSide (N : NData R H what₂) {K : Type} [Field K]
    (ψ : ∀ kv : (Σ k : Fin 2, N.PlG k), Multiplicative (ZMod (H.g kv.1)) →* Kˣ) (b : Bool) : U N →* Kˣ :=
  if b then psiUPl N ψ else (psiUPl N ψ)⁻¹
end PerPlace
end Formalism.IndefR.NX


