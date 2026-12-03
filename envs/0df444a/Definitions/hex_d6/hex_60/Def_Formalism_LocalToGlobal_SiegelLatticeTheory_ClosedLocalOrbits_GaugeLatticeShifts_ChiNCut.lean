-- Prove2me | Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T07:47:26.528294+00:00
-- url     : https://prove2.me/theorems/d6603194-8484-56c5-aff9-0ab0997a764d
-- title:
--   Chi NCut
-- statement:
--   Definitions and structural lemmas for Chi NCut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ChiNCut.lean

import Mathlib
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.NormCut
section ChiN
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
def CongG (x y : VA X.B.I) : Prop := InAt X.B.I X.B.g X.B.g (x - y)
def ChiNBi : Prop :=
  ∀ κ k₁ k₂ : X.B.I.Gf, κ ∈ X.B.I.Kset → k₁ ∈ X.B.I.Kset → k₂ ∈ X.B.I.Kset →
    (∀ a, CongG X (X.B.I.fmat k₁⁻¹ *ᵥ X.f0 a) (X.f0 a)) →
    (∀ a, CongG X (X.B.I.fmat k₂ *ᵥ nxt X.e0 X.z0 a) (nxt X.e0 X.z0 a)) →
    chiN X (k₁ * κ * k₂) = chiN X κ
variable {u : D.what₂.Word} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def ColLatK {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (cs : ColSys X u what₂) : Prop :=
  ∀ ρ σ : cs.Cl, cs.lamOf ρ = cs.lamOf σ →
    ((cs.h ρ : X.B.I.Gf) * X.xu u)⁻¹ * ((cs.h σ : X.B.I.Gf) * X.xu u) ∈ X.B.I.Kset
def ColFix (u : D.what₂.Word) : Prop :=
  ∀ h h' : Formalism.L2.SG.PoincareInHH.PoincareSetting.Hfin X u,
    ((h : X.B.I.Gf) * X.xu u)⁻¹ * ((h' : X.B.I.Gf) * X.xu u) ∈ X.B.I.Kset →
      (∀ a, CongG X (X.B.I.fmat (((h : X.B.I.Gf) * X.xu u)⁻¹ * ((h' : X.B.I.Gf) * X.xu u)) *ᵥ X.f0 a) (X.f0 a)) ∧
      (∀ a, CongG X (X.B.I.fmat (((h : X.B.I.Gf) * X.xu u)⁻¹ * ((h' : X.B.I.Gf) * X.xu u)) *ᵥ nxt X.e0 X.z0 a)
        (nxt X.e0 X.z0 a))
variable {X}
end ChiN
section ColFixPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end ColFixPf
section ChiNFinal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end ChiNFinal
end Formalism.L2.SG.NormCut


