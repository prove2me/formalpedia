-- Prove2me | Definitions.hex_25.hex_99.Def_Formalism_LocalToGlobal_InertKernelTheory_TieSerPin
-- name    : Formalism_LocalToGlobal_InertKernelTheory_TieSerPin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:24:07.652362+00:00
-- url     : https://prove2.me/theorems/2599d4aa-d4c7-5da7-a1ef-64ef40751217
-- title:
--   Tie Ser Pin
-- statement:
--   Definitions and structural lemmas for Tie Ser Pin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/TieSerPin.lean

import Definitions.hex_e7.hex_34.Def_Formalism_LocalToGlobal_InertKernelTheory_SecondKernelEntrywiseLastLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
namespace Formalism.L2.KerInert.SecondKernelSeries
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances
def srOf {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X) (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1)) :
    MvPowerSeries (X.ZA j) Y.Kc :=
  ((Y.eS j La * (Y.eT j La')⁻¹ : X.G.Kf)) • Y.ThF j La La'
def TieSerOf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Sys p) (Y : Pend X) (j : ℕ), TieSerAt (Y := Y) (srOf Y) j
def TieSerPin : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Sys p) (Y : Pend X) (Sr : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Y.Kc) (j : ℕ),
    TieSerAt (Y := Y) Sr j → ∀ La ∈ Y.Rep j, ∀ (c' : X.Lv.comp (j + 1)) (L' : (X.Pj (j + 1)).Tup), (X.Pj (j + 1)).IsLatTup L' →
      Sr j La (c', L') = srOf Y j La (c', L')
def TiesAtSer : Prop :=
  ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (Kc0 : G.Consts) (Dx : DivX D)
    (cX : ExtraC) (ex : Extra D L hT Gi Gl Kc0 Dx cX) (t : KerEntTied ex) (u : D.what₂.Word) (μ : D.what₂.Tup)
    (p : ℕ) [Fact p.Prime] (X : Sys p) (Y : Pend X) (σ : D.what₂.LL →+* X.G.Kf)
    (cls : ∀ j, X.Lv.comp j → (X.Pj j).Tup → (D.chTw u μ).cls j)
    (cmp : ∀ j, ((ex.tw.fm u μ).lat j).V →ₛₗ[σ] X.Fm j) (ι : ℂ →+* Y.Kc)
    (Rd : ∀ j, X.Lv.comp (j + 1) → (X.Pj (j + 1)).Tup →
      ((D.chTw u μ).cls (j + 1) → (D.chTw u μ).Y (j + 1) → ℂ) →ₛₗ[ι] XspC (X.Pj (j + 1)) Y.Kc)
    (Sr : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Y.Kc) (j : ℕ),
    TieSerAt (Y := Y) Sr j →
      (TiesAt t u μ cls cmp ι Rd Sr j ↔ TiesAt t u μ cls cmp ι Rd (srOf Y) j)
end Formalism.L2.KerInert.SecondKernelSeries


