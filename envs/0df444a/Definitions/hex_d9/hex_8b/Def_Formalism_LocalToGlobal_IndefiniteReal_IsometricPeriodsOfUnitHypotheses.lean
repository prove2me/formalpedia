-- Prove2me | Definitions.hex_d9.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfUnitHypotheses
-- name    : Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfUnitHypotheses
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T08:27:38.701365+00:00
-- url     : https://prove2.me/theorems/d98b5a7a-5172-54aa-972c-44a3193b741d
-- title:
--   Isometric Periods Of Unit Hypotheses
-- statement:
--   Definitions and structural lemmas for Isometric Periods Of Unit Hypotheses, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsometricPeriodsOfUnitHypotheses.lean

import Mathlib
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
variable {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (cv : CrdV A)
def MIUnit2 (d : X.MIDat fc) : Prop :=
  (∀ e ∈ X.EEl true, d.V e ∈ X.EEl true ∧ ‖d.V e‖ = ‖e‖) ∧
    (∀ u x, fnorm ((fc X.zs).Dc.Xc u Bs.v0) ((d.U u).mulVec x) = fnorm ((fc X.zs).Dc.Xc u Bs.v0) x) ∧
    ((∀ u t, d.ζC u t ≠ 0) ∧ ∀ u w (k : K), Bs.v0.embedding k = d.ζC u (X.μ w) → vw w k = 0) ∧
    ∀ u, d.ζC u Bs.μ0 = 1
def MIstar2 (eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → K) →ₗ[K] A.FR t) (sEE : X.EE →ₗ⋆[ℂ] (fc X.zs).Sp.HH) : Prop :=
  ∃ d : X.MIDat fc, X.MIUnit2 d ∧ X.MIid eV sEE d ∧ X.AuNZ d
section Ident2
variable {eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → K) →ₗ[K] A.FR t} {sEE : X.EE →ₗ⋆[ℂ] (fc X.zs).Sp.HH} {d : X.MIDat fc}
end Ident2
end CxData
end Formalism.IndefR.Cx


