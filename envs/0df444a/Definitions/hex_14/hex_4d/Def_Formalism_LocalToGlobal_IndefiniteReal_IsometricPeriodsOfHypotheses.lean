-- Prove2me | Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
-- name    : Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T08:22:46.315259+00:00
-- url     : https://prove2.me/theorems/144d6094-e661-50b1-a205-4474584a5f0f
-- title:
--   Isometric Periods Of Hypotheses
-- statement:
--   Definitions and structural lemmas for Isometric Periods Of Hypotheses, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsometricPeriodsOfHypotheses.lean

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_83.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CutPassage
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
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
structure MIDat (fc : DefSub A → DefFace Bs) where

  V : X.EE →ₗ[ℂ] X.EE

  a : (fc X.zs).Dc.Mem → ℂ

  U : ∀ u, Matrix (Fin ((fc X.zs).Dc.a u)) (Fin ((fc X.zs).Dc.a u)) ℂ

  ζC : (fc X.zs).Dc.Mem → Bs.Tup → ℂ
variable {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (cv : CrdV A)
def MIUnit (d : X.MIDat fc) : Prop :=
  (∀ e ∈ X.EEl true, d.V e ∈ X.EEl true ∧ ‖d.V e‖ = ‖e‖) ∧
    (∀ u x, fnorm ((fc X.zs).Dc.Xc u Bs.v0) ((d.U u).mulVec x) = fnorm ((fc X.zs).Dc.Xc u Bs.v0) x) ∧
    (∀ u t, ∃ n : ℕ, 0 < n ∧ d.ζC u t ^ n = 1) ∧ ∀ u, d.ζC u Bs.μ0 = 1
def AuNZ (d : X.MIDat fc) : Prop := ∀ u, d.a u ≠ 0
def MIid (eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → K) →ₗ[K] A.FR t) (sEE : X.EE →ₗ⋆[ℂ] (fc X.zs).Sp.HH)
    (d : X.MIDat fc) : Prop :=
  ∀ u t (φ : Fin ((fc X.zs).Dc.a u) → K) (F : Fin ((fc X.zs).Df1.nV t) → K),
    d.ζC u t * Bs.v0.embedding ((fc X.zs).Dc.Pt u t φ F) =
      d.a u * ⟪sEE (d.V (X.Θ t (X.jR t (eV t F)))), (fc X.zs).Sp.Pu u ((d.U u).mulVec (cpt Bs.v0.embedding φ))⟫_ℂ
def MIstar (eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → K) →ₗ[K] A.FR t) (sEE : X.EE →ₗ⋆[ℂ] (fc X.zs).Sp.HH) : Prop :=
  ∃ d : X.MIDat fc, X.MIUnit d ∧ X.MIid eV sEE d ∧ X.AuNZ d
def EVTie (eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → K) →ₗ[K] A.FR t) : Prop :=
  (∀ t F, eV t F ∈ cv.v0R X.zs true t) ∧
    ∀ t F (x : Fin ((lv (fc X.zs) true).dQ t) → K),
      cv.hR t (cr.toR X.zs true t x) (eV t F) =
        cv.hR t (cr.toR X.zs true t x) (cr.toR X.zs true t (((fc X.zs).Df1.Pq t).mulVec F))
def SEEIso (sEE : X.EE →ₗ⋆[ℂ] (fc X.zs).Sp.HH) : Prop :=
  (∀ e ∈ X.EEl true, X.nP true * ‖sEE e‖ ^ 2 = ‖e‖ ^ 2) ∧ (∀ e ∈ X.EEl true, sEE e ∈ (fc X.zs).Sp.Rw) ∧
    Module.finrank ℂ (fc X.zs).Sp.Rw = Module.finrank ℂ (X.EEl true)
def zetaOf (d : X.MIDat fc) (u : (fc X.zs).Dc.Mem) (t : Bs.Tup) : K :=
  open Classical in if h : ∃ k : K, Bs.v0.embedding k = d.ζC u t then h.choose else 1
section Ident
variable {eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → K) →ₗ[K] A.FR t} {sEE : X.EE →ₗ⋆[ℂ] (fc X.zs).Sp.HH} {d : X.MIDat fc}
end Ident
end CxData
end Formalism.IndefR.Cx


