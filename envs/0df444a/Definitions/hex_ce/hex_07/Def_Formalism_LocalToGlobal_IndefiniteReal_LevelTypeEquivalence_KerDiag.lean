-- Prove2me | Definitions.hex_ce.hex_07.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_KerDiag
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_KerDiag
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:35:30.310813+00:00
-- url     : https://prove2.me/theorems/ce07b9d5-a717-56cf-a1c9-7e88eb1fd575
-- title:
--   Ker Diag
-- statement:
--   Definitions and structural lemmas for Ker Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/KerDiag.lean

import Definitions.hex_76.hex_dc.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EquivIoYOf
import Definitions.hex_38.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ThetaFinsetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Eqv.KerDiag
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def OmFinDRho (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsStdChar D ψ (-1) → IsInfFam θ →
    IsWeilDatumO ψ S T χS χT om → ∀ κ ∈ GfC S, ∀ κ' ∈ GfC T, ∀ (τ : D.what₂.Tau)
      (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) (f : WO S T → ℂ), IsThetaFunO ψ S T f →
      om (κ, κ') (Datum.dRho (heisO ψ S T) θ τ z f) = Datum.dRho (heisO ψ S T) θ τ z (om (κ, κ') f)
section Gen
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
end Gen
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
def VecDiagY : Prop :=
  ∀ t k, k + 1 < D.R.m →
    ∀ κS ∈ levG (Yc D k) (R.βY k) (flagL (R.datYt t k R.triv)),
    ∀ κT ∈ levG (Yc D (k + 1)) (R.βY (k + 1)) (flagL (R.datYt t (k + 1) R.triv)),
      rTup (R.βY k) (R.datYt t k R.triv) (finE (Yc D k) κS) =
          rTup (R.βY (k + 1)) (R.datYt t (k + 1) R.triv) (finE (Yc D (k + 1)) κT) →
        R.ωY t k (κS, κT) (R.vY t k) =
          (levChi (Yc D k) (R.βY k) (flagL (R.datYt t k R.triv)) κS *
            (levChi (Yc D (k + 1)) (R.βY (k + 1)) (flagL (R.datYt t (k + 1) R.triv)) κT)⁻¹) • R.vY t k
end Formalism.IndefR.Eqv.KerDiag
end


