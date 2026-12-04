-- Prove2me | Definitions.hex_7a.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_EigSumLeComapSemi
-- name    : Formalism_LocalToGlobal_IndefiniteReal_EigSumLeComapSemi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:05:05.489696+00:00
-- url     : https://prove2.me/theorems/7ae8171e-6f15-5fb3-a430-97805804f1c9
-- title:
--   Eig Sum Le Comap Semi
-- statement:
--   Definitions and structural lemmas for Eig Sum Le Comap Semi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EigSumLeComapSemi.lean

import Mathlib
import Definitions.hex_75.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxToPkgFamIn
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_cb.hex_fd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapPowSub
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
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col
section Gen
variable {K : Type} [Field K] {σ : K →+* ℂ}
def cxSys {I : Type} (σ : K →+* ℂ) (C : (I → K) → Prop) : (I → ℂ) → Prop :=
  fun y => ∃ x, C x ∧ y = fun i => σ (x i)
variable {V E : Type} [AddCommGroup V] [Module K V] [AddCommGroup E] [Module ℂ E]
variable {I : Type}
end Gen
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
variable {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
end CxData
section Concrete
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
variable (A : FamIn K G Pl0 T m) (X : CxData A.fam.amb)
structure HeckeThetaR (hE : ∀ t, (A.fam.R t).Pl × ℕ → Module.End ℂ X.EE) : Prop where

  intw : ∀ t i (u : X.FC t), X.Θ t (X.opC t (Sum.inl i) u) = hE t i (X.Θ t u)

  comm : PairComm (hE A.fam.μ0)

  parts : ∀ p : A.fam.base.Ix,
    X.EEp p = eigSum (hE A.fam.μ0) (cxSys A.fam.base.v0.embedding ((A.fam.R A.fam.μ0).HasRes p.1))
structure HeckeThetaL (hW : ∀ j t, (A.fam.L j t).Pl × ℕ → Module.End ℂ (X.W j)) : Prop where

  intw : ∀ j t i (u : X.FLC j t), X.θ' j t (X.opLC j t (Sum.inl i) u) = hW j t i (X.θ' j t u)

  comm : ∀ j, PairComm (hW j A.fam.μ0)

  parts : ∀ (j : Fin m) (p : A.fam.base.Ix),
    X.Wp j p = eigSum (hW j A.fam.μ0)
      (cxSys A.fam.base.v0.embedding ((A.fam.L j A.fam.μ0).HasRes (A.fam.tr j p.1)))
variable {A X}
variable (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
  (Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs))
  (Zsc : DefSub A.fam.amb → IndefScale A.fam.base)
end Concrete
end Formalism.IndefR.Cx


