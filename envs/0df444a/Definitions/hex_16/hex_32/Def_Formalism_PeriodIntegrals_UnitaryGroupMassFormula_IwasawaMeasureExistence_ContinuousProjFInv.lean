-- Prove2me | Definitions.hex_16.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ContinuousProjFInv
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ContinuousProjFInv
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T19:22:52.248481+00:00
-- url     : https://prove2.me/theorems/1632c91c-712d-5c3a-98b7-46817e93339e
-- title:
--   Continuous Proj FInv
-- statement:
--   Definitions and structural lemmas for Continuous Proj FInv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/ContinuousProjFInv.lean

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.IwaMeasEx.AfT
open NumberField Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S Formalism.L2.S.S7.WittLeviSubgroups
section Alg
variable {R : Type} [CommRing R] {n : ℕ}
end Alg
section Top
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] {n : ℕ}
variable {X : Type} [TopologicalSpace X] (m : X → GL (Fin n) R)
  (hm : Continuous fun x => (m x : Matrix (Fin n) (Fin n) R))
  (hmi : Continuous fun x => (((m x)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R))
include hm hmi
variable {ι : Type} [Fintype ι] (b : ι → (Fin n → R)) (lev : ι → ℕ) (e : ι ≃ Fin n)
  (P Q : Matrix (Fin n) (Fin n) R) (hQP : Q * P = 1) (hPQ : P * Q = 1) (hb : ∀ r i, b r i = P i (e r))
include hQP hPQ hb
end Top
variable (I : AutInst)
variable {I} {J : ℕ} (Fr : WittFrame I J)
def frF : Matrix (Fin I.n) (Fin I.n) (AEf I) :=
  (Fr.B : Matrix (Fin I.n) (Fin I.n) I.E).map (Formalism.UG.inclE (F := I.F) (Af I.F))
def frFi : Matrix (Fin I.n) (Fin I.n) (AEf I) :=
  ((Fr.B⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E).map (Formalism.UG.inclE (F := I.F) (Af I.F))
def frVi (v : InfinitePlace I.F) : Matrix (Fin I.n) (Fin I.n) ℂ :=
  ((Fr.B⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v
variable (c : Composition J)
def parA : Subgroup I.GA :=
  (parGL Fr.colF (levW c)).comap (projF I) ⊓ ⨅ v, (parGL (Fr.colV v) (levW c)).comap (projV I v)
end PI.IwaMeasEx.AfT


