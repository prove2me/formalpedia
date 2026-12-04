-- Prove2me | Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentMulNatPowOfMul
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentMulNatPowOfMul
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:18:37.22076+00:00
-- url     : https://prove2.me/theorems/de6aa02a-8cc8-55cf-a18c-84bad4f5f16e
-- title:
--   Exists Idempotent Mul Nat Pow Of Mul
-- statement:
--   Definitions and structural lemmas for Exists Idempotent Mul Nat Pow Of Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIdempotentMulNatPowOfMul.lean

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinAdIdent
section Generic
variable {R : Type} [CommRing R] {m n : ℕ} {J : Matrix (Fin m) (Fin n) R} {J' : Matrix (Fin n) (Fin m) R}
  {M : Matrix (Fin n) (Fin n) R} {M' : Matrix (Fin m) (Fin m) R}
def HasDiv (f : R) (I : AddSubgroup R) (w : ℕ → R) (L : AddSubgroup (Fin n → R)) (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) R,
    (∀ z : Fin n → R, (∀ i, z i ∈ I) → f • B.mulVec z ∈ L) ∧
    (∀ y ∈ L, ∃ z : Fin n → R, (∀ i, z i ∈ I) ∧ f • y = f • B.mulVec z) ∧
    (∀ y ∈ L, ∃ z : Fin n → R, (∀ i, z i ∈ I) ∧ f • M.mulVec y = f • B.mulVec fun i => w i.1 * z i) ∧
    (∀ z : Fin n → R, (∀ i, z i ∈ I) → ∃ y ∈ L, f • M.mulVec y = f • B.mulVec fun i => w i.1 * z i)
end Generic
section Red
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end Red
variable {D : D7}
def Good (N : ℕ) (f : Af D.host.F ⊗[D.host.F] D.host.E) : Prop :=
  f * f = f ∧ ∃ u : Formalism.L2.Herm.intAf D.host.F D.host.E, (u : EAf D) * (N : EAf D) = swapAE D f
section Away
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Away
end GlobalTheory.FinAdIdent
end


