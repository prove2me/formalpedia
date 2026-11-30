-- Prove2me | Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:30:42.406076+00:00
-- url     : https://prove2.me/theorems/f1fbedf0-b235-5f2a-a96e-7003681134aa
-- title:
--   Exists Unitary Class Rep Trivial At Cm
-- statement:
--   Definitions and structural lemmas for Exists Unitary Class Rep Trivial At Cm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitaryClassRepTrivialAtCm.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimes
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Theorems.hex_6c.hex_ee.Thm_Formalism_UG_P_afsplit_one_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.NormSum.RepAt
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
def matIn {R : Type} [CommRing R] (O : Subring R) (n : ℕ) : Subring (Matrix (Fin n) (Fin n) R) where
  carrier := {M | ∀ i j, M i j ∈ O}
  mul_mem' := fun {a b} ha hb i j => by
    rw [Matrix.mul_apply]; exact sum_mem fun l _ => mul_mem (ha i l) (hb l j)
  one_mem' := afsplit_one_mem O
  add_mem' := fun {a b} ha hb i j => add_mem (ha i j) (hb i j)
  zero_mem' := fun _ _ => zero_mem _
  neg_mem' := fun {a} ha i j => neg_mem (ha i j)
section Ad
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
def incInt : intAd F →+* 𝒮 :=
  (((Algebra.TensorProduct.includeRight : 𝔸 →ₐ[F] 𝒜) : 𝔸 →+* 𝒜).comp (intAd F).subtype).codRestrict _
    fun y => Subring.subset_closure (Or.inr ⟨y, rfl⟩)
end Ad
end GlobalTheory.NormSum.RepAt
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators


