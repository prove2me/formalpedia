-- Prove2me | Definitions.hex_83.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsFiniteCosets
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsFiniteCosets
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:07:57.522879+00:00
-- url     : https://prove2.me/theorems/839e582f-c1d8-4d45-8eeb-5ae288752c91
-- title:
--   Integral Units Finite Cosets
-- statement:
--   Definitions and structural lemmas for Integral Units Finite Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnitsFiniteCosets.lean

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CongNIndex
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def embO : 𝓞 E →+* RInt F E :=
  RingHom.codRestrict
    ((Algebra.TensorProduct.includeLeft : E →ₐ[F] AfE F E).toRingHom.comp (algebraMap (𝓞 E) E))
    (RInt F E) fun o => Subring.subset_closure (Set.mem_union_left _ ⟨⟨_, RingHom.mem_range.2 ⟨o, rfl⟩⟩, rfl⟩)
def redO (N : ℕ) : 𝓞 E →+* RInt F E ⧸ Ideal.span {(N : RInt F E)} :=
  (Ideal.Quotient.mk _).comp (embO F E)
def toU : intU F E ≃* (RInt F E)ˣ := Submonoid.unitsEquivUnitsType (RInt F E).toSubmonoid
end GlobalTheory.CongNIndex


