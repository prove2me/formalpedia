-- Prove2me | Definitions.hex_e6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcreteProjectorEqOrthogonalProjection
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcreteProjectorEqOrthogonalProjection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:34:18.74827+00:00
-- url     : https://prove2.me/theorems/e66a92f9-6dd6-5349-97bb-9323e127ed29
-- title:
--   Concrete Projector Eq Orthogonal Projection
-- statement:
--   Definitions and structural lemmas for Concrete Projector Eq Orthogonal Projection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConcreteProjectorEqOrthogonalProjection.lean

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin Formalism.DivisionValues
noncomputable section
namespace GlobalTheory.EtaJoin
section Gen
variable {K : Type} [Field K] [StarRing K] {n d : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (σ : K →+* ℂ) (J : (Fin n → K) →ₛₗ[σ] W)
end Gen
end GlobalTheory.EtaJoin
namespace GlobalTheory.EtaJoin
section Gen2
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n d : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {σ : K →+* ℂ} {V : Type} [AddCommGroup V] [Module K V]
end Gen2
end GlobalTheory.EtaJoin


