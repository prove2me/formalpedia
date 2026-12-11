-- Prove2me | Definitions.hex_33.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairEquivariance
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairEquivariance
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:13:00.36914+00:00
-- url     : https://prove2.me/theorems/33cf1c77-3834-5890-8a31-020cdae8d3f7
-- title:
--   Adapted Plane Pair Equivariance
-- statement:
--   Definitions and structural lemmas for Adapted Plane Pair Equivariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairEquivariance.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_0d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesaw
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.DblSiegelInv
section Alg
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {c : S →ₐ[R] S}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {ξ : S} {JA : Matrix α α S} {JB : Matrix β β S} {κ : Type} [Fintype κ]
end Alg
section Plane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def pm {n n₁ : ℕ} (H : Plane E n n₁) : Matrix (Fin n) (Unit ⊕ (Fin n₁ ⊕ Unit)) E :=
  Matrix.of fun i k => Sum.elim (fun _ => H.x i) (Sum.elim (fun j => H.ι i j) (fun _ => H.y i)) k
end Plane
end GlobalTheory.DblSiegelInv


