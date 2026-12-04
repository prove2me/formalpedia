-- Prove2me | Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T13:55:19.163705+00:00
-- url     : https://prove2.me/theorems/54312034-8e34-5e91-ba3a-82a730efb9ef
-- title:
--   Exists Torus
-- statement:
--   Definitions and structural lemmas for Exists Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ExistsTorus.lean

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.CMAdele
open GlobalTheory.Doubling (absE)
namespace PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def atI (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] : Ideal (AE F E) where
  carrier := {a | At (evI F) a}
  add_mem' := fun {a b} ha hb u hu => by rw [smul_add, ha u hu, hb u hu, add_zero]
  zero_mem' := fun u _ => smul_zero u
  smul_mem' := fun c a ha u hu => by rw [smul_eq_mul, ← mul_smul_comm, ha u hu, mul_zero]
end PositivityTheory.ThKG.CayleyTransformDarboux
end


