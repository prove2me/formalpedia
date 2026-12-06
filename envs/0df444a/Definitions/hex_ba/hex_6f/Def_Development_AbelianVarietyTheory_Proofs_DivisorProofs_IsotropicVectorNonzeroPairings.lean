-- Prove2me | Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorNonzeroPairings
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorNonzeroPairings
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:46:36.350288+00:00
-- url     : https://prove2.me/theorems/ba6f18bf-9c52-533a-b68d-b7972ba30b2a
-- title:
--   Isotropic Vector Nonzero Pairings
-- statement:
--   Definitions and structural lemmas for Isotropic Vector Nonzero Pairings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorNonzeroPairings.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
namespace GlobalTheory.WittHyperbolicPairing
variable {E : Type} [Field E] {n : ℕ}
def hp (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E) (a b : Matrix (Fin n) (Fin 1) E) : E :=
  (Formalism.UG.cT σ a * J * b) 0 0
end GlobalTheory.WittHyperbolicPairing


