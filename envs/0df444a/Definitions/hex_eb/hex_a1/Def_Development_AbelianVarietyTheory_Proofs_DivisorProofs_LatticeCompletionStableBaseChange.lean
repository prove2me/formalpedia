-- Prove2me | Definitions.hex_eb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionStableBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionStableBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T22:41:23.890358+00:00
-- url     : https://prove2.me/theorems/eba10d80-d43d-5c10-a5b6-237ecfc5d895
-- title:
--   Lattice Completion Stable Base Change
-- statement:
--   Definitions and structural lemmas for Lattice Completion Stable Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionStableBaseChange.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.FinPartLat
open scoped TensorProduct Matrix
open IsDedekindDomain
def incF (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] : Af F ⊗[F] E →ₗ[F] AF F ⊗[F] E :=
  TensorProduct.map (LinearMap.inr F (Ainf F) (Af F)) LinearMap.id
def prF (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] : AF F ⊗[F] E →ₐ[F] Af F ⊗[F] E :=
  Algebra.TensorProduct.map (sndA F) (AlgHom.id F E)
def inrA {F : Type} [Field F] [NumberField F] (a : Af F) : AF F := LinearMap.inr F (Ainf F) (Af F) a
end GlobalTheory.FinPartLat


