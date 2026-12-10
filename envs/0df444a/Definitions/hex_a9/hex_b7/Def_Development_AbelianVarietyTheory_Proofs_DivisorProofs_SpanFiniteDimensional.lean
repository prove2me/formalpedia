-- Prove2me | Definitions.hex_a9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanFiniteDimensional
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanFiniteDimensional
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T11:52:13.488493+00:00
-- url     : https://prove2.me/theorems/a9b7bdfd-8711-529d-9785-74ff2b9cdff1
-- title:
--   Span Finite Dimensional
-- statement:
--   Definitions and structural lemmas for Span Finite Dimensional, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanFiniteDimensional.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_7b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblOpOfConst
import Definitions.hex_0d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnlyTrivialPartner
import Definitions.hex_52.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeFixedAtOfSummands
import Definitions.hex_91.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsComplAtBot
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_42.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceTripleStabilizerFixed
import Definitions.hex_ac.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCompactArchimedeanMaximal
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftInv GlobalTheory.ThK.LiftSemis
namespace GlobalTheory.DefiniteLevel
open GlobalTheory.ThK.ConeEuler GlobalTheory.ThK.UnifLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
noncomputable def finPart {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : UA σ J →* UA σ J :=
  idemU σ J (1 - eInf F) (one_sub_idem eInf_idem)
end GlobalTheory.DefiniteLevel


