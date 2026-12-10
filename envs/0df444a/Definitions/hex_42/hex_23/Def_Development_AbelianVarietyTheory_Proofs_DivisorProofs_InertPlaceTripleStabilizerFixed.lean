-- Prove2me | Definitions.hex_42.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceTripleStabilizerFixed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceTripleStabilizerFixed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T09:57:51.410421+00:00
-- url     : https://prove2.me/theorems/4223eb81-f027-5dd4-84fe-155be198e28e
-- title:
--   Inert Place Triple Stabilizer Fixed
-- statement:
--   Definitions and structural lemmas for Inert Place Triple Stabilizer Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceTripleStabilizerFixed.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizableApproximationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.UnifLevel
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.ConeEuler
open scoped TensorProduct Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def awayU {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : Pl F) : UA σ J →* UA σ J :=
  idemU σ J (1 - eFin v) (one_sub_idem (eFin_idem v))
end GlobalTheory.ThK.UnifLevel


