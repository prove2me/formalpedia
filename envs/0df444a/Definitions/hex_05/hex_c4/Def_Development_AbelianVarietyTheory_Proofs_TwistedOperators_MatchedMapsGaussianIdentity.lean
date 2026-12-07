-- Prove2me | Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGaussianIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGaussianIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:03:10.612713+00:00
-- url     : https://prove2.me/theorems/05c4ffb3-aa06-596e-bcbd-d52b62de76cd
-- title:
--   Matched Maps Gaussian Identity
-- statement:
--   Definitions and structural lemmas for Matched Maps Gaussian Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatchedMapsGaussianIdentity.lean

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubGAlgDOne
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalAtFinitePlaceUnitaryGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.HoweNonsplitKerSmall
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.HoweNonsplitKerSmall
end


