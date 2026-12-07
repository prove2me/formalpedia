-- Prove2me | Definitions.hex_be.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HoweDualityRealPlacesTrivialCharFockLiftSmallPai
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HoweDualityRealPlacesTrivialCharFockLiftSmallPai
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:25.619435+00:00
-- url     : https://prove2.me/theorems/be00c2fe-4e01-5b8e-9ff6-4cb94a50604a
-- title:
--   Howe Duality Real Places Trivial Char Fock Lift Small Pai
-- statement:
--   Definitions and structural lemmas for Howe Duality Real Places Trivial Char Fock Lift Small Pai, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HoweDualityRealPlacesTrivialCharFockLiftSmallPai.lean

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubGAlgDOne
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieDerivativePolynomialFockArchimedeanUnitaryStatement
import Definitions.hex_d7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFockStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix
noncomputable section
namespace GlobalTheory.HoweRealSmall
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
end GlobalTheory.HoweRealSmall
end


