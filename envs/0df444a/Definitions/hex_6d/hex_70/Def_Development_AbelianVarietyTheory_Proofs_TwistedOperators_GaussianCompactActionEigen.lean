-- Prove2me | Definitions.hex_6d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianCompactActionEigen
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianCompactActionEigen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:32:32.849106+00:00
-- url     : https://prove2.me/theorems/6d703e13-3f0b-53c6-bc82-1fcea5cc4e92
-- title:
--   Gaussian Compact Action Eigen
-- statement:
--   Definitions and structural lemmas for Gaussian Compact Action Eigen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianCompactActionEigen.lean

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_db.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergLineDerivativeFiniteSpanStatement
import Definitions.hex_96.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryMovesHeisenbergDerivativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix
namespace GlobalTheory.FockVacStab
end GlobalTheory.FockVacStab


