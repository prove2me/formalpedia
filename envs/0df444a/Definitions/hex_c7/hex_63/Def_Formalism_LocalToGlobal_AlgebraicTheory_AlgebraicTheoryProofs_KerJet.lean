-- Prove2me | Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
-- name    : Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T18:08:54.680598+00:00
-- url     : https://prove2.me/theorems/c763712a-e707-58b4-9564-baad23ddae45
-- title:
--   Ker Jet
-- statement:
--   Definitions and structural lemmas for Ker Jet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/KerJet.lean

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_fc.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_IteratedDerivLine
import Theorems.hex_c1.hex_30.Thm_Formalism_L2_Th1_H_cntVec_apply
import Theorems.hex_c9.hex_ca.Thm_Formalism_L2_Th1_H_taylorMv_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (taylorMv cntVec cntVec_apply taylorMv_coeff)
open Formalism.L2.Ker (DVar VCx coordX derivAt0)
open Formalism.DworkPowerSeriesWeights (mfact)
namespace KerJet
variable {n : Type} [Fintype n] [DecidableEq n]
end KerJet
open KerJet
end Formalism.L2.AlgTh


