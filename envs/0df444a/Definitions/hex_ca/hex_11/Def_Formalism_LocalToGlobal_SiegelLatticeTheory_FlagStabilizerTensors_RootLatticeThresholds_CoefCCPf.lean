-- Prove2me | Definitions.hex_ca.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefCCPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefCCPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T17:14:27.908604+00:00
-- url     : https://prove2.me/theorems/ca1103e4-a37d-55b1-a1dc-05d6bb66834b
-- title:
--   Coef CCPf
-- statement:
--   Definitions and structural lemmas for Coef CCPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CoefCCPf.lean

import Definitions.hex_76.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecay
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.L2.SG.Pf.CoefCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.L2.SG.Pf.CoefDecay
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
section congr
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end congr
end Formalism.L2.SG.Pf.CoefCC


