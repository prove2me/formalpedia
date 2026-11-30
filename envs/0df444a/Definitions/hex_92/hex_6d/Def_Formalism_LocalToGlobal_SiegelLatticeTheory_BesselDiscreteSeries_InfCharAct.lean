-- Prove2me | Definitions.hex_92.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharAct
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharAct
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T16:18:01.065251+00:00
-- url     : https://prove2.me/theorems/926dc530-4cd8-5be0-9e61-b46b14600372
-- title:
--   Inf Char Act
-- statement:
--   Definitions and structural lemmas for Inf Char Act, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/InfCharAct.lean

import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_0c.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace Formalism.MainNotions.BesselDiscreteSeries
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
def smAlg (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) :
    FreeAlgebra ℂ (Fin n × Fin n) →ₐ[ℂ] Module.End ℂ (smD ε σ) :=
  FreeAlgebra.lift ℂ fun p => smE ε σ p.1 p.2
end Formalism.MainNotions.BesselDiscreteSeries


