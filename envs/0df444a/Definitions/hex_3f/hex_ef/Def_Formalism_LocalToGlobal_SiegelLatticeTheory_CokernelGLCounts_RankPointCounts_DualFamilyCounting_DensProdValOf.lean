-- Prove2me | Definitions.hex_3f.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensProdValOf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensProdValOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:45:34.905366+00:00
-- url     : https://prove2.me/theorems/3fef3b48-ce0b-54ee-98c4-d68b10abaa51
-- title:
--   Dens Prod Val Of
-- statement:
--   Definitions and structural lemmas for Dens Prod Val Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DensProdValOf.lean

import Mathlib
import Definitions.hex_a6.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensCut
import Definitions.hex_27.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResidueFieldCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
noncomputable section
namespace Formalism.L2.SG.Pf.Cnt
open Formalism.HermitianLattices.Ext.L3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def EtaLocD : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (p : PlF D),
    (if ∀ x : (D.s.atP p).Ep, x ≠ 0 → IsUnit x then (-1 : ℝ) else 1) = etaF D.host.E D.host.F p.asIdeal
end Formalism.L2.SG.Pf.Cnt


