-- Prove2me | Definitions.hex_89.hex_97.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeProp
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeProp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:08:05.766798+00:00
-- url     : https://prove2.me/theorems/89979850-3ce7-5ebc-a7db-b8aa34851ec3
-- title:
--   Be Prop
-- statement:
--   Definitions and structural lemmas for Be Prop, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/BeProp.lean

import Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBe
import Definitions.hex_28.hex_36.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSv
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open MvPowerSeries Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend Formalism.MainNotions.J
section Witt
variable {p : ℕ} [hp : Fact p.Prime]
def pairHom (p : ℕ) [Fact p.Prime] : WW p →+* ℂ_[p] × ℂ_[p] :=
  RingHom.prod (wToC p) ((wToC p).comp (Formalism.MainNotions.FormalGroupSystem.sigW p))
def gensP (p : ℕ) [Fact p.Prime] : Set (ℂ_[p] × ℂ_[p]) :=
  {x : ℂ_[p] × ℂ_[p] | ∃ ζ : ℂ_[p], ζ ^ (p ^ 2 - 1) = 1 ∧ x = (ζ, ζ ^ p)}
end Witt
section Be
variable {p : ℕ} [hp : Fact p.Prime]
end Be
end Formalism.L2.KerInert


