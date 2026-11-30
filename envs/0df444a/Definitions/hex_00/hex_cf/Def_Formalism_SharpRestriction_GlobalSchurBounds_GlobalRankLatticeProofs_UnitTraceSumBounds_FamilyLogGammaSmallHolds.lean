-- Prove2me | Definitions.hex_00.hex_cf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FamilyLogGammaSmallHolds
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FamilyLogGammaSmallHolds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:28:39.316474+00:00
-- url     : https://prove2.me/theorems/00cf8164-3570-5acd-9562-067d1aeb0da2
-- title:
--   Family Log Gamma Small Holds
-- statement:
--   Definitions and structural lemmas for Family Log Gamma Small Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/FamilyLogGammaSmallHolds.lean

import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LocBasisPlace
import Definitions.hex_3c.hex_ab.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_KernelEntryData
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Definitions.hex_5d.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormOnePowerPrincipal_PowPrincipal
import Mathlib
import Definitions.hex_41.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemilocalBasis_IsPID
import Definitions.hex_b7.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalBasisAtPrime_Imports
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions.GL3Theta
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
end Formalism.MainNotions.GL3Theta
namespace Formalism.MainNotions.GL3Theta
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric NumberField
theorem embT_mem (D : D7) (τ : D.what₂.Tau) (x : D.host.E) : embT D τ x ∈ Qbar := by
  have hx : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
  have : IsAlgebraic ℚ ((embT D τ).toRatAlgHom x) := hx.algHom _
  exact (mem_algebraicClosure_iff).2 this
end Formalism.MainNotions.GL3Theta
namespace Formalism.MainNotions.GL3Theta
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric NumberField
end Formalism.MainNotions.GL3Theta
namespace Formalism.MainNotions.GL3Theta
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric NumberField
end Formalism.MainNotions.GL3Theta
namespace Formalism.MainNotions.GL3Theta
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric NumberField
instance instUltraCp (p : ℕ) [Fact p.Prime] : IsUltrametricDist ℂ_[p] :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (PadicComplex.isNonarchimedean p)
section Nu
variable {E : Type} [Field E] [NumberField E] {K : Type} [NormedField K] [IsUltrametricDist K] (ψ : E →+* K)
end Nu
noncomputable def psiT (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (τ : D.what₂.Tau) : D.host.E →+* ℂ_[p] :=
  lam.comp ((embT D τ).codRestrict Qbar (embT_mem D τ))
end Formalism.MainNotions.GL3Theta
namespace Formalism.MainNotions.GL3Theta
open Formalism.BasicNotions
end Formalism.MainNotions.GL3Theta
namespace Formalism.MainNotions.GL3Columns
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Classical
end Formalism.MainNotions.GL3Columns
namespace Formalism.MainNotions.GL3Theta
open Formalism.BasicNotions
end Formalism.MainNotions.GL3Theta
namespace Formalism.MainNotions.GL3Columns
open Formalism.BasicNotions
end Formalism.MainNotions.GL3Columns
namespace Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions
end Formalism.MainNotions.ShortIntervalPrimes


