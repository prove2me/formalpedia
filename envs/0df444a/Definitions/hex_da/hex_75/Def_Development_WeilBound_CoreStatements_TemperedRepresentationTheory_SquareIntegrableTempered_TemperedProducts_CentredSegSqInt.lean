-- Prove2me | Definitions.hex_da.hex_75.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_TemperedProducts_CentredSegSqInt
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_TemperedProducts_CentredSegSqInt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T05:06:17.20169+00:00
-- url     : https://prove2.me/theorems/da75c53a-38d6-5bcf-a280-738b0997aa07
-- title:
--   Centred Seg Sq Int
-- statement:
--   Definitions and structural lemmas for Centred Seg Sq Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/SquareIntegrableTempered/TemperedProducts/CentredSegSqInt.lean

import Mathlib
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL
namespace Zz
def CentredSegSqInt (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (Δ : Segment k) (y : IrrGL k), IsLSeg Δ y.rep → (∀ (t : kˣ) (c : ℂ), Zl.ScalarBy y t c → ‖c‖ = 1) →
    IsSqIntCoeff y.rep
end Zz
end


