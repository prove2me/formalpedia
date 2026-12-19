-- Prove2me | solution 1 for UpperTheory.V.Lit.Geo.qf_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:59:35.796218+00:00
-- url     : https://prove2.me/submissions/e1afcd3b-9323-49fd-9159-213583ec44ff

import Definitions.hex_9e.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_FNonneg
import Definitions.hex_82.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_NormEucSq
import Theorems.hex_29.hex_cc.Thm_UpperTheory_V_Lit_Geo_norm_euc_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Geo
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace UpperTheory.V.Lit.Geo
theorem _root_.solution (x : Fin a → Cinf E) : 0 ≤ qf x := norm_euc_sq x ▸ sq_nonneg _
end UpperTheory.V.Lit.Geo
