-- Prove2me | solution 1 for GlobalTheory.LatticeBetaCompare.beExists_of_betaExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:06:34.359132+00:00
-- url     : https://prove2.me/submissions/cb08beb5-8cb2-4977-998e-3ecd96d638cf

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ReflexNormIndexIdeal
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Theorems.hex_3d.hex_54.Thm_GlobalTheory_LatticeBetaCompare_reflexLe_of_basis
import Theorems.hex_28.hex_ad.Thm_GlobalTheory_LatticeBetaCompare_selfDual_of_inGenus
import Theorems.hex_4a.hex_14.Thm_GlobalTheory_LatticeBetaCompare_betaExists_iff
import Theorems.hex_9f.hex_35.Thm_GlobalTheory_LatticeBetaCompare_stdAt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeBetaCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.GenusLatCompare
open scoped nonZeroDivisors Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : Host E} (Dw : Datum H) {l : Level H} (c : Coeff l)
variable {Dw c}
variable (Dw c)
namespace GlobalTheory.LatticeBetaCompare
theorem _root_.solution (h : ∀ n, BetaExists (Dw := Dw) c n 1) : BeExists Dw c :=
  fun hB n Λ hΛ => (betaExists_iff Dw c n 1).1 (h n) (reflexLe_of_basis Dw c hB) Λ (selfDual_of_inGenus hΛ)
    (stdAt_one Λ)
end GlobalTheory.LatticeBetaCompare
