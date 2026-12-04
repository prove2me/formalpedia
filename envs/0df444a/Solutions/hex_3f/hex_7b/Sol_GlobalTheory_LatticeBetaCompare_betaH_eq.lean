-- Prove2me | solution 1 for GlobalTheory.LatticeBetaCompare.betaH_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:06:38.237665+00:00
-- url     : https://prove2.me/submissions/93da0d38-3dc8-432a-8e6d-b6eb035e8587

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ReflexNormIndexIdeal
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Theorems.hex_fd.hex_f5.Thm_GlobalTheory_LatticeBetaCompare_isBe_unique
import Theorems.hex_01.hex_7d.Thm_GlobalTheory_LatticeBetaCompare_isBeLat_betaH
import Theorems.hex_a9.hex_75.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ReflexNormIndexIdeal_be_spec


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
namespace GlobalTheory.LatticeBetaCompare
theorem _root_.solution (hK : ReflexLe Dw c) (Λ : Lat E n) :
    ∃ ζ : c.F, IsOfFinOrder ζ ∧ betaH (Dw := Dw) c (toGen Λ) = ζ * be hK Λ :=
  isBe_unique (latIdeal_ne_bot Λ) (be_spec hK Λ) (isBeLat_betaH Dw c Λ ⟨_, be_spec hK Λ⟩)
end GlobalTheory.LatticeBetaCompare
