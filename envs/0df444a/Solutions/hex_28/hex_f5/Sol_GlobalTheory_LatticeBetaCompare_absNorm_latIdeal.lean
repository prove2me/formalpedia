-- Prove2me | solution 1 for GlobalTheory.LatticeBetaCompare.absNorm_latIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:55:21.855334+00:00
-- url     : https://prove2.me/submissions/599e0d45-5408-4aaa-9f13-bc0a3a0f248b

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ReflexNormIndexIdeal
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Theorems.hex_3b.hex_aa.Thm_GlobalTheory_LatticeBetaCompare_detSet_eq
import Theorems.hex_6e.hex_eb.Thm_GlobalTheory_LatticeBetaCompare_span_inter
import Theorems.hex_f9.hex_92.Thm_GlobalTheory_LatticeBetaCompare_detSpan_inter
import Theorems.hex_a3.hex_25.Thm_GlobalTheory_TensorLat_exists_indexIdeal_span_det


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
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.LatticeBetaCompare
theorem _root_.solution (Λ : Lat E n) :
    Ideal.absNorm (latIdeal Λ) = Λ.inter.toAddSubgroup.relIndex Λ.L.toAddSubgroup := by
  obtain ⟨𝔫, -, hN, h⟩ := GlobalTheory.TensorLat.exists_indexIdeal_span_det (inf_le_right : Λ.inter ≤ Λ.L) Λ.fg (span_inter Λ)
  have := detSpan_inter Λ
  rw [detSpan, detSpan, detSet_eq, detSet_eq] at this
  rw [(h _).1 this, hN]
  rfl
end GlobalTheory.LatticeBetaCompare
