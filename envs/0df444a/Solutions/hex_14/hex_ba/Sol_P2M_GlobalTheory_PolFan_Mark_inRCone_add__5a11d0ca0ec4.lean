-- Prove2me | solution 1 for P2M_GlobalTheory_PolFan_Mark_inRCone_add__5a11d0ca0ec4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:01:23.315693+00:00
-- url     : https://prove2.me/submissions/e3f2022d-761b-4d13-86b7-49de0bf56c8e

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_c5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimLeOfAddCellGenerators
import Definitions.hex_2b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfInFaceOfCellFormCMFieldStatement
import Definitions.hex_ad.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellLeastDimVanishesWhereFormVanishesDiagonalStatement
import Definitions.hex_38.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvFunEvalZAddOfLinearOnRealConeStatement
import Definitions.hex_2d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSummandsOfEvalZAdditiveCellStatement
import Definitions.hex_f7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRankLeOfInRealConePolyhedralCellStatement
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanMarkedFormUniqueInCell
import Theorems.hex_bc.hex_34.Thm_P2M_GlobalTheory_PolFan_Mark_toReal_add__4196b2be35b0
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.Mark
variable {X : Type} [AddCommGroup X]
namespace GlobalTheory.PolFan.Mark
theorem _root_.solution {m : ℕ} {v : Fin m → LinearMap.BilinForm ℤ X} {β x : LinearMap.BilinForm ℤ X}
    (hβ : InRCone v β) (hx : InRCone v x) : InRCone v (β + x) := by
  obtain ⟨c, hc, e⟩ := hβ
  obtain ⟨d, hd, f⟩ := hx
  exact ⟨c + d, fun i => add_nonneg (hc i) (hd i), by
    rw [toReal_add', e, f, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_smul]⟩
end GlobalTheory.PolFan.Mark
