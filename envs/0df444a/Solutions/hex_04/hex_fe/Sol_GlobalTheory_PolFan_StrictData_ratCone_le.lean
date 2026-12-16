-- Prove2me | solution 1 for GlobalTheory.PolFan.StrictData.ratCone_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:34:17.261733+00:00
-- url     : https://prove2.me/submissions/34e5c716-3aae-4353-b1dc-f947a978d548

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_ce.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonDenominatorStrictnessSmoothFan
import Definitions.hex_e7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFan
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCell
import Definitions.hex_22.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormFromFinsupp
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBounds
import Theorems.hex_45.hex_e1.Thm_GlobalTheory_PolFan_StrictData_mem_ratCone
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StrictData
variable {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O} {φ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
namespace GlobalTheory.PolFan.StrictData
theorem _root_.solution {m n : ℕ} {u : Fin m → LinearMap.BilinForm ℤ X} {v : Fin n → LinearMap.BilinForm ℤ X}
    (h : ∀ j, u j ∈ ratCone v) : ratCone u ≤ ratCone v := by
  intro β hβ
  obtain ⟨k, hk, hβ⟩ := mem_ratCone.1 hβ
  have hc : AddSubmonoid.closure (Set.range u) ≤ ratCone v :=
    AddSubmonoid.closure_le.2 (by rintro _ ⟨j, rfl⟩; exact h j)
  obtain ⟨k', hk', h'⟩ := mem_ratCone.1 (hc hβ)
  exact mem_ratCone.2 ⟨k' * k, Nat.mul_pos hk' hk, by rwa [mul_smul]⟩
end GlobalTheory.PolFan.StrictData
