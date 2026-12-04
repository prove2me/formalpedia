-- Prove2me | solution 1 for GlobalTheory.LevelTransport.wv_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:00:45.280273+00:00
-- url     : https://prove2.me/submissions/813fe698-7ff8-47b6-b678-784381d24030

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_d2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLevelPointTangentVectorTransportIff
import Theorems.hex_11.hex_5a.Thm_GlobalTheory_LevelTransport_toStkA_wv
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.LevelTransport
variable {X X' Z Z' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {R : Type} [CommRing R]
variable [IsLocalRing R]
namespace GlobalTheory.LevelTransport
theorem _root_.solution {w : LB.Iso L' (L.pull F)} (hw : w.IsGen) {x : Sp R ⟶ X'} {j k : L.ι} {j' k' : L'.ι}
    (hj : ⊤ ≤ (x ≫ F) ⁻¹ᵁ L.U j) (hk : ⊤ ≤ (x ≫ F) ⁻¹ᵁ L.U k) (hj' : ⊤ ≤ x ⁻¹ᵁ L'.U j') (hk' : ⊤ ≤ x ⁻¹ᵁ L'.U k') :
    wv w x j j' * valR x (L'.U j' ⊓ L'.U k') (L'.g j' k').val =
      valR (x ≫ F) (L.U j ⊓ L.U k) (L.g j k).val * wv w x k k' := by
  apply toStkA_injective
  have t : cpt R ∈ (⊤ : (Sp R).Opens) := trivial
  rw [map_mul, map_mul, toStkA_wv w hj hj', toStkA_wv w hk hk',
    toStkA_valR x (L'.U j' ⊓ L'.U k') _ (fun _ hz => ⟨hj' hz, hk' hz⟩),
    toStkA_valR (x ≫ F) (L.U j ⊓ L.U k) _ (fun _ hz => ⟨hj hz, hk hz⟩),
    (isGen_iff w).1 hw _ x (cpt R) j k j' k' (hj t) (hk t) (hj' t) (hk' t), ← Units.val_mul, ← Units.val_mul,
    mul_right_comm, inv_mul_cancel_right]
end GlobalTheory.LevelTransport
