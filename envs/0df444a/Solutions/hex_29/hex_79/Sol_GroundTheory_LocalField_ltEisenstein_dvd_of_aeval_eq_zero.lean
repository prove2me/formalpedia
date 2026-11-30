-- Prove2me | solution 1 for GroundTheory.LocalField.ltEisenstein_dvd_of_aeval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:07:07.342133+00:00
-- url     : https://prove2.me/submissions/5d1bc9aa-e8eb-4ee2-8959-46e24725c4a7

import Mathlib
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_96.hex_ae.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_DescentPowerSubgroups
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_6f.hex_01.Thm_GroundTheory_LocalField_FormalGroup_isEisensteinAt_ltEisenstein
import Theorems.hex_42.hex_33.Thm_GroundTheory_LocalField_FormalGroup_ltEisenstein_monic
import Theorems.hex_39.hex_2f.Thm_GroundTheory_LocalField_irreducible_map_of_isEisensteinAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open scoped Topology
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]} (hπ : Irreducible π) (m : ℕ)
variable {L : Type*} [Field L] [Algebra K L]
include hπ
namespace GroundTheory.LocalField
theorem _root_.solution {x : L}
    (hx : Polynomial.aeval x ((ltEisenstein π m).map (algebraMap 𝒪[K] K)) = 0) {p : Polynomial 𝒪[K]}
    (hp : Polynomial.aeval x (p.map (algebraMap 𝒪[K] K)) = 0) : ltEisenstein π m ∣ p := by
  have hmon := (ltEisenstein_monic π m).1
  have hq := one_lt_card_residueField' K
  have hdeg : 0 < (ltEisenstein π m).natDegree := by
    rw [(ltEisenstein_monic π m).2]
    exact Nat.mul_pos (by omega) (pow_pos (by omega) m)
  have hirr := irreducible_map_of_isEisensteinAt (isEisensteinAt_ltEisenstein hπ m) hdeg
  have hint : IsIntegral K x := ⟨_, hmon.map _, hx⟩
  have hmin : minpoly K x = (ltEisenstein π m).map (algebraMap 𝒪[K] K) :=
    (minpoly.eq_of_irreducible_of_monic hirr hx (hmon.map _)).symm
  have hdvd : (ltEisenstein π m).map (algebraMap 𝒪[K] K) ∣ p.map (algebraMap 𝒪[K] K) :=
    hmin ▸ minpoly.dvd K x hp
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmon]
  apply Polynomial.map_injective (algebraMap 𝒪[K] K) (IsFractionRing.injective 𝒪[K] K)
  rw [Polynomial.map_modByMonic _ hmon, Polynomial.map_zero,
    Polynomial.modByMonic_eq_zero_iff_dvd (hmon.map _)]
  exact hdvd
end GroundTheory.LocalField
