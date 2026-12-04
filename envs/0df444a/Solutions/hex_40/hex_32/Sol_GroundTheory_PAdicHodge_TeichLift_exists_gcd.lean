-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_gcd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:44:15.054413+00:00
-- url     : https://prove2.me/submissions/085e9a6d-2bf5-4422-95cd-b451a99029fa

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Theorems.hex_d9.hex_f4.Thm_GroundTheory_PAdicHodge_TeichLift_exists_ann
import Theorems.hex_0a.hex_10.Thm_GroundTheory_PAdicHodge_TeichLift_gcdStep_spec
import Theorems.hex_d9.hex_23.Thm_GroundTheory_PAdicHodge_TeichLift_gcdStates_spec
import Theorems.hex_44.hex_a3.Thm_GroundTheory_PAdicHodge_TeichLift_tendsto_annHi
import Theorems.hex_d5.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_annHi_nonneg
import Theorems.hex_df.hex_41.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_dvd_of_forall
import Theorems.hex_0a.hex_0c.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_ofLists_part
import Theorems.hex_6c.hex_54.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_prod_eq_part_mul_shift
import Theorems.hex_1e.hex_f5.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_prod_ne_zero
import Theorems.hex_b7.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_normProd_dvd_iff
import Theorems.hex_86.hex_7e.Thm_GroundTheory_PAdicHodge_TeichLift_normProd_eq
import Theorems.hex_97.hex_4e.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x y : T.RobbaExt ρ0} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ (d x' y' : T.RobbaExt ρ0), d ≠ 0 ∧ x = d * x' ∧ y = d * y' ∧
      ∀ Q : T.Pt, ∀ hQ : T.ptRad Q.1 ≤ (ρ0 : ℝ) / 2,
        ¬ (T.ptEval Q.2 (hQ.trans (half_le_self ρ0.2.1.le)) x' = 0 ∧
          T.ptEval Q.2 (hQ.trans (half_le_self ρ0.2.1.le)) y' = 0) := by
  set S0 : T.GcdSt ρ0 := ⟨x, y, hx, hy⟩
  have hl : ∀ k, ∀ P ∈ T.gcdRemoved hRE S0 k, T.ptRad P.1 ≤ annHi ρ0 k := fun k P hP =>
    ((T.gcdStep_spec hRE k (T.gcdStates hRE S0 k)).2.2.1 P hP).2
  set D := InfProd.ofLists T ρ0 (T.gcdRemoved hRE S0) (annHi ρ0) annHi_nonneg tendsto_annHi hl
  have hpart : ∀ k, D.part k = T.normProd ρ0 ((List.range k).flatMap (T.gcdRemoved hRE S0)) :=
    fun k => InfProd.ofLists_part T _ _ _ _ _ k
  have hdx : ∀ k, D.part k ∣ x := fun k => by
    rw [hpart, normProd_dvd_iff]; exact ⟨_, (T.gcdStates_spec hRE S0 k).1⟩
  have hdy : ∀ k, D.part k ∣ y := fun k => by
    rw [hpart, normProd_dvd_iff]; exact ⟨_, (T.gcdStates_spec hRE S0 k).2⟩
  obtain ⟨x', hx'⟩ := D.dvd_of_forall hdx
  obtain ⟨y', hy'⟩ := D.dvd_of_forall hdy
  refine ⟨D.prod, x', y', D.prod_ne_zero, hx', hy', ?_⟩
  rintro Q hQ ⟨h1, h2⟩
  have hs0 := T.ptRad_pos' Q.2
  obtain ⟨k, hk1, hk2⟩ := exists_ann (ρ0 := ρ0) hs0 hQ
  set F := (List.range (k + 1)).flatMap (T.gcdRemoved hRE S0)
  have hQr : T.ptRad Q.1 ≤ ρ0 := hQ.trans (half_le_self ρ0.2.1.le)

  have key : ∀ (w w' W : T.RobbaExt ρ0), w = D.prod * w' → w = T.ptProd ρ0 F * W →
      T.ptEval Q.2 hQr w' = 0 → T.ptEval Q.2 hQr W = 0 := by
    intro w w' W hw hW hw'
    have e : T.ptProd ρ0 F * W = T.ptProd ρ0 F * (T.unitProd ρ0 F * (D.shift (k + 1)).prod * w') := by
      rw [← hW, hw, D.prod_eq_part_mul_shift (k + 1), hpart, normProd_eq]; ring
    have hW' := mul_left_cancel₀ (T.ptProd_ne_zero F) e
    rw [hW', map_mul, hw', mul_zero]
  have hX := key x x' _ hx' (T.gcdStates_spec hRE S0 (k + 1)).1 h1
  have hY := key y y' _ hy' (T.gcdStates_spec hRE S0 (k + 1)).2 h2
  exact (T.gcdStep_spec hRE k (T.gcdStates hRE S0 k)).2.2.2 Q ⟨hk1, hk2⟩ ⟨hX, hY⟩
end GroundTheory.PAdicHodge.TeichLift
