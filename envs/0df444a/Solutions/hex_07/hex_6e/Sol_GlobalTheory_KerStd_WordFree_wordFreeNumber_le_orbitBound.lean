-- Prove2me | solution 1 for GlobalTheory.KerStd.WordFree.wordFreeNumber_le_orbitBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:04:22.3996+00:00
-- url     : https://prove2.me/submissions/eb1ba68f-e00e-4a68-80de-3451ef88d3dc

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordFreeNumberLeOrbitBound
import Theorems.hex_3d.hex_3f.Thm_GlobalTheory_KerStd_WordFree_sum_topsOn
import Theorems.hex_f6.hex_8b.Thm_GlobalTheory_KerStd_WordFree_excl_of_top
import Theorems.hex_5a.hex_3b.Thm_GlobalTheory_KerStd_WordFree_natSub_cast
import Theorems.hex_83.hex_c8.Thm_GlobalTheory_KerStd_WordFree_loss_le
import Theorems.hex_e9.hex_cb.Thm_GlobalTheory_KerStd_WordFree_N_mono
import Theorems.hex_04.hex_84.Thm_Formalism_BasicNotions_positionPlace_conjugate_partner
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_1a.Thm_PI_OrbBoundFW_mem_top_orbit_set_iff
import Theorems.hex_26.hex_8c.Thm_PI_OrbBoundFW_orbit_local_capacity_eq
import Theorems.hex_14.hex_be.Thm_PI_OrbBoundFW_orbit_map_add_natCast
import Theorems.hex_12.hex_80.Thm_PI_OrbBoundFW_summable_truncated_geometric
import Theorems.hex_ee.hex_3a.Thm_PI_OrbBoundFW_tsum_le_tsum_of_nonneg_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.InvariantFactorPaths.G7 (lgN)
open Formalism.MainNotions.OrbitPlaces (Pl orbMap orbLoc Ent Shape OrbOK)
open PI.OrbBoundFW
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.WordFree
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.KerStd.WordFree
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (E : OrbitPlaces.Ent D), OrbitPlaces.Shape D L X E → (∀ u, ∀ i < D.R.m, ∀ t ∈ D.host.TT, E.row u i (false, t) 0 - E.row u i (false, t) 1 ≤ 2 * L.sc.a) → 5 ≤ K.dl1 → 4 ≤ K.dl2 → ∀ (p : ℕ) [Fact p.Prime] (h : OrbitPlaces.OrbOK D p), IsResidueClassZero D p → hP D p ≠ 0 → (p : ℝ) ≤ L.sc.X'' D.R.n → ∀ u, ∀ i < D.R.m, ∀ t0 ∈ reps X p, ∀ Th, g0 X K (aL L) (bL L) p (i + 1) t0 ≤ gainA (OrbitPlaces.orbLoc E p h u i (false, t0) Th) := by
  intro D L X K E hS hα hK1 hK2 p _ h hc _ hpX u i hi t0 ht0 Th
  have hp1n : 1 < p := lt_of_lt_of_le (by norm_num) h.five
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1n
  have ha : 1 < L.sc.a := hS.xa.2
  have hTT := mem_top_orbit_set_iff E p h u i (false, t0) Th
  have halTop : ∀ s ∈ (orbLoc E p h u i (false, t0) Th).TT,
      (alLoc (orbLoc E p h u i (false, t0) Th) s : ℝ) =
        E.row u i (false, (orbMap D p (false, t0) s).2) 0 - E.row u i (false, (orbMap D p (false, t0) s).2) 1 := by
    intro s hs
    have hom : orbMap D p (false, t0) s = (false, (orbMap D p (false, t0) s).2) :=
      Prod.ext ((hTT s).1 hs).1 rfl
    unfold alLoc
    rw [if_pos hs, natSub_cast, ← hom]
    rfl
  have hcard : (Nv X p t0 : ℝ) = ((orbLoc E p h u i (false, t0) Th).TT.card : ℝ) := by
    have := sum_topsOn X hc ht0 _ hTT (fun _ => 1)
    unfold Nv
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    push_cast
    exact this
  have hN1 : D.R.N (i + 1) ≤ D.R.N D.R.m := N_mono D hi
  have hN01 : D.R.N i < D.R.N (i + 1) := product_zeroth_first_parts.N_pred_lt D.R (i + 1) (Nat.le_add_left 1 i)
  have hloss := loss_le (orbLoc E p h u i (false, t0) Th) (a := L.sc.a) (M := Nm D) ha
    (hpX.trans hS.xa.1)
    (show ((D.R.N i : ℕ) : ℝ) ≤ ((D.R.N D.R.m : ℕ) : ℝ) by exact_mod_cast hN01.le.trans hN1)
    (show ((D.R.N (i + 1) : ℕ) : ℝ) ≤ ((D.R.N D.R.m : ℕ) : ℝ) by exact_mod_cast hN1)
    (show (1 : ℝ) ≤ ((D.R.N D.R.m : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ D.R.N D.R.m))
    hK1 hK2 hp1n
    (fun s => by
      by_cases hs : s ∈ (orbLoc E p h u i (false, t0) Th).TT
      · rw [halTop s hs]
        exact hα u i hi _ ((hTT s).1 hs).2
      · unfold alLoc
        rw [if_neg hs]
        push_cast
        linarith)
    (fun s => hS.sizeA u i hi (orbMap D p (false, t0) s))
  unfold g0 gainA
  refine sub_le_sub ?_ ?_
  swap
  · unfold dl
    rw [hcard]
    exact hloss
  rw [sum_topsOn X hc ht0 _ hTT]
  refine Finset.sum_le_sum fun s hs => ?_
  have hs' : IsTopPl D (orbMap D p (false, t0) s) := (hTT s).1 hs
  have hrow := halTop s hs
  set t := (orbMap D p (false, t0) s).2 with ht
  have hom : orbMap D p (false, t0) s = (false, t) := Prod.ext hs'.1 rfl
  have htT : t ∈ D.host.TT := hs'.2
  have hpart : ∀ e : ℕ, orbMap D p (false, t0) (s + (e : ZMod (nP D p))) = partner D p t e := by
    intro e; rw [orbit_map_add_natCast, hom, positionPlace_conjugate_partner]
  have hl : ((orbLoc E p h u i (false, t0) Th).l : ℝ) = (p : ℝ) := rfl
  apply tsum_le_tsum_of_nonneg_le
  · intro e
    split_ifs
    · exact le_max_left _ _
    · exact le_refl 0
  · intro e
    by_cases he : Odd e ∧ ¬ Excl D p t e
    · have hne : ¬ (e < (orbLoc E p h u i (false, t0) Th).d ∧
          s + (e : ZMod (nP D p)) ∈ (orbLoc E p h u i (false, t0) Th).TT) := by
        rintro ⟨h1, h2⟩
        have hT0 := (hTT _).1 h2
        have hT : IsTopPl D (partner D p t e) := by rw [← hpart e]; exact hT0
        exact he.2 (excl_of_top t he.1 h1 hT)
      rw [if_pos he, if_pos ⟨he.1, hne⟩, max_comm]
      refine max_le_max ?_ le_rfl
      have hal := hS.alG u i hi t htT
      have hcap := hS.capG u i hi (orbMap D p (false, t0) (s + (e : ZMod (nP D p))))
      rw [← orbit_local_capacity_eq E p h u i (false, t0) Th, hpart] at hcap
      have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by linarith) e
      rw [hl, hrow]
      unfold capU
      exact sub_le_sub (div_le_div_of_nonneg_right hal hpe.le) hcap
    · rw [if_neg he]
      split_ifs
      · exact le_max_right _ _
      · exact le_refl 0
  · exact summable_truncated_geometric _ _ (by rw [hl]; exact hp1) _ (fun e => Nat.cast_nonneg _) _
end GlobalTheory.KerStd.WordFree
