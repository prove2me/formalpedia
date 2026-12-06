-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib2.lemB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:39:21.319674+00:00
-- url     : https://prove2.me/submissions/cfebd7bb-2098-4f06-af5d-ba4cfa507a40

import Definitions.hex_c0.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_ExistsLiftOfLatticeAverage
import Definitions.hex_0b.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_Imports
import Definitions.hex_f0.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_FibreQuotientHolds
import Theorems.hex_6a.hex_f5.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_isLat_smul
import Theorems.hex_70.hex_54.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_lat_index_pos
import Theorems.hex_5a.hex_50.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_lat_smul_le
import Theorems.hex_91.hex_94.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_agree
import Theorems.hex_9a.hex_68.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_dec
import Theorems.hex_5e.hex_c3.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_exists_lift_of_lattice_average
import Theorems.hex_24.hex_f7.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_good_tr
import Theorems.hex_fb.hex_4f.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_ind
import Theorems.hex_0d.hex_0d.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_psi_tr
import Theorems.hex_95.hex_56.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_tr_OO
import Theorems.hex_a8.hex_ed.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_tr_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
theorem solution (hZ : CR Z) {ζ : (Sp k n → ℂ) →ₗ[ℂ] ℂ} (hg : Good Z ζ) {L : AddSubgroup (Matrix (Fin n) (Fin n) k)}
    (hL : IsLat Z L) {t : kˣ} (ht : nabs k t < 1)
    (h0 : ∀ h ∈ supportedIn (UU : Set (Sp k n)), ∀ f ∈ supportedIn (UU : Set (Sp k n)),
      (∀ p ∈ OO Z, f p = psi Z (L : Set (Matrix (Fin n) (Fin n) k)) h p) → ζ f = 0) :
    ∀ F ∈ supportedIn (UU : Set (Sp k n)), ζ F = 0 := by
  classical
  intro F hFm
  obtain ⟨j, S, hSZ, hF⟩ := dec hZ hL ht hFm
  have hM : IsLat Z (((t ^ j : kˣ) : k) • L) := isLat_smul hL (t ^ j)
  have hML : ((t ^ j : kˣ) : k) • L ≤ L := lat_smul_le hL ht j
  have hex : ∀ c, c ∈ S → ∃ g ∈ supportedIn (UU : Set (Sp k n)), ∀ p ∈ OO Z,
      g p = psi Z ((((t ^ j : kˣ) : k) • L : AddSubgroup _) : Set (Matrix (Fin n) (Fin n) k))
        (fun q => F (tr c q)) p := fun c _ => exists_lift_of_lattice_average hZ hM (tr_mem hFm c)
  choose! g hgm hge using hex
  have hz : ∀ c ∈ S, ζ (g c) = 0 := by
    intro c hc
    obtain ⟨fL, hfL, efL⟩ := exists_lift_of_lattice_average hZ hL (tr_mem hFm c)
    have e := ind hZ hg hL hM hML (tr_mem hFm c) hfL (hgm c hc) efL (hge c hc)
    rw [h0 _ (tr_mem hFm c) fL hfL efL] at e
    have hne : ((((t ^ j : kˣ) : k) • L).relIndex L : ℂ) ≠ 0 := by
      exact_mod_cast lat_index_pos hL hM hML
    exact ((mul_eq_zero.1 e.symm).resolve_left hne)
  let G : Sp k n → ℂ := ∑ c ∈ S, fun p => g c (tr (-c) p)
  have hGm : G ∈ supportedIn (UU : Set (Sp k n)) := Submodule.sum_mem _ fun c hc => tr_mem (hgm c hc) _
  have e1 : ζ F = ζ G := by
    refine agree hg.2 hFm hGm fun p hp => ?_
    rw [hF p hp]
    simp only [G, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcZ : -c ∈ Z := Z.neg_mem (hSZ c hc)
    rw [hge c hc _ (tr_OO hZ hcZ hp)]
    have := congrFun (psi_tr hZ ((((t ^ j : kˣ) : k) • L : AddSubgroup _) : Set (Matrix (Fin n) (Fin n) k))
      (fun q => F (tr c q)) hcZ) p
    rw [this]
    congr 2
    funext a
    rw [sub_neg_eq_add]
  rw [e1, map_sum]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [good_tr hg (Z.neg_mem (hSZ c hc)) (hgm c hc)]
  exact hz c hc
