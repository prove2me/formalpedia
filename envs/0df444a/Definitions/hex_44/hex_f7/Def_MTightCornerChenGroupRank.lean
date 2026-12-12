-- Prove2me | Definitions.hex_44.hex_f7.Def_MTightCornerChenGroupRank
-- name    : MTightCornerChenGroupRank
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:19:10.686932+00:00
-- url     : https://prove2.me/theorems/44f77791-6de1-5a0b-b59a-dcdce98e533b
-- title:
--   Matroid prophet module Submission.TightCorner.ChenGroupRank
-- statement:
--   Module `Submission.TightCorner.ChenGroupRank` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenGroupRank.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_89.hex_31.Def_MTightCornerChenListedResource
import Definitions.hex_94.hex_85.Def_MTightCornerChenFocalTail
import Definitions.hex_05.hex_f1.Def_MTightCornerChenMaskLaw
import Definitions.hex_06.hex_21.Def_MTightCornerChenRankPayoff
import Definitions.hex_9b.hex_c0.Def_MTightCornerChenResidualExcessM
import Definitions.hex_ba.hex_23.Def_MOAIProbabilityMatroidProphetWeightedPayoff

namespace TightCorner.ChenPolicy
open Finset OAI.MatroidProphet OAI.MatroidProphet.Pivots OAI.MatroidProphet.MainAlgorithm

private def groupDrawTop {n : ℕ} (H : Fin n → Fin 8 → Bool)
    (s : (Fin n → Fin 18 → Bool) × Bool) : ChenDCTop n :=
  (fun e => (false, (H e, s.1 e)), (fun _ => false, (fun _ => false, s.2)))

noncomputable def observedMask {n : ℕ} (H : Fin n → Fin 8 → Bool) : Finset (Fin n) :=
  localMask (fun _ b => recordBitCode b < 33) H

private theorem groupDraw_masks {n : ℕ} (H : Fin n → Fin 8 → Bool) (x : ChenGroupDraw n) :
    masks ((recordDCLayoutEquiv n).symm (x.1, groupDrawTop H x.2)) =
    ⟨observedMask H,
      localMask (fun _ b => recordBitCode b < 131) (fun i => (x.1 i).1),
      localMask (fun _ b => recordBitCode b < 1080) (fun i => (x.1 i).2) \
        localMask (fun _ b => recordBitCode b < 131) (fun i => (x.1 i).1),
      localMask (fun _ b => recordBitCode b < 1080) x.2.1 \
        localMask (fun _ b => recordBitCode b < 131) (fun i => (x.1 i).1), x.2.2⟩ := by
  classical
  have hH : recordHMask ((recordDCLayoutEquiv n).symm (x.1, groupDrawTop H x.2)) = observedMask H := by
    unfold recordHMask observedMask localMask
    exact filter_eq_of_iff Finset.univ _ _ _ _ (fun _ => Iff.rfl)
  have hD : recordDMask ((recordDCLayoutEquiv n).symm (x.1, groupDrawTop H x.2)) =
      localMask (fun _ b => recordBitCode b < 131) (fun i => (x.1 i).1) := by
    unfold recordDMask localMask
    exact filter_eq_of_iff Finset.univ _ _ _ _ (fun _ => Iff.rfl)
  have hC : liveC ((recordDCLayoutEquiv n).symm (x.1, groupDrawTop H x.2)) =
      localMask (fun _ b => recordBitCode b < 1080) (fun i => (x.1 i).2) := by
    unfold liveC localMask
    exact filter_eq_of_iff Finset.univ _ _ _ _ (fun _ => Iff.rfl)
  have hT : liveT ((recordDCLayoutEquiv n).symm (x.1, groupDrawTop H x.2)) =
      localMask (fun _ b => recordBitCode b < 1080) x.2.1 := by
    unfold liveT localMask
    exact filter_eq_of_iff Finset.univ _ _ _ _ (fun _ => Iff.rfl)
  simp only [masks, hH, hD, hC, hT]
  rfl

private theorem groupLabel_inj {n : ℕ} (U : Finset (Fin n)) : Function.Injective (groupLabel U) :=
  fun _ _ h => U.equivFin.symm.injective (Subtype.ext h)

private theorem focal_card {n : ℕ} {U Y : Finset (Fin n)} (h : Y ⊆ U) :
    (univ.filter (fun i => groupLabel U i ∈ Y)).card = Y.card := by
  classical
  let R := univ.filter (fun i => groupLabel U i ∈ Y)
  have hmap : R.image (groupLabel U) = Y := by
    ext e
    constructor
    · intro he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2
    · intro he
      obtain ⟨i, rfl⟩ := exists_groupLabel U (h he)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  exact (Finset.card_image_of_injective R (groupLabel_inj U)).symm.trans (congrArg Finset.card hmap)

theorem mask_inter_mean {n : ℕ} (q : ℝ) (U : Finset (Fin n)) :
    bitsExpectation (fun _ : Fin n => q) univ (fun D => ((D ∩ U).card : ℝ)) = q * U.card := by
  simp only [Finset.inter_comm _ U]
  rw [bitsExpectation_card_inter _ _ _ (subset_univ _)]
  simp [nsmul_eq_mul, mul_comm]

/-- With density labels suppressed the expected number of guards is reduced
by an exact factor `1 - rho`, for any fixed own or higher set. -/
theorem guard_inter_mean {n : ℕ} (U : Finset (Fin n)) :
    bitsExpectation (fun _ : Fin n => (rho : ℝ)) univ (fun D =>
      bitsExpectation (fun _ : Fin n => (tau : ℝ)) univ (fun C => (((C \ D) ∩ U).card : ℝ))) =
      (1 - (rho : ℝ)) * (tau : ℝ) * U.card := by
  have h (D C : Finset (Fin n)) : (C \ D) ∩ U = C ∩ (U \ D) := by
    ext e
    simp only [mem_inter, mem_sdiff]
    tauto
  have hd (D : Finset (Fin n)) : ((U \ D).card : ℝ) = U.card - ((D ∩ U).card : ℝ) := by
    rw [inter_comm D, eq_sub_iff_add_eq]
    exact_mod_cast card_sdiff_add_card_inter U D
  simp only [h, mask_inter_mean, hd, bitsExpectation_mul_left, bitsExpectation_sub, bitsExpectation_const]
  ring

set_option maxHeartbeats 1400000

private theorem miss_lower (y u z e : ℝ)
    (hr : (rho : ℝ) * y ≤ (K : ℝ) * ((1 - (rho : ℝ)) * (tau : ℝ) * u) +
      (mGen : ℝ) * ((rho : ℝ) * u / kappa) + e + (9/8) * z)
    (ht : e ≤ ((alpha : ℝ) * u + ((bY : ℝ) + toll) * y + 1) / (d : ℝ)) :
    (gamma : ℝ) * y - ((epsilon : ℝ) + (K : ℝ) * (1 - (rho : ℝ)) * (tau : ℝ) / 4) * u - (a0 : ℝ) ≤ (9/32) * z := by
  rw [gamma, epsilon_eq, a0]
  push_cast
  simp only [div_eq_mul_inv] at hr ht ⊢
  linear_combination hr / 4 + ht / 4

/-- Chen (22) for a given true group, before conditioning on being listed.
The frozen family changes with the outside coordinates, but its bound does not. -/
theorem chen_group_nominal_mean {n : ℕ} (nonempty : Nonempty (Fin n))
    (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (H : Fin n → Fin 8 → Bool) (w : Fin n → Option ℤ) (i : ℤ) (Y : Finset (Fin n))
    (hY : Y ⊆ trueGroup M ⟨observedMask H, ∅, ∅, ∅, false⟩ w i) (hI : ∀ x ∈ Y,
      x ∉ Flood.pool M hE kappa (trueGroup M ⟨observedMask H, ∅, ∅, ∅, false⟩ w i)) :
    let ED := bitsExpectation (fun _ : Fin n => (rho : ℝ)) Finset.univ
    let ET := bitsExpectation (fun _ : Fin n => (tau : ℝ)) Finset.univ
    let U := trueGroup M ⟨observedMask H, ∅, ∅, ∅, false⟩ w i
    (gamma : ℝ) * Y.card - ((epsilon : ℝ) + (K : ℝ) * (1 - (rho : ℝ)) * (tau : ℝ) / 4) * U.card - (a0 : ℝ) ≤
      (9/32) * ED (fun D => ET (fun C => (proxyMiss M hE ⟨observedMask H,D,C \ D,∅,false⟩ w i Y))) := by
  classical
  intro ED ET U
  obtain ⟨fallback⟩ := nonempty
  let d₀ : MainMasks n := ⟨observedMask H, ∅, ∅, ∅, false⟩
  let md := fun x : ChenGroupDraw n => masks ((recordDCLayoutEquiv n).symm (x.1, groupDrawTop H x.2))
  let cnt := fun x => (((md x).D ∩ Y).card : ℝ)
  let guard := fun x => (((md x).C ∩ U).card : ℝ)
  let z := fun x => (proxyMiss M hE (md x) w i Y)
  let draw := fun x => (((md x).D ∩ U).card : ℝ)
  let b₀ : Fin U.card → ChenDCSeed := fun _ => (fun _ => false, fun _ => false)
  let E (s : (Fin n → Fin 18 → Bool) × Bool) (o : {e // e ∉ U} → ChenDCSeed)
      (b : Fin U.card → ChenDCSeed) :=
    let base := masks (chenFocalSeed (groupDrawTop H s) U o b₀)
    let r := focalReference M base w i
    let j := focalIndex M base w i
    let F := fun k : ℤ => guardedPath M hE kappa (groupMask M r w r.D) (groupMask M r w r.C) j (k/2)
    let L := fun _ : ParityWindow (activation (2*j+1)) 0 => (∅ : Set (Fin n))
    softErr (chenFixedRoleFamily M F L (groupLabel U)
      (univ.filter (fun a => groupLabel U a ∈ Y))) b
  let err := fun x : ChenGroupDraw n => E x.2 (focalCoordinates U x.1).2 (focalCoordinates U x.1).1
  have each (s : (Fin n → Fin 18 → Bool) × Bool) (o : {e // e ∉ U} → ChenDCSeed) :
      uniformAverage (E s o) ≤ ((alpha : ℝ) * U.card + ((bY : ℝ) + toll) * Y.card + 1) / (d : ℝ) := by
    dsimp only [E]
    generalize hbase : masks (chenFocalSeed (groupDrawTop H s) U o b₀) = base
    rw [← focal_card hY]
    exact chen_fixed_family_mean M hE fallback _ _ (groupLabel U) (groupLabel_inj U)
      (Finset.univ.filter (fun a => groupLabel U a ∈ Y))
  have htail : uniformAverage err ≤ ((alpha : ℝ) * U.card + ((bY : ℝ) + toll) * Y.card + 1) / (d : ℝ) := by
    let rhs := ((alpha : ℝ) * U.card + ((bY : ℝ) + toll) * Y.card + 1) / (d : ℝ)
    have h := uniformAverage_adaptive_focal_bound (fun _ : (Fin n → Fin 18 → Bool) × Bool => U)
      (fun x s => E s (focalCoordinates U x).2 (focalCoordinates U x).1) (fun _ => rhs) (by
        intro s o
        simp only [Equiv.apply_symm_apply]
        exact each s o)
    rwa [uniformAverage_const] at h
  have hresource (x : ChenGroupDraw n) : cnt x ≤ (K : ℝ) * guard x +
      (mGen : ℝ) * (draw x / kappa) + err x + (9/8) * z x := by
    let b := (focalCoordinates U x.1).1
    let o := (focalCoordinates U x.1).2
    have hb : masks (chenFocalSeed (groupDrawTop H x.2) U o b) = md x := by
      change masks ((recordDCLayoutEquiv n).symm ((focalCoordinates U).symm (b,o), _)) = _
      rw [show (b,o) = focalCoordinates U x.1 from rfl, Equiv.symm_apply_apply]
    have hb₀ : masks (chenFocalSeed (groupDrawTop H x.2) U o b₀) =
        md ((focalCoordinates U).symm (b₀,o), x.2) := rfl
    have hbase : trueGroup M (masks (chenFocalSeed (groupDrawTop H x.2) U o b₀)) w i = U := by
      rw [hb₀, show md ((focalCoordinates U).symm (b₀,o), x.2) = _ from
        groupDraw_masks H ((focalCoordinates U).symm (b₀,o), x.2)]
      rfl
    have h := chen_listed_resource M hE w i (groupDrawTop H x.2) U Y hY o b b₀ hbase hI
    dsimp only at h
    rw [hb] at h
    exact h
  have hmean (f : MainMasks n → ℝ) : uniformAverage (fun x => f (md x)) =
      ED (fun D => ET (fun C => ET (fun T => fairParityExpectation (fun p => f ⟨observedMask H,D,C \ D,T \ D,p⟩)))) := by
    simp only [md, groupDraw_masks]
    exact record_group_draw_average (fun D C T p => f ⟨observedMask H,D,C \ D,T \ D,p⟩)
  have hd (S : Finset (Fin n)) : uniformAverage (fun x => (((md x).D ∩ S).card : ℝ)) = (rho : ℝ) * S.card := by
    rw [hmean (fun m => ((m.D ∩ S).card : ℝ))]
    simp only [ED,ET,fairParityExpectation,add_self_div_two,bitsExpectation_const,mask_inter_mean]
  have hg : uniformAverage guard = (1 - (rho : ℝ)) * (tau : ℝ) * U.card := by
    unfold guard
    rw [hmean (fun m => ((m.C ∩ U).card : ℝ))]
    simp only [ED,ET,fairParityExpectation,add_self_div_two,bitsExpectation_const,guard_inter_mean]
  have hz : uniformAverage z = ED (fun D => ET (fun C => (proxyMiss M hE ⟨observedMask H,D,C \ D,∅,false⟩ w i Y))) := by
    unfold z
    rw [hmean (fun m => (proxyMiss M hE m w i Y))]
    have hz' (D C T : Finset (Fin n)) (p : Bool) :
        proxyMiss M hE ⟨observedMask H,D,C \ D,T \ D,p⟩ w i Y =
        proxyMiss M hE ⟨observedMask H,D,C \ D,∅,false⟩ w i Y := rfl
    simp only [ET,hz',fairParityExpectation,add_self_div_two,bitsExpectation_const]
  have hh := uniformAverage_mono hresource
  simp only [uniformAverage_add,uniformAverage_mul_left,uniformAverage_div_const,hg,
    show uniformAverage draw = _ from hd U,show uniformAverage cnt = _ from hd Y] at hh
  exact (miss_lower _ _ _ _ hh htail).trans_eq (congrArg (fun x : ℝ => 9/32 * x) hz)

end TightCorner.ChenPolicy


