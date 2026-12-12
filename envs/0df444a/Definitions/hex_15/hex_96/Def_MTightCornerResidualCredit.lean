-- Prove2me | Definitions.hex_15.hex_96.Def_MTightCornerResidualCredit
-- name    : MTightCornerResidualCredit
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:08:59.242119+00:00
-- url     : https://prove2.me/theorems/1596ca4e-c827-596c-8247-fe7825ba37a4
-- title:
--   Matroid prophet module Submission.TightCorner.ResidualCredit
-- statement:
--   Module `Submission.TightCorner.ResidualCredit` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ResidualCredit.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_be.hex_95.Def_MTightCornerDoubleRank
import Definitions.hex_ae.hex_93.Def_MOAIProbabilityMatroidProphetResidualDeterministic

namespace TightCorner
open OAI.MatroidProphet OAI.MatroidProphet.Pivots Set

variable {α : Type*} [Fintype α] [LinearOrder α]
variable (M : Matroid α) (hE : M.E = univ) (κ : ℕ) (D C T : ℕ → Set α) (h : ℕ)

/-- Extra labels, disjoint from the density sample, which must survive
all legal choices of the deleted layer witnesses. -/
def Refund (Y : Finset α) (O : Set α) (ε : Fin 2) (R : Finset α) : Prop :=
  Disjoint (R : Set α) (D h) ∧
  ∀ W : ParityWindow (activation h) ε → Set α,
    (∀ b, W b ⊆ nominalLayerSet M hE κ D C h (Y : Set α) ε b \ O) →
    (R : Set α) ⊆ nominalResidualSet M hE κ D C T h (Y : Set α) ε W

theorem safe_refund (Y : Finset α) (I O : Set α) (hI : I ⊆ D h) (ε : Fin 2) (R : Finset α)
    (hr : Refund M hE κ D C T h Y O ε R)
    (W : ParityWindow (activation h) ε → Set α)
    (hw : ∀ b, W b ⊆ nominalLayerSet M hE κ D C h (Y : Set α) ε b \ O) :
    safeLayerStatistic M hE κ D C T h (Y : Set α) I ε + R.card ≤
      κ * (∑ b, (W b).ncard) + (nominalResidualSet M hE κ D C T h (Y : Set α) ε W).ncard := by
  let U := (Y : Set α) ∩ I
  have he : safeLayerStatistic M hE κ D C T h U I ε = safeLayerStatistic M hE κ D C T h (Y : Set α) I ε := by
    unfold safeLayerStatistic
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    ext e
    simp only [safeLayerSet,nominalLayerSet,U,mem_sdiff,mem_inter_iff,mem_ofPred_eq]
    tauto
  have hd := safeStatistic_le_witness_residual M hE κ D C T h U I hI ε W
  rw [he] at hd
  let S := nominalResidualSet M hE κ D C T h U ε W
  have hdj : Disjoint S (R : Set α) := by
    apply Set.disjoint_left.mpr
    intro e he hr'
    have hh := nominalResidualSet_subset M hE κ D C T h U ε W he
    exact Set.disjoint_left.mp hr.1 hr' (hI hh.2)
  have hs : S ∪ (R : Set α) ⊆ nominalResidualSet M hE κ D C T h (Y : Set α) ε W := by
    refine union_subset ?_ (hr.2 W hw)
    intro e he
    obtain ⟨b, hb⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨b,⟨hb.1.1.1,hb.1.2⟩,hb.2⟩
  have hc := ncard_mono hs
  rw [Set.ncard_union_eq hdj,Set.ncard_coe_finset] at hc
  unfold S at hc
  omega

open Zen

theorem double_refund (hκ : 0 < κ) (Y : Finset α) (V O : Set α)
    (hO : D h ⊆ O) (hm : (misses M hE κ D C h Y V : Set α) ⊆ O) :
    Refund M hE κ (dd D) (cc C) (fun _ => ∅) (2*h+1) Y O 0 (misses M hE κ D C h Y V) := by
  classical
  constructor
  · rw [dd_odd]
    exact Set.disjoint_left.mpr fun _ he hd => (Finset.mem_filter.mp he).2.1 hd
  intro W hw e he
  obtain ⟨hy,_,b,hlo,hhi,hx,hn⟩ := Finset.mem_filter.mp he
  let a := activation (2*h+1)
  have ha : a = 2*activation h := act2 h
  let z : ParityWindow a 0 := ⟨⟨2*b,by rw [mem_Icc];omega⟩,by change 2*b%2=(0:ℤ);omega⟩
  refine mem_iUnion.mpr ⟨z,?_,?_⟩
  · simp only [nominalLayerSet,mem_ofPred_eq,z,double_nom M hE κ hκ D C,act2,
      show 2*b/2=b by omega,show (2*b-1)/2=b-1 by omega]
    exact ⟨hy,by omega,by omega,hx,fun h' => hn (M.mem_closure_of_mem (Or.inl h') (by simp [hE]))⟩
  let X := nominalPath M hE κ D C h
  have hs : W z ⊆ M.closure (X (b-1) ∪ V) := by
    intro x hm'
    obtain ⟨⟨hy',_,_,hx',_⟩,ho⟩ := hw z hm'
    change x ∈ nominalPath M hE κ (dd D) (cc C) (2*h+1) (2*b) at hx'
    rw [double_nom M hE κ hκ D C,show 2*b/2=b by omega] at hx'
    by_contra h'
    exact ho (hm (Finset.mem_filter.mpr ⟨hy',fun hd => ho (hO hd),b,hlo,hhi,hx',h'⟩))
  rw [no_comp,union_empty,double_nom M hE κ hκ D C,show (z.val.val-2)/2=b-1 by dsimp [z];omega]
  exact fun h' => hn (M.closure_subset_closure_of_subset_closure
    (Set.union_subset (Set.subset_union_left.trans (M.subset_closure _ (by simp [hE]))) hs) h')

end TightCorner


