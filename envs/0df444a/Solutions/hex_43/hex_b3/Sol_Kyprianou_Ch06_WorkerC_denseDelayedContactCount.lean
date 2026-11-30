-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.denseDelayedContactCount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:26:04.243158+00:00
-- url     : https://prove2.me/submissions/76933243-aed4-4020-ad4d-a117880b413a

import Theorems.hex_4b.hex_9e.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactsFromDenseDelays
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
import Mathlib.Data.Fintype.Card
open Set Function
open scoped NNReal
set_option autoImplicit false

/-- Distinct attained delayed contacts recover the locally finite contact count
from a countable dense family of positive delays. -/
theorem solution (C : Set NNReal) (d : Nat → NNReal)
    (hd : Dense (range d)) (hpos : ∀ j, 0 < d j)
    (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (T : NNReal) (k : Nat) :
    let R : Nat → WithTop NNReal := fun j =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ C})
    (∀ j, R j ≠ ⊤ → (R j).untopD 0 ∈ C ∧ d j ≤ (R j).untopD 0) →
    (k ≤ (C ∩ Ioc 0 T).ncard ↔ ∃ z : Fin k → Nat,
      Injective (fun i => R (z i)) ∧ ∀ i, R (z i) ≤ (T : WithTop NNReal)) := by
  classical
  dsimp only
  let R : Nat → WithTop NNReal := fun j =>
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ C})
  intro hAtt
  constructor
  · intro hk
    have hsample (i : Fin k) : ∃ j : Nat,
        ∃ u : NNReal, R j = (u : WithTop NNReal) ∧ u ≤ T ∧
          (C ∩ Ioc 0 u).ncard = i.val+1 := by
      let A : WithTop NNReal := sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | i.val+1 ≤ (C ∩ Ioc 0 t).ncard})
      have hle : A ≤ (T : WithTop NNReal) := sInf_le ⟨T,(Nat.succ_le_of_lt i.isLt).trans hk, rfl⟩
      have hf : A ≠ ⊤ := ne_of_lt (hle.trans_lt (WithTop.coe_lt_top T))
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hf
      have huT : u ≤ T := WithTop.coe_le_coe.mp (hu.trans_le hle)
      obtain ⟨hup,huC,hcard,_⟩ :=
        Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained C hfin
          (i.val+1) (Nat.succ_pos _) u hu.symm
      obtain ⟨a,⟨j,rfl⟩,_,_,he⟩ :=
        Kyprianou.Ch06.WorkerC.locallyFiniteContactsFromDenseDelays C (range d)
          hd hfin u hup huC
      exact ⟨j,u,he,huT,hcard⟩
    choose z u hu huT hc using hsample
    refine ⟨z,?_,fun i => (hu i).trans_le (WithTop.coe_le_coe.mpr (huT i))⟩
    intro i j hij
    change R (z i) = R (z j) at hij
    rw [hu i,hu j] at hij
    have huv := WithTop.coe_injective hij
    apply Fin.ext
    have he := hc i
    rw [huv,hc j] at he
    omega
  · rintro ⟨z,hz,hT⟩
    have hfinite (i : Fin k) : R (z i) ≠ ⊤ :=
      ne_of_lt ((hT i).trans_lt (WithTop.coe_lt_top T))
    have hcoe (i : Fin k) : (((R (z i)).untopD 0 : NNReal) : WithTop NNReal) = R (z i) := by
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (hfinite i)
      rw [← hu,WithTop.untopD_coe]
    let f : Fin k → {v : NNReal // v ∈ C ∩ Ioc 0 T} := fun i =>
      ⟨(R (z i)).untopD 0,(hAtt _ (hfinite i)).1,
        (hpos _).trans_le (hAtt _ (hfinite i)).2,
        WithTop.coe_le_coe.mp ((hcoe i).trans_le (hT i))⟩
    have hf : Injective f := by
      intro i j hij
      apply hz
      change R (z i) = R (z j)
      rw [← hcoe i,← hcoe j]
      exact congrArg (fun v : NNReal => (v : WithTop NNReal)) (congrArg Subtype.val hij)
    letI : Fintype {v : NNReal // v ∈ C ∩ Ioc 0 T} := (hfin T).fintype
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card] at hcard
    exact hcard
