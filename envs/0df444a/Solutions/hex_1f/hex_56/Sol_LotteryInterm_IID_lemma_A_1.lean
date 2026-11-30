-- Prove2me | solution 1 for LotteryInterm.IID.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T03:13:30.26837+00:00
-- url     : https://prove2.me/submissions/db485741-780e-4be0-9a32-26b57de1e5ea

import Definitions.hex_4b.hex_83.Def_LotteryInterm_IID_Myerson
open LotteryInterm.IID MeasureTheory

theorem solution (D : ValueDist) (p : ℝ) (hp : 0 ≤ p) :
    (∀ v : ℝ, p ≤ v → D.lo ≤ v → (v : WithTop ℝ) < D.hi →
      0 < D.density v →
      shiftedVirtual D p (v - p) = virtualValue D v - p) ∧
    (∀ H : ℝ, D.hi = (H : WithTop ℝ) → p < H →
      shiftedVirtual D p (H - p) = virtualValue D H - p) := by
  constructor
  · intro v hpv _ hvh _
    have hne : ((v - p : ℝ) : WithTop ℝ) + (p : WithTop ℝ) ≠ D.hi := by
      rw [← WithTop.coe_add, sub_add_cancel]; exact ne_of_lt hvh
    have hne' : (v : WithTop ℝ) ≠ D.hi := ne_of_lt hvh
    unfold shiftedVirtual virtualValue
    rw [if_neg hne, if_neg hne', sub_add_cancel]
    have hlaw : shiftedLaw D p (Set.Ioi (v - p)) = D.law (Set.Ioi v) := by
      unfold shiftedLaw
      rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
      congr 1
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioi, lt_max_iff]
      constructor
      · rintro (h | h)
        · linarith
        · linarith
      · intro h; left; linarith
    rw [hlaw, survival]
    ring
  · intro H hH _
    unfold shiftedVirtual virtualValue
    rw [if_pos (by rw [← WithTop.coe_add, sub_add_cancel, hH]), if_pos hH.symm]
