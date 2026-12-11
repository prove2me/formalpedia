-- Prove2me | solution 1 for SpecialFunctionMonotonicity.hankel_2x2_cauchy_schwarz_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:02:21.51851+00:00
-- url     : https://prove2.me/submissions/1ff4c541-692a-4602-8c03-23236a328dd4

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Theorems.hex_d5.hex_0c.Thm_SpecialFunctionMonotonicity_sq_nonneg

open SpecialFunctionMonotonicity

theorem solution
    (pts : List (Int × Int × Int))
    (hw : ∀ t ∈ pts, 0 ≤ t.1) :
    (sumWAB pts) ^ 2 ≤ sumWAA pts * sumWBB pts := by
  induction pts with
  | nil => simp [sumWAA, sumWBB, sumWAB]
  | cons hd tl ih =>
    simp only [sumWAA, sumWBB, sumWAB]
    have hhd : 0 ≤ hd.1 := hw hd (List.mem_cons_self ..)
    have htl := ih (fun t ht => hw t (List.mem_cons_of_mem hd ht))
    -- Lagrange cross-term identity:
    -- (w a^2 + A)(w b^2 + B) - (w a b + C)^2 = (A B - C^2) + w * (a^2 B + b^2 A - 2 a b C)
    -- and A*(a^2 B + b^2 A - 2 a b C) = (a B - ...)^2? Even cleaner: direct list induction on cross term!
    have hcross : ∀ qs : List (Int × Int × Int), (∀ q ∈ qs, 0 ≤ q.1) →
        0 ≤ hd.2.1 ^ 2 * sumWBB qs + hd.2.2 ^ 2 * sumWAA qs - 2 * hd.2.1 * hd.2.2 * sumWAB qs := by
      intro qs hqs
      induction qs with
      | nil => simp [sumWAA, sumWBB, sumWAB]
      | cons q qt ihq =>
        simp only [sumWAA, sumWBB, sumWAB]
        have hq : 0 ≤ q.1 := hqs q (List.mem_cons_self ..)
        have hqt := ihq (fun u hu => hqs u (List.mem_cons_of_mem q hu))
        have hterm :
            hd.2.1 ^ 2 * (q.1 * q.2.2 ^ 2) + hd.2.2 ^ 2 * (q.1 * q.2.1 ^ 2)
              - 2 * hd.2.1 * hd.2.2 * (q.1 * (q.2.1 * q.2.2))
              = q.1 * (hd.2.1 * q.2.2 - hd.2.2 * q.2.1) ^ 2 := by grind
        have hnn : 0 ≤ q.1 * (hd.2.1 * q.2.2 - hd.2.2 * q.2.1) ^ 2 :=
          Int.mul_nonneg hq (sq_nonneg _)
        grind
    have hc := hcross tl (fun t ht => hw t (List.mem_cons_of_mem hd ht))
    have hwc : 0 ≤ hd.1 * (hd.2.1 ^ 2 * sumWBB tl + hd.2.2 ^ 2 * sumWAA tl - 2 * hd.2.1 * hd.2.2 * sumWAB tl) :=
      Int.mul_nonneg hhd hc
    have hid :
        (hd.1 * hd.2.1 ^ 2 + sumWAA tl) * (hd.1 * hd.2.2 ^ 2 + sumWBB tl)
          - (hd.1 * (hd.2.1 * hd.2.2) + sumWAB tl) ^ 2
          = (sumWAA tl * sumWBB tl - (sumWAB tl) ^ 2)
            + hd.1 * (hd.2.1 ^ 2 * sumWBB tl + hd.2.2 ^ 2 * sumWAA tl - 2 * hd.2.1 * hd.2.2 * sumWAB tl) := by
      grind
    omega
