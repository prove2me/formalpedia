-- Prove2me | solution 1 for ResPCDegreeSize.Main.equation_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:20:12.480474+00:00
-- url     : https://prove2.me/submissions/150c39f5-9678-4da6-ac00-59cf0adc909d

import Mathlib
import Definitions.hex_db.hex_60.Def_ResPCDegreeSize_Main_PolynomialCalculus
import Theorems.hex_87.hex_14.Thm_ResPCDegreeSize_Main_fact_2_2
open MvPolynomial
open ResPCDegreeSize.Main

namespace ResPCDegreeSize.AuxF22e

theorem mono {n p : ℕ} {Q : Set (Poly n p)} {D E : ℕ}
    (hDE : D ≤ E) {f : Poly n p} (h : PCDerivable Q D f) : PCDerivable Q E f := by
  induction h with
  | ax hf hd => exact .ax hf (hd.trans hDE)
  | zero => exact .zero
  | lin a b _ _ ih1 ih2 => exact .lin a b ih1 ih2
  | mulX i _ hd ih => exact .mulX i ih (hd.trans hDE)

theorem eq13 {n p d : ℕ} [Fact p.Prime] (g : Poly n p) (hg : g.totalDegree ≤ d) :
    PCDerivable (boolAxioms n p) (p * d) (g ^ p - g) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨hMLg, hevg, -, -, hdg⟩ := fact_2_2 g
  obtain ⟨-, -, huniq, -, hdgp⟩ := fact_2_2 (g ^ p)
  have hML : ML g = ML (g ^ p) := by
    apply huniq _ hMLg
    intro a
    rw [hevg, map_pow, ZMod.pow_card]
  have hdeg1 : (g ^ p).totalDegree ≤ p * d :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hg)
  have hdeg2 : g.totalDegree ≤ p * d := hg.trans (Nat.le_mul_of_pos_left _ hp)
  have h1 : g ^ p - ML (g ^ p) ∈ CD (boolAxioms n p) (p * d) := mono hdeg1 hdgp
  have h2 : g - ML g ∈ CD (boolAxioms n p) (p * d) := mono hdeg2 hdg
  have hid : g ^ p - g = (g ^ p - ML (g ^ p)) - (g - ML g) := by rw [hML]; ring
  show g ^ p - g ∈ CD (boolAxioms n p) (p * d)
  rw [hid]
  exact Submodule.sub_mem _ h1 h2

end ResPCDegreeSize.AuxF22e

theorem solution {n p d : ℕ} [Fact p.Prime] (g : Poly n p) (hg : g.totalDegree ≤ d) :
    PCDerivable (boolAxioms n p) (p * d) (g ^ p - g) :=
  ResPCDegreeSize.AuxF22e.eq13 g hg
