-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_10_c_u
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:20:46.138752+00:00
-- url     : https://prove2.me/submissions/a1ab576a-ff7c-4efd-a3fe-439822b99713

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_df.hex_8b.Def_RamanujanLostNotebook_PartI_ch03_ch03RRReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_10_c_u`

Title: Common rational parameter c_u.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.10, p. 92.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_c` (existential `t`); for the fixed `t` use `RNotes.PartI.Chapter03.RRDegreeTwoTheta.parameters` applied to `Entry_3_2_10.entry_3_2_10_a` (gives `0 < k < 1` and `R q ^ 5 = k * ((1 - k)/(1 + k)) ^ 2` for `k = R q * R (q^2) ^ 2`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: rnote states `∃ t, t ≤ √5 - 2 ∧ ...`; the node fixes `t = R q * R (q ^ 2) ^ 2` (the witness rnote's proof uses). The bound `t ≤ √5 - 2` is proved only inside `entry_3_2_10_c` via `RNotes.PartI.Chapter03.RRDegreeTwoAlgebra.U_le_M` (at `q ^ 2`) and `RRDegreeTwoAlgebra.k_le_a`, not exported as a lemma.
Difference: extra conjuncts `0 < t`, `1 + t ≠ 0`, `ch03RRConverges q`, `ch03RRConverges (q ^ 2)`; the node's `v` is unused in this part.
Difference: platform `ch03RRReal q = Real.rpow q (1/5) * (ch03RRF q).re` versus rnote real `RNotes.PartI.Chapter02.R q` (`limUnder` of `rrApprox q`). Link: `RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_ofReal`, `RRConvergentBridge.rrApprox_tendsto_real_H_div_G`, or `RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit` with `RRThetaBridge.F_eq_rrUnitC`.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology
open RNotes.PartI.Chapter02 (R)
open RNotes.PartI.Chapter03 (G H)
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitR H_div_G_ofReal_eq_rrUnit R_eq_rrUnit R_pos_from_product)
open RNotes.PartI.Chapter03.RRDegreeTwoAlgebra (a M U_le_M k_le_a)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)

/-- Align the full forward state, starting after the exceptional B_{-1}=0. -/
private theorem p3210cu_state (z : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => z ^ k) (n + 1) =
      ((K z 0 (n + 1), K z 0 (n + 2)),
       (K z 1 n, K z 1 (n + 1))) := by
  induction n with
  | zero => simp [ch03Continuants, K]
  | succ n ih =>
      rw [ch03Continuants, ih]
      change
        ((K z 0 (n + 2), K z 0 (n + 2) + z ^ (n + 2) * K z 0 (n + 1)),
         (K z 1 (n + 1), K z 1 (n + 1) + z ^ (n + 2) * K z 1 n)) =
        ((K z 0 (n + 2), K z 0 (n + 3)),
         (K z 1 (n + 1), K z 1 (n + 2)))
      have ha : K z 0 (n + 3) =
          K z 0 (n + 2) + z ^ (n + 2) * K z 0 (n + 1) := by
        simpa only [Nat.zero_add] using K_step z 0 (n + 1)
      have hb : K z 1 (n + 2) =
          K z 1 (n + 1) + z ^ (n + 2) * K z 1 n := by
        simpa only [show 1 + n + 1 = n + 2 by omega] using K_step z 1 n
      rw [ha, hb]

private theorem p3210cu_convergent (z : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => z ^ k) n =
      rrPolyH z n / rrPoly z (n + 1) := by
  rw [← K_eq_rrPolyH z n, ← K_eq_rrPoly z (n + 1)]
  cases n with
  | zero => simp [ch03Convergent, ch03Continuants, K]
  | succ n => rw [ch03Convergent, p3210cu_state z n]

private theorem p3210cu_fraction (z : ℂ) (hz : ‖z‖ < 1) :
    ch03RRConverges z ∧ ch03RRF z = H z / G z := by
  classical
  have he : ch03Convergent (fun k : ℕ => z ^ k) =
      (fun n : ℕ => rrPolyH z n / rrPoly z (n + 1)) := by
    funext n
    exact p3210cu_convergent z n
  have ht : Tendsto (ch03Convergent (fun k : ℕ => z ^ k)) atTop
      (𝓝 (H z / G z)) := by
    rw [he]
    exact schur_quotient_tendsto z hz
  have hex : ∃ w : ℂ,
      Tendsto (ch03Convergent (fun k : ℕ => z ^ k)) atTop (𝓝 w) :=
    ⟨H z / G z, ht⟩
  have hval : ch03RRF z = H z / G z := by
    unfold ch03RRF ch03SequenceValue
    rw [dif_pos hex]
    exact tendsto_nhds_unique (Classical.choose_spec hex) ht
  refine ⟨?_, hval⟩
  unfold ch03RRConverges
  rw [hval]
  exact ht

/-- Transport the actual selected complex limit to the real fraction. -/
private theorem p3210cu_real (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    ch03RRConverges (x : ℂ) ∧ ch03RRReal x = R x := by
  have habs : |x| < 1 := by simpa only [abs_of_pos hx] using hx1
  have hz : ‖(x : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using habs
  obtain ⟨hc, hval⟩ := p3210cu_fraction (x : ℂ) hz
  refine ⟨hc, ?_⟩
  rw [ch03RRReal, hval, H_div_G_ofReal_eq_rrUnit x habs,
    Complex.ofReal_re, R_eq_rrUnit x hx hx1] <;> rfl

/-- The parameter and its bound for the prescribed, rather than existential,
witness. Apply the degree-two parameterization again at the squared nome. -/
private theorem p3210cu_parameters (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    let k := R x * R (x ^ 2) ^ 2
    0 < k ∧ k ≤ Real.sqrt 5 - 2 ∧
      R x ^ 5 = k * ((1 - k) / (1 + k)) ^ 2 := by
  let u := R x
  let v := R (x ^ 2)
  let w := R ((x ^ 2) ^ 2)
  let k := u * v ^ 2
  let k2 := v * w ^ 2
  have hx20 : 0 < x ^ 2 := pow_pos hx 2
  have hx21 : x ^ 2 < 1 := pow_lt_one₀ hx.le hx1 (by decide)
  have hx40 : 0 < (x ^ 2) ^ 2 := pow_pos hx20 2
  have hx41 : (x ^ 2) ^ 2 < 1 := pow_lt_one₀ hx20.le hx21 (by decide)
  have hu : 0 < u := R_pos_from_product x hx hx1
  have hv : 0 < v := R_pos_from_product (x ^ 2) hx20 hx21
  have hw : 0 < w := R_pos_from_product ((x ^ 2) ^ 2) hx40 hx41
  have hrel : (v - u ^ 2) / (v + u ^ 2) = u * v ^ 2 :=
    RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a x hx hx1
  have hpar : 0 < k ∧ k < 1 ∧
      u ^ 5 = k * ((1 - k) / (1 + k)) ^ 2 ∧
      v ^ 5 = k ^ 2 * ((1 + k) / (1 - k)) :=
    RNotes.PartI.Chapter03.RRDegreeTwoTheta.parameters u v hu hv hrel
  obtain ⟨hk0, hk1, hU, hV⟩ := hpar
  have hrel2 : (w - v ^ 2) / (w + v ^ 2) = v * w ^ 2 :=
    RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a (x ^ 2) hx20 hx21
  have hpar2 : 0 < k2 ∧ k2 < 1 ∧
      v ^ 5 = k2 * ((1 - k2) / (1 + k2)) ^ 2 ∧
      w ^ 5 = k2 ^ 2 * ((1 + k2) / (1 - k2)) :=
    RNotes.PartI.Chapter03.RRDegreeTwoTheta.parameters v w hv hw hrel2
  obtain ⟨hk20, hk21, hU2, _⟩ := hpar2
  have hVM : v ^ 5 ≤ M := U_le_M k2 (v ^ 5) hk20 hk21 hU2
  have hka : k ≤ a := k_le_a k (v ^ 5) hk0 hk1 hV hVM
  change 0 < k ∧ k ≤ Real.sqrt 5 - 2 ∧
    u ^ 5 = k * ((1 - k) / (1 + k)) ^ 2
  exact ⟨hk0, hka, hU⟩

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
open RNotes.PartI.Chapter02 (R)
open RNotes.PartI.Chapter03 (G H)
open RNotes.PartI.Chapter03.RRConvergentBridge
  (K K_step K_eq_rrPoly K_eq_rrPolyH schur_quotient_tendsto)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitR H_div_G_ofReal_eq_rrUnit R_eq_rrUnit R_pos_from_product)
open RNotes.PartI.Chapter03.RRDegreeTwoAlgebra (a M U_le_M k_le_a)
open RNotesQseries.PartII.Ch07 (rrPoly rrPolyH)
theorem solution (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
  let u : ℝ := ch03RRReal q ^ 5
  let v : ℝ := ch03RRReal (q ^ 2) ^ 5
  let t : ℝ := ch03RRReal q * ch03RRReal (q ^ 2) ^ 2
  (0 < t) ∧
  (t ≤ Real.sqrt 5 - 2) ∧
  (ch03RRConverges (q : ℂ)) ∧
  (ch03RRConverges ((q ^ 2) : ℂ)) ∧
  ((1 + t) ≠ 0) ∧
  (u = t * ((1 - t) / (1 + t)) ^ 2) := by
  dsimp only
  have hq20 : 0 < q ^ 2 := pow_pos hq 2
  have hq21 : q ^ 2 < 1 := pow_lt_one₀ hq.le hq1 (by decide)
  obtain ⟨hc, hR⟩ := p3210cu_real q hq hq1
  obtain ⟨hc2, hR2⟩ := p3210cu_real (q ^ 2) hq20 hq21
  rw [hR, hR2]
  have hpar := p3210cu_parameters q hq hq1
  dsimp only at hpar
  obtain ⟨hk0, hka, hU⟩ := hpar
  have hp : 0 < 1 + R q * R (q ^ 2) ^ 2 := by
    linarith only [hk0]
  have hc2' : ch03RRConverges ((q : ℂ) ^ 2) := by
    simpa only [Complex.ofReal_pow] using hc2
  exact ⟨hk0, hka, hc, hc2', hp.ne', hU⟩
