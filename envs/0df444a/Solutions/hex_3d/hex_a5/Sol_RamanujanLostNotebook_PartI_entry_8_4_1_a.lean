-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_8_4_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:02:37.684674+00:00
-- url     : https://prove2.me/submissions/c14dfb8e-9777-44d7-a330-87589e7843e9

import Definitions.hex_55.hex_b7.Def_RamanujanLostNotebook_PartI_ch08_ch08CF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_0c.hex_a2.Def_RNotes_PartI_Chapter08_Entry_8_4_1
import Definitions.hex_64.hex_fb.Def_RNotes_PartI_Chapter08_Entry_8_4_1_ContinuantLimits
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_8_4_1_a`

Title: Alternating-root continued fraction product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.4.1, p. 213, eq. (8.4.2).
Follows from: `RNotes.PartI.Chapter08.Entry_8_4_1_Part01.part01_tendsto_of_limits` (Tendsto of `1 / firstTail q n 1` to -omega^2 - omega (q;q^3)/(q^2;q^3)), fed by `RNotes.PartI.Chapter08.Entry_8_4_1_ContinuantLimits.contA_tendsto`, `contB_tendsto` and `RNotes.PartI.Chapter08.Entry_8_4_1_Part01Bridge.contG_reg_eventually` (needs q ≠ 0). The headline is `RNotes.PartI.Chapter08.Entry_8_4_1_Part01Final.entry_8_4_1_part01_unconditional` (also
`RNotes.PartI.Chapter08.Entry_8_4_1_Proof.entry_8_4_1_part01`), proving the statement def `RNotes.PartI.Chapter08.Entry_8_4_1.part01LiteralStatement q`, but that def states only a `limUnder` equality, which does not give convergence; use the Tendsto theorem above. The imported module `RNotes.PartI.Chapter08.Entry_8_4_1` holds only the statement; import `RNotes.PartI.Chapter08.Entry_8_4_1_Part01Final` (or `Entry_8_4_1_Proof`).
Difference: the node takes any primitive cube root w; rnote fixes omega = exp(2 pi i / 3). The case w = omega^2 needs a conjugation argument not in rnote, and the split w = omega or w = omega^2 needs a lemma not found in rnote.
Difference: the node uses forward continuants `ch08CF` (partial numerators 1, -w q, -w^2 q, -w q^2, ..., denominators 1, b0 = 0); rnote uses the backward tails `firstTail q n 1` and the continuants `RNotes.PartI.Chapter08.Entry_8_4_1_Part01.contG` (`inv_firstTail_eq_contG`: 1 / firstTail q N 1 = contG q (N+1) 2 / contG q (N+2) 1). The index map between ch08CF and contG is unchecked.
Difference: the node's eventual nonvanishing of the ch08CF denominator is not stated in rnote as such; it should follow from `contG_reg_eventually` (q ≠ 0) once the continuants are matched (unchecked). The case q = 0 is separate (rnote: `Entry_8_4_1_Part01Bridge.part01_literal_zero`; there every approximant equals 1).
Difference: rnote's literal statement assumes (q^2;q^3) ≠ 0; the node does not; it follows from ‖q‖ < 1 (`RNotes.PartI.Chapter08.Entry_8_4_1_Part01.qPochInf_ne_zero`).
-/
namespace RamanujanLostNotebook.PartI

open Filter Topology
open RNotes.PartI.Chapter08.Entry_8_4_1_Part01
open RNotes.PartI.Chapter08.Entry_8_4_1_ContinuantLimits

private noncomputable def entry841Coeff (q w : ℂ) (k : ℕ) : ℂ :=
  if k = 1 then 1 else if k % 2 = 0 then -w * q ^ (k / 2)
    else -w ^ 2 * q ^ (k / 2)

private noncomputable def entry841Pair (q w : ℂ) (N : ℕ) : ℂ × ℂ :=
  ch08CF (entry841Coeff q w) (fun _ : ℕ => (1 : ℂ)) 0 N

private theorem entry841_step (q w : ℂ) (n : ℕ) :
    entry841Pair q w (n + 2) =
      ((entry841Pair q w (n + 1)).1 +
          entry841Coeff q w (n + 2) * (entry841Pair q w n).1,
        (entry841Pair q w (n + 1)).2 +
          entry841Coeff q w (n + 2) * (entry841Pair q w n).2) := by
  change
    (1 * (entry841Pair q w (n + 1)).1 +
        entry841Coeff q w (n + 2) * (entry841Pair q w n).1,
      1 * (entry841Pair q w (n + 1)).2 +
        entry841Coeff q w (n + 2) * (entry841Pair q w n).2) = _
  simp only [one_mul]

private theorem entry841_coeff_odd (q w : ℂ) (m : ℕ) :
    entry841Coeff q w (2 * m + 3) = -w ^ 2 * q ^ (m + 1) := by
  rw [entry841Coeff, if_neg (by omega : 2 * m + 3 ≠ 1),
    if_neg (by omega : ¬ (2 * m + 3) % 2 = 0),
    show (2 * m + 3) / 2 = m + 1 by omega]

private theorem entry841_coeff_even (q w : ℂ) (m : ℕ) :
    entry841Coeff q w (2 * m + 4) = -w * q ^ (m + 2) := by
  rw [entry841Coeff, if_neg (by omega : 2 * m + 4 ≠ 1),
    if_pos (by omega : (2 * m + 4) % 2 = 0),
    show (2 * m + 4) / 2 = m + 2 by omega]

private theorem entry841_step_odd (q w : ℂ) (m : ℕ) :
    entry841Pair q w (2 * m + 3) =
      ((entry841Pair q w (2 * m + 2)).1 +
          (-w ^ 2 * q ^ (m + 1)) * (entry841Pair q w (2 * m + 1)).1,
        (entry841Pair q w (2 * m + 2)).2 +
          (-w ^ 2 * q ^ (m + 1)) * (entry841Pair q w (2 * m + 1)).2) := by
  have h := entry841_step q w (2 * m + 1)
  change entry841Pair q w (2 * m + 3) =
    ((entry841Pair q w (2 * m + 2)).1 +
        entry841Coeff q w (2 * m + 3) * (entry841Pair q w (2 * m + 1)).1,
      (entry841Pair q w (2 * m + 2)).2 +
        entry841Coeff q w (2 * m + 3) * (entry841Pair q w (2 * m + 1)).2) at h
  rwa [entry841_coeff_odd q w m] at h

private theorem entry841_step_even (q w : ℂ) (m : ℕ) :
    entry841Pair q w (2 * m + 4) =
      ((entry841Pair q w (2 * m + 3)).1 +
          (-w * q ^ (m + 2)) * (entry841Pair q w (2 * m + 2)).1,
        (entry841Pair q w (2 * m + 3)).2 +
          (-w * q ^ (m + 2)) * (entry841Pair q w (2 * m + 2)).2) := by
  have h := entry841_step q w (2 * m + 2)
  change entry841Pair q w (2 * m + 4) =
    ((entry841Pair q w (2 * m + 3)).1 +
        entry841Coeff q w (2 * m + 4) * (entry841Pair q w (2 * m + 2)).1,
      (entry841Pair q w (2 * m + 3)).2 +
        entry841Coeff q w (2 * m + 4) * (entry841Pair q w (2 * m + 2)).2) at h
  rwa [entry841_coeff_even q w m] at h

/-- Two consecutive forward continuants are contracted into one step of
the root-independent recurrence. This works for either primitive cube root. -/
private theorem entry841_contract (q w : ℂ) (hw : w ^ 3 = 1)
    (hs : w ^ 2 + w + 1 = 0) (g X : ℕ → ℂ)
    (hX : ∀ m, X (m + 2) =
      (1 + q ^ (m + 2)) * X (m + 1) - q ^ (2 * m + 3) * X m)
    (ho : ∀ m, g (2 * m + 3) =
      g (2 * m + 2) + (-w ^ 2 * q ^ (m + 1)) * g (2 * m + 1))
    (he : ∀ m, g (2 * m + 4) =
      g (2 * m + 3) + (-w * q ^ (m + 2)) * g (2 * m + 2))
    (h0 : g 1 = X 0)
    (h1 : g 2 = X 1 + w ^ 2 * q * X 0) :
    ∀ m, g (2 * m + 1) = X m ∧
      g (2 * m + 2) = X (m + 1) + w ^ 2 * q ^ (m + 1) * X m := by
  intro m
  induction m with
  | zero =>
      exact ⟨by simpa using h0, by simpa using h1⟩
  | succ m ih =>
      have hn : g (2 * m + 3) = X (m + 1) := by
        rw [ho m, ih.1, ih.2]
        ring
      constructor
      · simpa only [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] using hn
      · change g (2 * (m + 1) + 2) =
          X (m + 2) + w ^ 2 * q ^ (m + 2) * X (m + 1)
        rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega,
          he m, hn, ih.2, hX m]
        have hp : q ^ (2 * m + 3) = q ^ (m + 1) * q ^ (m + 2) := by
          rw [← pow_add, show (m + 1) + (m + 2) = 2 * m + 3 by omega]
        rw [hp]
        linear_combination -(q ^ (m + 2) * X (m + 1)) * hs -
          (q ^ (m + 1) * q ^ (m + 2) * X m) * hw

/-- If the contracted sequence converges, then the uncontracted sequence
converges to the same limit: the extra term tends to zero. -/
private theorem entry841_contract_tendsto (q w : ℂ) (hq : ‖q‖ < 1)
    {g X : ℕ → ℂ} {L : ℂ}
    (hX : Tendsto X atTop (nhds L))
    (hpar : ∀ m, g (2 * m + 1) = X m ∧
      g (2 * m + 2) = X (m + 1) + w ^ 2 * q ^ (m + 1) * X m) :
    Tendsto g atTop (nhds L) := by
  have hpow : Tendsto (fun m : ℕ => q ^ (m + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
  have hshift : Tendsto (fun n : ℕ => g (n + 1)) atTop (nhds L) := by
    apply RNotes.PartI.Chapter08.Entry_8_4_1_Part01.tendsto_of_even_odd
    · exact hX.congr' (Eventually.of_forall fun m => (hpar m).1.symm)
    · have h := (hX.comp (tendsto_add_atTop_nat 1)).add
          ((hpow.const_mul (w ^ 2)).mul hX)
      simp only [Function.comp_def, mul_zero, zero_mul, add_zero] at h
      exact h.congr' (Eventually.of_forall fun m => (hpar m).2.symm)
  refine (hshift.comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change g (n - 1 + 1) = g n
  rw [Nat.sub_add_cancel hn]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Topology
open RNotes.PartI.Chapter08.Entry_8_4_1_Part01
open RNotes.PartI.Chapter08.Entry_8_4_1_ContinuantLimits
theorem solution (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    (∀ᶠ N : ℕ in Filter.atTop, (ch08CF (fun k : ℕ => if k = 1 then 1 else if k % 2 = 0 then -w * q ^ (k / 2) else -w ^ 2 * q ^ (k / 2)) (fun _ : ℕ => (1 : ℂ)) 0 N).2 ≠ 0) ∧
    Filter.Tendsto (fun N : ℕ => let c := ch08CF (fun k : ℕ => if k = 1 then 1 else if k % 2 = 0 then -w * q ^ (k / 2) else -w ^ 2 * q ^ (k / 2)) (fun _ : ℕ => (1 : ℂ)) 0 N; c.1 / c.2)
      Filter.atTop (nhds (-w ^ 2 - w * qPochInf q (q ^ 3) / qPochInf (q ^ 2) (q ^ 3))) := by
  have hs : w ^ 2 + w + 1 = 0 := by
    have hf : (w - 1) * (w ^ 2 + w + 1) = 0 := by
      linear_combination hw
    exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hw1)

  let p : ℕ → ℂ := fun N => (entry841Pair q w N).1
  let d : ℕ → ℂ := fun N => (entry841Pair q w N).2
  let u : ℕ → ℂ := fun m => -w ^ 2 * contA q m - w * contB q m

  have hpair1 : entry841Pair q w 1 = (1, 1) := by
    norm_num [entry841Pair, ch08CF, entry841Coeff]
  have hpair2 : entry841Pair q w 2 = (1, 1 - w * q) := by
    norm_num [entry841Pair, ch08CF, entry841Coeff, sub_eq_add_neg, neg_mul]

  have hu0 : u 0 = 1 := by
    change -w ^ 2 * 1 - w * 1 = 1
    linear_combination -hs
  have hu1 : u 1 + w ^ 2 * q * u 0 = 1 := by
    rw [hu0]
    change (-w ^ 2 * (1 + q) - w * 1) + w ^ 2 * q * 1 = 1
    linear_combination -hs
  have hurec : ∀ m, u (m + 2) =
      (1 + q ^ (m + 2)) * u (m + 1) - q ^ (2 * m + 3) * u m := by
    intro m
    dsimp only [u]
    rw [contA_rec q m, show contB q (m + 2) =
      (1 + q ^ (m + 2)) * contB q (m + 1) -
        q ^ (2 * m + 3) * contB q m from rfl]
    ring

  have hp0 : p 1 = u 0 := by
    change (entry841Pair q w 1).1 = u 0
    rw [hpair1, hu0]
  have hp1 : p 2 = u 1 + w ^ 2 * q * u 0 := by
    change (entry841Pair q w 2).1 = u 1 + w ^ 2 * q * u 0
    rw [hpair2, hu1]
  have hd0 : d 1 = contA q 0 := by
    change (entry841Pair q w 1).2 = 1
    rw [hpair1]
  have hd1 : d 2 = contA q 1 + w ^ 2 * q * contA q 0 := by
    change (entry841Pair q w 2).2 = (1 + q) + w ^ 2 * q * 1
    rw [hpair2]
    change 1 - w * q = (1 + q) + w ^ 2 * q * 1
    linear_combination -q * hs

  have hppar := entry841_contract q w hw hs p u hurec
    (fun m => congrArg Prod.fst (entry841_step_odd q w m))
    (fun m => congrArg Prod.fst (entry841_step_even q w m)) hp0 hp1
  have hdpar := entry841_contract q w hw hs d (contA q) (contA_rec q)
    (fun m => congrArg Prod.snd (entry841_step_odd q w m))
    (fun m => congrArg Prod.snd (entry841_step_even q w m)) hd0 hd1

  have hA : Tendsto (contA q) atTop (nhds (1 / qPochInf q (q ^ 3))) :=
    contA_tendsto q hq
  have hB : Tendsto (contB q) atTop (nhds (1 / qPochInf (q ^ 2) (q ^ 3))) :=
    contB_tendsto q hq
  have hu : Tendsto u atTop
      (nhds (-w ^ 2 * (1 / qPochInf q (q ^ 3)) -
        w * (1 / qPochInf (q ^ 2) (q ^ 3)))) :=
    (hA.const_mul (-w ^ 2)).sub (hB.const_mul w)

  have hp := entry841_contract_tendsto q w hq hu hppar
  have hd := entry841_contract_tendsto q w hq hA hdpar

  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num : (2 : ℕ) ≠ 0)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num : (3 : ℕ) ≠ 0)
  have hP1 : qPochInf q (q ^ 3) ≠ 0 :=
    qPochInf_ne_zero q (q ^ 3) hq hq3
  have hP2 : qPochInf (q ^ 2) (q ^ 3) ≠ 0 :=
    qPochInf_ne_zero (q ^ 2) (q ^ 3) hq2 hq3
  have hL : (1 / qPochInf q (q ^ 3)) ≠ 0 := one_div_ne_zero hP1
  have hval :
      (-w ^ 2 * (1 / qPochInf q (q ^ 3)) -
        w * (1 / qPochInf (q ^ 2) (q ^ 3))) /
          (1 / qPochInf q (q ^ 3)) =
        -w ^ 2 - w * qPochInf q (q ^ 3) / qPochInf (q ^ 2) (q ^ 3) := by
    field_simp [hP1, hP2] <;> ring
  have hquot := hp.div hd hL
  rw [hval] at hquot
  exact ⟨hd.eventually_ne hL, hquot⟩
