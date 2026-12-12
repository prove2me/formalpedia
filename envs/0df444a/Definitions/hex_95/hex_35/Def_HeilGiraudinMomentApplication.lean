-- Prove2me | Definitions.hex_95.hex_35.Def_HeilGiraudinMomentApplication
-- name    : HeilGiraudinMomentApplication
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:59:08.457953+00:00
-- url     : https://prove2.me/theorems/95357cc1-714b-5b3b-8370-82907b228e77
-- title:
--   Heilbronn Giraudin module GiraudinMomentApplication
-- statement:
--   Module `GiraudinMomentApplication` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinMomentApplication.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_31.hex_75.Def_HeilGiraudinPrimeParameters
import Definitions.hex_d6.hex_18.Def_HeilGiraudinTailTransfer

namespace Heilbronn.Giraudin

/-- The event `J` in Corollary 3.4: the sampled determinant has a
representative in the short window *modulo the composite modulus*. -/
def giraudinShortDetEvent {r M : ℕ} [Fact r.Prime] (B₂ : ℕ)
    (x : Fin 3 → GaloisField r 3) (u : Fin 3 → Fin 1260 → Fin M) : Prop :=
  ∃ t : ℤ, 2 * |t| ≤ ((r : ℤ) * B₂)^1259 ∧
    t ≡ (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u).det
      [ZMOD (r : ℤ) * ((r : ℤ) * B₂)^1259]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Unlike an absolute bound on the sampled determinant itself, this
obstruction also excludes a small determinant of any lift of its SL orbit. -/
theorem giraudin_short_det_event_repeated_labels
    {r M : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (B₂ : ℕ)
    (hQ : 600 * (1260 : ℤ)^2 * (r : ℤ)^2 * M < (B₂ : ℤ))
    (x : Fin 3 → GaloisField r 3) (u : Fin 3 → Fin 1260 → Fin M)
    (hJ : giraudinShortDetEvent B₂ x u) :
    x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2 := by
  by_contra! hdistinct
  obtain ⟨h01, h02, h12⟩ := hdistinct
  obtain ⟨t, ht, hmod⟩ := hJ
  let B : ℤ := (r : ℤ) * B₂
  let d := giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i v => u i.succ v))
  let P := integerDigitMatrix 1260 d
  let L : Fin 3 → ℤ := fun i => if i = 2 then (r : ℤ) * M else (r : ℤ)
  let A : ℤ := 6 * (1260 : ℤ)^2 * L 0 * L 1 * L 2
  have hrz : (0 : ℤ) < r := by exact_mod_cast (Fact.out : Nat.Prime r).pos
  have hB₂ : (0 : ℤ) < B₂ := lt_of_le_of_lt (by positivity) hQ
  have hB : 0 < B := mul_pos hrz hB₂
  have hrB : (r : ℤ) ∣ B := ⟨B₂, rfl⟩
  have hL (i : Fin 3) : 0 ≤ L i := by unfold L; split_ifs <;> positivity
  have hA : 0 ≤ A := by unfold A; exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hL 0)) (hL 1)) (hL 2)
  have hbase : 2 * A ≤ B - 1 := by
    have h := Heilbronn.CompositeWindow.giraudin_base_bound
      (k := 1260) hrz hQ (show (r : ℤ) * B₂ = B from rfl)
    have hAeq : A = 6 * (1260 : ℤ)^2 * (r : ℤ)^3 * M := by simp [A, L]; ring
    linarith only [h, hAeq, hA]
  have hc : ∀ j < 1259, |P.det.coeff j| ≤ A := by
    intro j hj
    apply HeilbronnFive.determinant_coefficient_bound P L hL 1260 j (by omega)
    intro i a v hv
    exact integerDigitMatrix_coeff_bound 1260 d L hL
      (giraudinSampleDigits_abs_bound x _) i a v
  have hn : ¬ (r : ℤ) ∣ P.det.coeff 1259 := by
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).2 h
    rw [Heilbronn.CompositeWindow.cast_det_coeff,
      map_integerDigitMatrix x d (giraudinSampleDigits_cast x _)] at hz
    exact source_position_det_coeff_ne_zero_of_five_le r hr x h01 h02 h12 hz
  have heval : P.det.eval B = (giraudinSampleIntegerMatrix x B u).det :=
    (Polynomial.evalRingHom B).map_det P
  change t ≡ (giraudinSampleIntegerMatrix x B u).det [ZMOD (r : ℤ) * B^1259] at hmod
  rw [← heval, P.det.eval_eq_sum_range' (n := 1259 + (P.det.natDegree + 1))
    (by omega)] at hmod
  exact (not_lt_of_ge ht) (Heilbronn.CompositeWindow.exclude_of_coefficients B r A
    1259 P.det.natDegree P.det.coeff hB hrB hbase hc hn t hmod)

#print axioms Heilbronn.Giraudin.giraudin_short_det_event_repeated_labels

/-- Apply the actual joint-tail estimate to the full sampled divisor moment,
then apply the finite `2 + 6r` arithmetic estimate. This is the completed
probability-to-arithmetic bridge for the truncated two-prime moment. -/
theorem giraudin_actual_sampled_moment_le_two_plus_six
    {r q M : ℕ} [Fact r.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField r 3) (B₂ : ℕ)
    (hM : 0 < M) (hx : x 0 ≠ 0) (hwidth : r * M < q)
    (hdiv : r ∣ M) (hB : ¬ r ∣ B₂)
    (hgeom : ∑ j ∈ Finset.range 1260,
      (((r : ℝ) * q) / (M : ℝ)^2)^j ≤ 2) :
    (∑ u ∈ (Finset.univ : Finset (Fin 3 → Fin 1260 → Fin M)),
      (1 / (M : ℝ)^3780) *
        ((∑ i ∈ Finset.range 1261,
          if i ≤ integerMatrixMinorDepth r 1260
            (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then
            (r : ℝ)^i else 0) *
         (∑ j ∈ Finset.range 1260,
          if j ≤ integerMatrixMinorDepth q 1260
            (giraudinSampleIntegerMatrix x ((r : ℤ) * q) u) then
            (q : ℝ)^j else 0))) ≤ 2 + 6 * (r : ℝ) := by
  have hmoment := giraudin_sample_depth_moment_le_actual_joint_tails
    (p := r) (q := q) (M := M) (capP := 1260) (capQ := 1260)
    x B₂ hM hx hwidth hdiv hB 1261 1260 r q (by omega) (by omega)
    (by omega) (by omega)
  have hcast : ∀ i j,
      (r : ℝ)^i * (q : ℝ)^j *
        ((((1 / (M : ℚ))^(2 * j) *
          (1 / (r : ℚ))^(2 * (i - j - 1))) : ℚ) : ℝ) =
      (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j *
        (1 / (r : ℝ))^(2 * (i - j - 1)) := by
    intro i j
    push_cast
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
    have hrne : (r : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Fact.out : Nat.Prime r).pos)
    field_simp
    ring
  have hsum_eq :
      (∑ i ∈ Finset.range 1261, ∑ j ∈ Finset.range 1260,
        ((r : ℝ)^i * (q : ℝ)^j) *
          ((((1 / (M : ℚ))^(2 * j) *
            (1 / (r : ℚ))^(2 * (i - j - 1))) : ℚ) : ℝ)) =
      ∑ j ∈ Finset.range 1260, ∑ i ∈ Finset.range 1261,
        (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j *
          (1 / (r : ℝ))^(2 * (i - j - 1)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcast]
  have harith := giraudin_actual_tail_double_sum_bound r q M
    (Fact.out : Nat.Prime r).two_le hM hgeom
  calc
    _ ≤ ∑ i ∈ Finset.range 1261, ∑ j ∈ Finset.range 1260,
        ((r : ℝ)^i * (q : ℝ)^j) *
          ((((1 / (M : ℚ))^(2 * j) *
            (1 / (r : ℚ))^(2 * (i - j - 1))) : ℚ) : ℝ) := hmoment
    _ = _ := hsum_eq
    _ ≤ 2 + 6 * (r : ℝ) := harith

#print axioms Heilbronn.Giraudin.giraudin_actual_sampled_moment_le_two_plus_six

set_option maxRecDepth 5000 in
set_option maxHeartbeats 30000 in
/-- Outside the common-coordinate label branch, every positive source-prime
minor tail vanishes, for every choice of the sampled digits. -/
theorem giraudin_source_minor_depth_eq_zero_of_phi_ne
    {r M cap : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (hx : ∀ a, x a ≠ 0) (B₂ : ℕ)
    (u : Fin 3 → Fin 1260 → Fin M) (a b : Fin 3)
    (hne : Heilbronn.Encoding.galoisField3Phi r (x a) ≠
      Heilbronn.Encoding.galoisField3Phi r (x b)) :
    integerMatrixMinorDepth r cap
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) = 0 := by
  by_contra h
  have hle := integerFamilyDvdDepth_le r cap
    (integerMatrixMinorFamily (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u))
  change integerMatrixMinorDepth r cap (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) ≤ cap at hle
  have hpos := Nat.pos_of_ne_zero h
  have hcap := hpos.trans_le hle
  have hevent := (giraudin_actual_integer_mixed_event_iff_depths
    (p := r) (q := r) (K := 1) (j := 0) (capP := cap) (capQ := 0)
    x B₂ u hcap (Nat.le_refl 0)).2 ⟨hpos, Nat.zero_le _⟩
  exact hne (giraudin_integer_mixed_event_forces_phi_eq x hx B₂ u hevent (Nat.le_refl 1) a b)

#print axioms Heilbronn.Giraudin.giraudin_source_minor_depth_eq_zero_of_phi_ne

set_option maxRecDepth 5000 in
set_option maxHeartbeats 100000 in
/-- The conditional moment in the nonexceptional branch is bounded by two,
not by `2 + 6r`: only the zero source-prime tail survives. -/
theorem giraudin_actual_sampled_moment_le_two_of_phi_ne
    {r q M : ℕ} [Fact r.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField r 3) (B₂ : ℕ)
    (hM : 0 < M) (hx : ∀ a, x a ≠ 0) (hwidth : r * M < q)
    (hdiv : r ∣ M) (hB : ¬ r ∣ B₂)
    (hgeom : ∑ j ∈ Finset.range 1260,
      (((r : ℝ) * q) / (M : ℝ)^2)^j ≤ 2)
    (a b : Fin 3) (hne : Heilbronn.Encoding.galoisField3Phi r (x a) ≠
      Heilbronn.Encoding.galoisField3Phi r (x b)) :
    (∑ u ∈ (Finset.univ : Finset (Fin 3 → Fin 1260 → Fin M)),
      (1 / (M : ℝ)^3780) *
        ((∑ i ∈ Finset.range 1261,
          if i ≤ integerMatrixMinorDepth r 1260
            (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then
            (r : ℝ)^i else 0) *
         (∑ j ∈ Finset.range 1260,
          if j ≤ integerMatrixMinorDepth q 1260
            (giraudinSampleIntegerMatrix x ((r : ℤ) * q) u) then
            (q : ℝ)^j else 0))) ≤ 2 := by
  have hmoment := giraudin_sample_depth_moment_le_actual_joint_tails
    (p := r) (q := q) (M := M) (capP := 1260) (capQ := 1260)
    x B₂ hM (hx 0) hwidth hdiv hB 1 1260 r q (by omega) (by omega)
    (by omega) (by omega)
  have hsum (u : Fin 3 → Fin 1260 → Fin M) :
      (∑ i ∈ Finset.range 1261,
        if i ≤ integerMatrixMinorDepth r 1260
          (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then (r : ℝ)^i else 0) = 1 := by
    rw [giraudin_source_minor_depth_eq_zero_of_phi_ne x hx B₂ u a b hne,
      Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      simp [hi0]
    · simp
  simp only [hsum, Finset.sum_range_one, Nat.zero_le, ite_true, pow_zero, one_mul,
    Nat.zero_sub, Nat.mul_zero, mul_one] at hmoment ⊢
  have hseries := giraudin_moment_initial_series_bound r q M 1260
    (Fact.out : Nat.Prime r).two_le hM hgeom
  refine hmoment.trans (le_trans (le_of_eq ?_) hseries)
  apply Finset.sum_congr rfl
  intro j hj
  push_cast
  rw [pow_mul, ← mul_pow]
  congr 1
  rw [div_pow, one_pow]
  ring

#print axioms Heilbronn.Giraudin.giraudin_actual_sampled_moment_le_two_of_phi_ne

/-- Uniform digit expectation of the truncated divisor-sum majorant on the
short determinant residue event, for three fixed nonzero labels. -/
noncomputable def giraudinShortDetMoment {r q M : ℕ} [Fact r.Prime] [Fact q.Prime]
    (B₂ : ℕ) (x : Fin 3 → GaloisField r 3) : ℝ := by
  classical
  exact ∑ u : Fin 3 → Fin 1260 → Fin M,
    if giraudinShortDetEvent B₂ x u then
      (1 / (M : ℝ)^3780) *
        ((∑ i ∈ Finset.range 1261,
          if i ≤ integerMatrixMinorDepth r 1260
            (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then (r : ℝ)^i else 0) *
         (∑ j ∈ Finset.range 1260,
          if j ≤ integerMatrixMinorDepth q 1260
            (giraudinSampleIntegerMatrix x ((r : ℤ) * q) u) then (q : ℝ)^j else 0))
    else 0

set_option maxRecDepth 5000 in
/-- Corollary 3.4 for the checked two-prime truncated divisor-sum majorant.
The average includes both independent label choices and independent digits. -/
theorem giraudin_short_det_divisor_moment_le {r q M : ℕ} [Fact r.Prime] [Fact q.Prime]
    (hr : 5 ≤ r) (hM : 0 < M) (hwidth : r * M < q)
    (hQ : 600 * (1260 : ℤ)^2 * (r : ℤ)^2 * M < (q : ℤ))
    (hdiv : r ∣ M) (hB : ¬ r ∣ q)
    (hgeom : ∑ j ∈ Finset.range 1260,
      (((r : ℝ) * q) / (M : ℝ)^2)^j ≤ 2) :
    (∑ a : NonzeroGaloisField3 r, ∑ b : NonzeroGaloisField3 r,
      ∑ c : NonzeroGaloisField3 r,
        giraudinShortDetMoment (q := q) (M := M) q
          ![(a : GaloisField r 3), (b : GaloisField r 3), (c : GaloisField r 3)]) /
      (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3 ≤ 33 / (r : ℝ)^3 := by
  classical
  let Λ := NonzeroGaloisField3 r
  let φ : Λ → ZMod r := fun a => Heilbronn.Encoding.galoisField3Phi r a.1
  let x (a b c : Λ) : Fin 3 → GaloisField r 3 := ![a.1, b.1, c.1]
  let f (a b c : Λ) := giraudinShortDetMoment (q := q) (M := M) q (x a b c)
  have hx (a b c : Λ) (j : Fin 3) : x a b c j ≠ 0 := by
    fin_cases j
    · exact a.2
    · exact b.2
    · exact c.2
  have hzero (a b c : Λ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      f a b c = 0 := by
    unfold f giraudinShortDetMoment
    apply Finset.sum_eq_zero
    intro u hu
    have hn : ¬ giraudinShortDetEvent q (x a b c) (M := M) u := by
      intro he
      rcases giraudin_short_det_event_repeated_labels hr q hQ (x a b c) u he with h | h | h
      · exact hab (Subtype.ext h)
      · exact hac (Subtype.ext h)
      · exact hbc (Subtype.ext h)
    simp only [if_neg hn]
  have hdrop (a b c : Λ) : f a b c ≤
      ∑ u : Fin 3 → Fin 1260 → Fin M, (1 / (M : ℝ)^3780) *
        ((∑ i ∈ Finset.range 1261,
          if i ≤ integerMatrixMinorDepth r 1260
            (giraudinSampleIntegerMatrix (x a b c) ((r : ℤ) * q) u) then (r : ℝ)^i else 0) *
         (∑ j ∈ Finset.range 1260,
          if j ≤ integerMatrixMinorDepth q 1260
            (giraudinSampleIntegerMatrix (x a b c) ((r : ℤ) * q) u) then (q : ℝ)^j else 0)) := by
    unfold f giraudinShortDetMoment
    apply Finset.sum_le_sum
    intro u hu
    split_ifs with he
    · rfl
    · apply mul_nonneg (by positivity)
      apply mul_nonneg <;> apply Finset.sum_nonneg <;> intro k hk <;> split_ifs <;> positivity
  have hbound (a b c : Λ) : f a b c ≤ 2 + 6 * (r : ℝ) :=
    (hdrop a b c).trans (giraudin_actual_sampled_moment_le_two_plus_six
      (x a b c) q hM (hx a b c 0) hwidth hdiv hB hgeom)
  have hsmall (a b c : Λ) (hne : ¬(φ a = φ b ∧ φ a = φ c)) : f a b c ≤ 2 := by
    apply (hdrop a b c).trans
    by_cases hab : φ a = φ b
    · have hac : φ a ≠ φ c := fun h => hne ⟨hab, h⟩
      exact giraudin_actual_sampled_moment_le_two_of_phi_ne
        (x a b c) q hM (hx a b c) hwidth hdiv hB hgeom 0 2 hac
    · exact giraudin_actual_sampled_moment_le_two_of_phi_ne
        (x a b c) q hM (hx a b c) hwidth hdiv hB hgeom 0 1 hab
  have hfiber (a : Λ) : Fintype.card {b : Λ // φ a = φ b} ≤ r^2 := by
    let e : {b : Λ // φ a = φ b} ≃ NonzeroPhiFiber r (φ a) :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun b => eq_comm)
    rw [Fintype.card_congr e]
    exact nonzero_galoisField3_phi_fiber_card_le r (φ a)
  refine (repeated_label_average_le_of_fiber_moment φ f 2 (6 * (r : ℝ)) (r^2)
    (by norm_num) (by positivity) hfiber hzero hbound hsmall).trans ?_
  change 3 * (2 + 6 * (r : ℝ) * ((r^2 : ℕ) : ℝ) / Fintype.card (NonzeroGaloisField3 r)) /
    Fintype.card (NonzeroGaloisField3 r) ≤ 33 / (r : ℝ)^3
  rw [nonzero_galoisField3_card, Nat.cast_sub (Nat.one_le_pow 3 r (by omega))]
  push_cast
  have hrpos : (0 : ℝ) < r := by positivity
  have h8 : (8 : ℝ) ≤ (r : ℝ)^3 := by
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    calc
      (8 : ℝ) = 2^3 := by norm_num
      _ ≤ _ := by gcongr
  have hden : (0 : ℝ) < (r : ℝ)^3 - 1 := by linarith only [h8]
  have hinner : 6 * (r : ℝ) * (r : ℝ)^2 / ((r : ℝ)^3 - 1) ≤ 48 / 7 := by
    rw [div_le_iff₀ hden]
    nlinarith only [h8]
  calc
    _ ≤ 3 * (2 + 48 / 7) / ((r : ℝ)^3 - 1) := by gcongr
    _ ≤ 33 / (r : ℝ)^3 := by
      rw [div_le_div_iff₀ hden (pow_pos hrpos 3)]
      nlinarith only [h8]

#print axioms Heilbronn.Giraudin.giraudin_short_det_divisor_moment_le

/-- The weighted short determinant estimate at the paper's digit width and
prime interval, with the source and auxiliary depths evaluated on the same
integer matrix. -/
theorem giraudin_actual_short_det_divisor_moment_le {r q : ℕ}
    [Fact r.Prime] [Fact q.Prime] (hr : 5 ≤ r)
    (hlo : giraudinPrimeSearchBound r < q) (hhi : q ≤ 2 * giraudinPrimeSearchBound r) :
    (∑ a : NonzeroGaloisField3 r, ∑ b : NonzeroGaloisField3 r,
      ∑ c : NonzeroGaloisField3 r,
        giraudinShortDetMoment (q := q) (M := giraudinRowWidth r) q
          ![(a : GaloisField r 3), (b : GaloisField r 3), (c : GaloisField r 3)]) /
      (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3 ≤ 33 / (r : ℝ)^3 := by
  have hrpos : 0 < r := (Fact.out : Nat.Prime r).pos
  have hM : 0 < giraudinRowWidth r := by unfold giraudinRowWidth; positivity
  have hwidth : r * giraudinRowWidth r < q := by
    have hfactor : r ≤ 600 * 1260^2 * r^2 := by
      calc
        r ≤ r^2 := by exact Nat.le_self_pow (by decide) r
        _ ≤ _ := by omega
    exact (Nat.mul_le_mul_right _ hfactor).trans_lt hlo
  have hQ : 600 * (1260 : ℤ)^2 * (r : ℤ)^2 * giraudinRowWidth r < (q : ℤ) := by
    exact_mod_cast (show 600 * 1260^2 * r^2 * giraudinRowWidth r < q from hlo)
  have hdiv : r ∣ giraudinRowWidth r := by
    unfold giraudinRowWidth
    exact dvd_mul_of_dvd_right (dvd_pow_self r (by decide : 3 ≠ 0)) _
  have hB : ¬ r ∣ q := by
    intro hd
    have hrq : r < q := (by simpa using Nat.mul_le_mul_left r hM : r ≤ r * giraudinRowWidth r).trans_lt hwidth
    exact ((Nat.dvd_prime (Fact.out : Nat.Prime q)).1 hd).elim (by omega) (by omega)
  exact giraudin_short_det_divisor_moment_le hr hM hwidth hQ hdiv hB
    (giraudin_theta_geometric_sum r q 1260 hrpos hlo hhi)

#print axioms Heilbronn.Giraudin.giraudin_actual_short_det_divisor_moment_le

end Heilbronn.Giraudin


