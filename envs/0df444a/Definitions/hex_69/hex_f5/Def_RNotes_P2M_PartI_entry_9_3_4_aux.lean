-- Prove2me | Definitions.hex_69.hex_f5.Def_RNotes_P2M_PartI_entry_9_3_4_aux
-- name    : RNotes_P2M_PartI_entry_9_3_4_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T02:48:56.203915+00:00
-- url     : https://prove2.me/theorems/69f57000-bf8a-50ee-bd41-f26680d47ff3
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_9_3_4_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_9_3_4_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_9_3_4_aux of the rnote repository at 6355020b.

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_68.hex_66.Def_RNotes_P2M_PartI_entry_9_3_5_aux
import Definitions.hex_cc.hex_2e.Def_RNotes_P2M_PartI_entry_9_3_3
import Definitions.hex_6b.hex_a2.Def_RNotes_PartII_Chapter01_Heine
import Definitions.hex_60.hex_1f.Def_RNotes_PartII_Chapter01_StandardHeine
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Auxiliary lemmas for `entry_9_3_4`.

The proof reduces the statement at `q` to the statement at a square root `p`
(`p^2 = q`), then uses the `h = 2` Heine transformation at
`(a,b,c,q,t) = (p^2,p^2,-p^4,p^2,p^2)` and the standard Heine transformation
at `(-p,p,p^2,p^2,p^2)` to relate the two series, finishing with
`entry_9_3_3`.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartII.Chapter01

/-- The `n`-th summand of the left series of Entry 9.3.4. -/
noncomputable def e934L (q : ℂ) (n : ℕ) : ℂ :=
  ((qPoch q (q^2) n)^2 * q^n) / qPoch (-q) q (2*n+1)

/-- The `n`-th summand of the right series of Entry 9.3.4. -/
noncomputable def e934R (q : ℂ) (n : ℕ) : ℂ :=
  (-1:ℂ)^n * q^(n*n+n)

/-- The left summand of Entry 9.3.4 at `q = p^2`. -/
noncomputable def e934X (p : ℂ) (n : ℕ) : ℂ :=
  ((qPoch (p^2) (p^4) n)^2 * p^(2*n)) / qPoch (-(p^2)) (p^2) (2*n+1)

/-- The `n`-th summand of the left series of Entry 9.3.3 at `p`. -/
noncomputable def e934W (p : ℂ) (n : ℕ) : ℂ :=
  qPoch p (p^2) n * p^n / qPoch (-p) (p^2) (n+1)

/-- The `m`-th summand common to the two Heine right series. -/
noncomputable def e934Z (p : ℂ) (m : ℕ) : ℂ :=
  qPoch (p^2) (p^4) m * p^(2*m) / (qPoch (p^2) (p^2) m)^2

/-- `(p²;p²)_{2n} = (p²;p⁴)_n (p⁴;p⁴)_n`. -/
lemma e934_even_odd (p : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (p^2) (p^2) (2*n) =
      RNotes.Upstream.finiteQPoch (p^2) (p^4) n *
        RNotes.Upstream.finiteQPoch (p^4) (p^4) n := by
  rw [RNotes.finiteQPoch_even_odd]
  rw [show (p^2)^2 = p^4 by ring, show p^2 * p^2 = p^4 by ring]

/-- `(1+p²)(-p⁴;p²)_{2n} = (-p²;p²)_{2n+1}`. -/
lemma e934_odd (p : ℂ) (n : ℕ) :
    (1 + p^2) * RNotes.Upstream.finiteQPoch (-(p^4)) (p^2) (2*n) =
      RNotes.Upstream.finiteQPoch (-(p^2)) (p^2) (2*n+1) := by
  rw [RNotes.finiteQPoch_succ_head]
  ring_nf

/-- `(p²;p²)_m (-p²;p²)_m = (p⁴;p⁴)_m`. -/
lemma e934_mul_neg (p : ℂ) (m : ℕ) :
    RNotes.Upstream.finiteQPoch (p^2) (p^2) m *
        RNotes.Upstream.finiteQPoch (-(p^2)) (p^2) m =
      RNotes.Upstream.finiteQPoch (p^4) (p^4) m := by
  have h := RNotes.finiteQPoch_mul_neg (p^2) (p^2) m
  rw [show (p^2)^2 = p^4 by ring] at h
  exact h

/-- The left summand of the `h = 2` Heine transformation at
`(p²,p²,-p⁴,p²,p²)` is `(1+p²)·X_n`. -/
lemma e934_leftTerm (p : ℂ) (hp : ‖p‖ < 1) (n : ℕ) :
    Heine.leftTerm (p^2) (p^2) (-(p^4)) (p^2) (p^2) n =
      (1 + p^2) * e934X p n := by
  have hp2 : ‖p^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg p) hp (by norm_num)
  have hp4 : ‖p^4‖ < 1 := by
    rw [show p^4 = (p^2)^2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg (p^2)) hp2 (by norm_num)
  have h1p2 : (1 + p^2) ≠ 0 := by
    intro h
    have he : p^2 = -1 := by
      calc p^2 = (1 + p^2) - 1 := by ring
        _ = 0 - 1 := by rw [h]
        _ = -1 := by ring
    have : ‖p^2‖ = 1 := by rw [he]; simp
    linarith
  have hE : RNotes.Upstream.finiteQPoch (p^2) (p^4) n ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (p^2) (p^4) hp2 hp4 n
  have hF : RNotes.Upstream.finiteQPoch (p^4) (p^4) n ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (p^4) (p^4) hp4 hp4 n
  have hG : RNotes.Upstream.finiteQPoch (-(p^2)) (p^2) (2*n+1) ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-(p^2)) (p^2) (by simpa using hp2) hp2 (2*n+1)
  unfold Heine.leftTerm e934X
  simp only [e935_poch_eq]
  rw [RNotes.finiteQPoch_even_odd (p^2) (p^2) n]
  rw [show (p^2)^2 = p^4 by ring, show p^2 * p^2 = p^4 by ring]
  rw [show (p^2)^n = p^(2*n) by rw [pow_mul]]
  rw [show RNotes.Upstream.finiteQPoch (-(p^4)) (p^2) (2*n) =
      RNotes.Upstream.finiteQPoch (-(p^2)) (p^2) (2*n+1) / (1+p^2) by
    rw [eq_div_iff h1p2, mul_comm]
    exact e934_odd p n]
  field_simp [hE, hF, hG, h1p2]

/-- The right summand of the `h = 2` Heine transformation at
`(p²,p²,-p⁴,p²,p²)` is `Z_m`. -/
lemma e934_rightTerm (p : ℂ) (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (m : ℕ) :
    Heine.rightTerm (p^2) (p^2) (-(p^4)) (p^2) (p^2) m = e934Z p m := by
  have hp2 : ‖p^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg p) hp (by norm_num)
  have hp4 : ‖p^4‖ < 1 := by
    rw [show p^4 = (p^2)^2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg (p^2)) hp2 (by norm_num)
  have hD : RNotes.Upstream.finiteQPoch (p^2) (p^2) m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (p^2) (p^2) hp2 hp2 m
  have hN : RNotes.Upstream.finiteQPoch (-(p^2)) (p^2) m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-(p^2)) (p^2) (by simpa using hp2) hp2 m
  have hF : RNotes.Upstream.finiteQPoch (p^4) (p^4) m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (p^4) (p^4) hp4 hp4 m
  unfold Heine.rightTerm e934Z
  simp only [e935_poch_eq]
  rw [show -(p^4)/(p^2) = -(p^2) by field_simp]
  rw [show p^2 * p^2 = p^4 by ring]
  rw [show (p^2)^m = p^(2*m) by rw [pow_mul]]
  rw [show (p^2)^2 = p^4 by ring]
  rw [show RNotes.Upstream.finiteQPoch (p^4) (p^4) m =
      RNotes.Upstream.finiteQPoch (p^2) (p^2) m *
        RNotes.Upstream.finiteQPoch (-(p^2)) (p^2) m by rw [e934_mul_neg]]
  field_simp [hD, hN, hF]

/-- The left summand of the standard Heine transformation at
`(-p,p,p²,p²,p²)` is `Z_m`. -/
lemma e934_std_leftTerm (p : ℂ) (hp : ‖p‖ < 1) (m : ℕ) :
    StandardHeine.leftTerm (-p) p (p^2) (p^2) (p^2) m = e934Z p m := by
  have hp2 : ‖p^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg p) hp (by norm_num)
  have hp4 : ‖p^4‖ < 1 := by
    rw [show p^4 = (p^2)^2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg (p^2)) hp2 (by norm_num)
  have hD : RNotes.Upstream.finiteQPoch (p^2) (p^2) m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (p^2) (p^2) hp2 hp2 m
  have hP : RNotes.Upstream.finiteQPoch p (p^2) m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one p (p^2) (by simpa using hp) hp2 m
  have hN : RNotes.Upstream.finiteQPoch (-p) (p^2) m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-p) (p^2) (by simpa using hp) hp2 m
  unfold StandardHeine.leftTerm e934Z
  simp only [e935_poch_eq]
  rw [show (p^2)^m = p^(2*m) by rw [pow_mul]]
  rw [show RNotes.Upstream.finiteQPoch (-p) (p^2) m *
      RNotes.Upstream.finiteQPoch p (p^2) m =
      RNotes.Upstream.finiteQPoch (p^2) (p^4) m by
    have h := RNotes.finiteQPoch_mul_neg p (p^2) m
    rw [show (p^2)^2 = p^4 by ring] at h
    rw [mul_comm]
    exact h]
  field_simp [hD]

/-- The right summand of the standard Heine transformation at
`(-p,p,p²,p²,p²)` is `(1+p)·W_m`. -/
lemma e934_std_rightTerm (p : ℂ) (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (m : ℕ) :
    StandardHeine.rightTerm (-p) p (p^2) (p^2) (p^2) m =
      (1 + p) * e934W p m := by
  have hp2 : ‖p^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg p) hp (by norm_num)
  have hD : RNotes.Upstream.finiteQPoch (p^2) (p^2) m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (p^2) (p^2) hp2 hp2 m
  have hP : RNotes.Upstream.finiteQPoch p (p^2) m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one p (p^2) (by simpa using hp) hp2 m
  have hN : RNotes.Upstream.finiteQPoch (-p) (p^2) (m+1) ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-p) (p^2) (by simpa using hp) hp2 (m+1)
  have hN3 : RNotes.Upstream.finiteQPoch (-p^3) (p^2) m ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-p^3) (p^2) (by
      rw [show -p^3 = -(p^3) by ring, norm_neg, norm_pow]
      exact pow_lt_one₀ (norm_nonneg p) hp (by norm_num)) hp2 m
  have h1p : (1 + p) ≠ 0 := by
    intro h
    have he : p = -1 := by
      calc p = (1 + p) - 1 := by ring
        _ = 0 - 1 := by rw [h]
        _ = -1 := by ring
    have : ‖p‖ = 1 := by rw [he]; simp
    linarith
  unfold StandardHeine.rightTerm e934W
  simp only [e935_poch_eq]
  rw [show p^2/p = p by field_simp]
  rw [show (-p) * p^2 = -p^3 by ring]
  rw [RNotes.finiteQPoch_succ_head (-p) (p^2) m]
  field_simp [hD, hP, hN, hN3, h1p]
  ring

/-- `ip (p²)(p²) · ip (-p²)(p²) = ip (p⁴)(p⁴)`. -/
lemma e934_prod1 (p : ℂ) (hp2 : ‖p^2‖ < 1) :
    RNotes.qPochhammerInfinity (p^2) (p^2) *
        RNotes.qPochhammerInfinity (-(p^2)) (p^2) =
      RNotes.qPochhammerInfinity (p^4) (p^4) := by
  have h := RNotes.qPochhammerInfinity_mul_neg (p^2) (p^2) hp2
  rw [show (p^2)^2 = p^4 by ring] at h
  exact h

/-- `ip p (p²) · ip (-p)(p²) = ip (p²)(p⁴)`. -/
lemma e934_prod2 (p : ℂ) (hp2 : ‖p^2‖ < 1) :
    RNotes.qPochhammerInfinity p (p^2) *
        RNotes.qPochhammerInfinity (-p) (p^2) =
      RNotes.qPochhammerInfinity (p^2) (p^4) := by
  have h := RNotes.qPochhammerInfinity_mul_neg p (p^2) hp2
  rw [show (p^2)^2 = p^4 by ring] at h
  exact h

/-- `(1+p) · ip (-p³)(p²) = ip (-p)(p²)`. -/
lemma e934_prod3 (p : ℂ) (hp : ‖p‖ < 1) :
    (1 + p) * RNotes.qPochhammerInfinity (-p^3) (p^2) =
      RNotes.qPochhammerInfinity (-p) (p^2) := by
  have hp2 : ‖p^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg p) hp (by norm_num)
  have h := RNotes.qPochhammerInfinity_eq_finite_mul_shift (-p) (p^2) hp2 1
  rw [h]
  have hfp : RNotes.Upstream.finiteQPoch (-p) (p^2) 1 = 1 + p := by
    rw [RNotes.finiteQPoch_succ_head]
    simp
  rw [hfp, show (-p) * (p^2)^1 = -p^3 by ring]

/-- The algebra of combining the two Heine transformations. -/
lemma e934_algebra (A B C D E SX SZ SW t : ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (ht : t ≠ 0)
    (hE : t * A = E) (hprod : B * E = D)
    (hH3 : A * C * (t * SX) = B * D * SZ)
    (hH4 : B * B * SZ = C * SW) :
    SX = SW := by
  have hstep1 : A * C * (t * SX) = (A * t) * (B * B * SZ) := by
    rw [hH3, ← hprod, ← hE]
    ring
  have hstep2 : C * SX = B * B * SZ := by
    rw [show A * C * (t * SX) = (A*t) * (C*SX) by ring] at hstep1
    exact mul_left_cancel₀ (mul_ne_zero hA ht) hstep1
  have hstep3 : C * SX = C * SW := by rw [hstep2, hH4]
  exact mul_left_cancel₀ hC hstep3

/-- The main identity at `p`, for `p ≠ 0`. -/
theorem e934_main (p : ℂ) (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    Summable (e934X p) ∧
    Summable (fun n : ℕ => (-1:ℂ)^n * p^(2*n*(n+1))) ∧
    (∑' n : ℕ, e934X p n) = ∑' n : ℕ, (-1:ℂ)^n * p^(2*n*(n+1)) := by
  have hp2 : ‖p^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg p) hp (by norm_num)
  have hp4 : ‖p^4‖ < 1 := by
    rw [show p^4 = (p^2)^2 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg (p^2)) hp2 (by norm_num)
  have hp20 : p^2 ≠ 0 := pow_ne_zero 2 hp0
  have h1p2 : (1 + p^2) ≠ 0 := by
    intro h
    have he : p^2 = -1 := by
      calc p^2 = (1 + p^2) - 1 := by ring
        _ = 0 - 1 := by rw [h]
        _ = -1 := by ring
    have : ‖p^2‖ = 1 := by rw [he]; simp
    linarith
  have hc : Heine.DenominatorAdmissible (-(p^4)) (p^2) := by
    intro n
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-(p^4)) (p^2) (by
      rw [show -(p^4) = -((p^2)^2) by ring, norm_neg, show (p^2)^2 = p^4 by ring]
      exact hp4) hp2 n
  have hat : Heine.DenominatorAdmissible (p^2 * p^2) ((p^2)^2) := by
    intro n
    rw [show p^2 * p^2 = p^4 by ring, show (p^2)^2 = p^4 by ring]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (p^4) (p^4) hp4 hp4 n
  -- Summability of `X` from the Heine left series.
  have hX0 : Summable (fun n : ℕ => (1+p^2) * e934X p n) :=
    (Heine.leftSeries_summable (p^2) (p^2) (-(p^4)) (p^2) (p^2) hp2 hp2 hp20 hp2 hc).congr
      (fun n => e934_leftTerm p hp n)
  have hX : Summable (e934X p) := (summable_mul_left_iff h1p2).mp hX0
  -- Entry 9.3.3 at `p`.
  obtain ⟨hW, hR, hWR⟩ := entry_9_3_3 p hp
  -- The `h = 2` Heine transformation.
  have hH3 := Heine.transformation_crossMultiplied (p^2) (p^2) (-(p^4)) (p^2) (p^2)
    hp2 hp2 hp20 hp2 hc hat
  have hleft3 : Heine.leftSeries (p^2) (p^2) (-(p^4)) (p^2) (p^2) =
      (1+p^2) * (∑' n, e934X p n) := by
    unfold Heine.leftSeries
    rw [← tsum_mul_left]
    exact tsum_congr (e934_leftTerm p hp)
  have hright3 : Heine.rightSeries (p^2) (p^2) (-(p^4)) (p^2) (p^2) =
      ∑' m, e934Z p m := by
    unfold Heine.rightSeries
    exact tsum_congr (e934_rightTerm p hp hp0)
  rw [hleft3, hright3] at hH3
  rw [show (p^2)^2 = p^4 by ring, show p^2 * p^2 = p^4 by ring] at hH3
  -- The standard Heine transformation.
  have hsc : StandardHeine.DenominatorAdmissible (p^2) (p^2) := by
    intro n
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (p^2) (p^2) hp2 hp2 n
  have hsat : StandardHeine.DenominatorAdmissible ((-p) * (p^2)) (p^2) := by
    intro n
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one ((-p)*(p^2)) (p^2) (by
      rw [show (-p)*(p^2) = -p^3 by ring, norm_neg, norm_pow]
      exact pow_lt_one₀ (norm_nonneg p) hp (by norm_num)) hp2 n
  have hH4 := StandardHeine.transformation_crossMultiplied (-p) p (p^2) (p^2) (p^2)
    hp2 hp hp0 hp2 hsc hsat
  have hleft4 : StandardHeine.leftSeries (-p) p (p^2) (p^2) (p^2) =
      ∑' m, e934Z p m := by
    unfold StandardHeine.leftSeries
    exact tsum_congr (e934_std_leftTerm p hp)
  have hright4 : StandardHeine.rightSeries (-p) p (p^2) (p^2) (p^2) =
      (1+p) * (∑' n, e934W p n) := by
    unfold StandardHeine.rightSeries
    rw [← tsum_mul_left]
    exact tsum_congr (e934_std_rightTerm p hp hp0)
  rw [hleft4, hright4] at hH4
  -- The product identities.
  have hprod1 : RNotes.qPochhammerInfinity (p^2) (p^2) *
      RNotes.qPochhammerInfinity (-(p^2)) (p^2) =
        RNotes.qPochhammerInfinity (p^4) (p^4) := e934_prod1 p hp2
  have hprod2 : RNotes.qPochhammerInfinity p (p^2) *
      RNotes.qPochhammerInfinity (-p) (p^2) =
        RNotes.qPochhammerInfinity (p^2) (p^4) := e934_prod2 p hp2
  have hprod3 : (1+p) * RNotes.qPochhammerInfinity (-p^3) (p^2) =
      RNotes.qPochhammerInfinity (-p) (p^2) := e934_prod3 p hp
  have hprod4 : (1+p^2) * RNotes.qPochhammerInfinity (-(p^4)) (p^2) =
      RNotes.qPochhammerInfinity (-(p^2)) (p^2) := by
    have h := RNotes.qPochhammerInfinity_eq_finite_mul_shift (-(p^2)) (p^2) hp2 1
    rw [h]
    have hfp : RNotes.Upstream.finiteQPoch (-(p^2)) (p^2) 1 = 1 + p^2 := by
      rw [RNotes.finiteQPoch_succ_head]; simp
    rw [hfp, show (-(p^2)) * (p^2)^1 = -(p^4) by ring]
  -- Rewrite the standard Heine output with the product identities.
  have hH4' : RNotes.qPochhammerInfinity (p^2) (p^2) *
        RNotes.qPochhammerInfinity (p^2) (p^2) * (∑' m, e934Z p m) =
      RNotes.qPochhammerInfinity (p^2) (p^4) * (∑' n, e934W p n) := by
    have h := hH4
    rw [show (-p) * p^2 = -p^3 by ring] at h
    have hrhs : RNotes.qPochhammerInfinity p (p^2) *
          RNotes.qPochhammerInfinity (-p^3) (p^2) *
          ((1+p) * (∑' n, e934W p n)) =
        RNotes.qPochhammerInfinity (p^2) (p^4) * (∑' n, e934W p n) := by
      rw [show RNotes.qPochhammerInfinity p (p^2) *
            RNotes.qPochhammerInfinity (-p^3) (p^2) *
            ((1+p) * (∑' n, e934W p n)) =
          RNotes.qPochhammerInfinity p (p^2) *
            ((1+p) * RNotes.qPochhammerInfinity (-p^3) (p^2)) *
            (∑' n, e934W p n) by ring,
        hprod3, hprod2]
    rw [hrhs] at h
    exact h
  -- Nonzero facts.
  have hA0 : RNotes.qPochhammerInfinity (-(p^4)) (p^2) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (-(p^4)) (p^2) hp2 hc
  have hB0 : RNotes.qPochhammerInfinity (p^2) (p^2) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (p^2) (p^2) hp2 hsc
  have hC0 : RNotes.qPochhammerInfinity (p^2) (p^4) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (p^2) (p^4) hp4 (by
      intro n
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (p^2) (p^4) hp2 hp4 n)
  refine ⟨hX, hR, ?_⟩
  rw [← hWR]
  exact e934_algebra _ _ _ _ _ _ _ _ _ hA0 hB0 hC0 h1p2 hprod4 hprod1 hH3 hH4'

end RamanujanLostNotebook.PartI


