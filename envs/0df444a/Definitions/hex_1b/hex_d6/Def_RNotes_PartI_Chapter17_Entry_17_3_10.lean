-- Prove2me | Definitions.hex_1b.hex_d6.Def_RNotes_PartI_Chapter17_Entry_17_3_10
-- name    : RNotes_PartI_Chapter17_Entry_17_3_10
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:08:48.904275+00:00
-- url     : https://prove2.me/theorems/1bd64e2b-7552-5a30-bde8-c5c1099d42dc
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_10
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_10` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 28 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_10 of the rnote repository at 163a232e.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.10

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.10.
The statement is the proposition `RNotes.PartI.Chapter17.e17310` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_10

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open Filter Topology

/-! The following real-series adapters and parity equivalence are taken from
Chapter05.ThetaConstants, where they are private. -/

private def tcResidue (m n : ℤ) : Fin 2 :=
  ⟨Int.toNat ((m+n)%2), by
    have h0 : 0 ≤ (m+n)%2 := Int.emod_nonneg _ (by norm_num)
    have h2 : (m+n)%2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    omega⟩

/-- Bijection between (Fin 2 × ℤ × ℤ) and (ℤ × ℤ). -/
private def tcParity : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2.1+p.2.2+(p.1.val : ℤ), p.2.1-p.2.2)
  invFun p :=
    (tcResidue p.1 p.2, (p.1+p.2)/2, (p.1+p.2)/2-p.2)
  left_inv p := by
    rcases p with ⟨r,s,t⟩
    have hr0 : 0 ≤ (r.val : ℤ) := by positivity
    have hr2 : (r.val : ℤ) < 2 := by exact_mod_cast r.isLt
    have hm : (s+t+(r.val : ℤ)+(s-t))%2 = (r.val : ℤ) := by omega
    have hd : (s+t+(r.val : ℤ)+(s-t))/2 = s := by omega
    apply Prod.ext
    · apply Fin.ext
      change Int.toNat ((s+t+(r.val : ℤ)+(s-t))%2) = r.val
      rw [hm]
      simp
    · change ((s+t+(r.val : ℤ)+(s-t))/2,
          (s+t+(r.val : ℤ)+(s-t))/2-(s-t)) = (s,t)
      rw [hd]
      congr 1
      ring
  right_inv p := by
    rcases p with ⟨m,n⟩
    have h0 : 0 ≤ (m+n)%2 := Int.emod_nonneg _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    change ((m+n)/2+((m+n)/2-n)+
        (Int.toNat ((m+n)%2) : ℤ),
        (m+n)/2-((m+n)/2-n)) = (m,n)
    rw [hc]
    apply Prod.ext <;> dsimp <;> omega


private noncomputable def tcA (q : ℝ) (n : ℤ) : ℝ :=
  q ^ (n ^ 2)

private noncomputable def tcB (q : ℝ) (n : ℤ) : ℝ :=
  q ^ (n ^ 2 + n)

private noncomputable def tcC (q : ℝ) (n : ℤ) : ℝ :=
  (-1 : ℝ) ^ n * q ^ (n ^ 2)

private noncomputable def tcBval (q : ℝ) : ℝ :=
  (ramanujanTheta ((q : ℂ) ^ 2) 1).re

private lemma tc_real_hasSum (a b : ℂ) (f : ℤ → ℝ)
    (hab : ‖a*b‖ < 1)
    (h : ∀ n, ramanujanThetaTerm a b n = (f n : ℂ)) :
    HasSum f (ramanujanTheta a b).re := by
  have hs : Summable (ramanujanThetaTerm a b) :=
    thetaSummable_of_norm_mul_lt_one a b hab
  have ht : HasSum (fun n => (ramanujanThetaTerm a b n).re)
      (ramanujanTheta a b).re := Complex.hasSum_re hs.hasSum
  simpa only [h, Complex.ofReal_re] using ht

private lemma tc_complex_sq_disk (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ‖(q : ℂ) ^ 2‖ < 1 := by
  rw [norm_pow]
  have h : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq0] using hq1
  exact pow_lt_one₀ (norm_nonneg _) h (by norm_num)

private lemma tc_hasA (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (tcA q) (thetaThree q) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold thetaThree
  refine tc_real_hasSum (q : ℂ) (q : ℂ) (tcA q) ?_ ?_
  · rw [← pow_two]
    exact tc_complex_sq_disk q hq0 hq1
  · intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq (q : ℂ) (q : ℂ) (q : ℂ)
      hqC hqC (by ring) n, div_self hqC, one_zpow, one_mul]
    simp only [tcA, Complex.ofReal_zpow]

private lemma tc_hasB (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (tcB q) (tcBval q) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold tcBval
  refine tc_real_hasSum ((q : ℂ)^2) 1 (tcB q) ?_ ?_
  · rw [mul_one]
    exact tc_complex_sq_disk q hq0 hq1
  · intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq ((q : ℂ)^2) 1 (q : ℂ)
      (pow_ne_zero 2 hqC) one_ne_zero (by ring) n]
    rw [show (q : ℂ)^2 / (q : ℂ) = (q : ℂ) by
      field_simp [hqC] <;> ring, ← zpow_add₀ hqC]
    simp only [tcB, Complex.ofReal_zpow]
    rw [add_comm n (n^2)]

private lemma tc_hasC (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (tcC q) (thetaFour q) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  unfold thetaFour
  refine tc_real_hasSum (-(q : ℂ)) (-(q : ℂ)) (tcC q) ?_ ?_
  · rw [← pow_two, neg_sq]
    exact tc_complex_sq_disk q hq0 hq1
  · intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq (-(q : ℂ)) (-(q : ℂ)) (q : ℂ)
      (neg_ne_zero.mpr hqC) (neg_ne_zero.mpr hqC) (by ring) n]
    rw [show -(q : ℂ) / (q : ℂ) = -1 by
      field_simp [hqC] <;> ring]
    simp only [tcC, Complex.ofReal_mul, Complex.ofReal_zpow,
      Complex.ofReal_neg, Complex.ofReal_one]

private lemma tc_pair_hasSum {f g : ℤ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ℤ × ℤ => f p.1 * g p.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

/-- Parity parameterization of the integer lattice. -/
private def cubicParity : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (2*p.2.1-p.2.2+(p.1.val : ℤ),p.2.2)
  invFun p := (tcResidue p.1 p.2,(p.1+p.2)/2,p.2)
  left_inv p := by
    rcases p with ⟨r,s,t⟩
    have hr0 : 0 ≤ (r.val : ℤ) := by positivity
    have hr2 : (r.val : ℤ) < 2 := by exact_mod_cast r.isLt
    have hm : (2*s-t+(r.val : ℤ)+t)%2 = (r.val : ℤ) := by omega
    have hd : (2*s-t+(r.val : ℤ)+t)/2 = s := by omega
    apply Prod.ext
    · apply Fin.ext
      change Int.toNat ((2*s-t+(r.val : ℤ)+t)%2) = r.val
      rw [hm]
      simp
    · change ((2*s-t+(r.val : ℤ)+t)/2,t) = (s,t)
      rw [hd]
  right_inv p := by
    rcases p with ⟨m,n⟩
    have h0 : 0 ≤ (m+n)%2 := Int.emod_nonneg _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    change (2*((m+n)/2)-n+(Int.toNat ((m+n)%2) : ℤ),n) = (m,n)
    rw [hc]
    apply Prod.ext <;> dsimp <;> omega

private def cubicReflect : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2,p.1+1)
  invFun p := (p.2-1,p.1)
  left_inv p := by rcases p with ⟨s,t⟩; simp
  right_inv p := by rcases p with ⟨s,t⟩; simp

private lemma split_sum (e : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ))
    (w : ℤ × ℤ → ℝ) (hw : Summable w) :
    (∑' p : ℤ × ℤ, w p) =
      (∑' p : ℤ × ℤ, w (e (0,p))) +
      (∑' p : ℤ × ℤ, w (e (1,p))) := by
  let w' : Fin 2 × ℤ × ℤ → ℝ := fun p => w (e p)
  have hw' : Summable w' := (e.summable_iff (f := w)).mpr hw
  calc
    _ = ∑' p : Fin 2 × ℤ × ℤ, w' p := (e.tsum_eq w).symm
    _ = (∑' p : ℤ × ℤ, w' (0,p)) + (∑' p : ℤ × ℤ, w' (1,p)) := by
      rw [hw'.tsum_prod, tsum_fintype, Fin.sum_univ_two]
    _ = _ := rfl

private noncomputable def W (q : ℝ) (p : ℤ × ℤ) : ℝ :=
  tcA q p.1 * tcA (q^3) p.2

private noncomputable def V (q : ℝ) (p : ℤ × ℤ) : ℝ :=
  tcC q p.1 * tcC (q^3) p.2

private noncomputable def B (q : ℝ) (p : ℤ × ℤ) : ℝ :=
  tcB q p.1 * tcB (q^3) p.2

private lemma cube_zpow (q : ℝ) (n : ℤ) :
    (q ^ (3 : ℕ)) ^ n = q ^ ((3 : ℤ)*n) := by
  calc
    (q ^ (3 : ℕ)) ^ n = (q ^ ((3 : ℕ) : ℤ)) ^ n := by
      simp only [zpow_natCast]
    _ = q ^ ((3 : ℤ)*n) := by
      rw [zpow_mul]
      exact congrArg (fun k : ℤ => (q ^ k) ^ n)
        (by decide : ((3 : ℕ) : ℤ) = (3 : ℤ))

private lemma cubic_sign (q : ℝ) (r : Fin 2) (p : ℤ × ℤ) :
    V q (cubicParity (r,p)) =
      (-1 : ℝ) ^ (r.val : ℤ) * W q (cubicParity (r,p)) := by
  rcases p with ⟨s,t⟩
  let m : ℤ := 2*s-t+(r.val : ℤ)
  change ((-1 : ℝ)^m * q^(m^2)) *
      ((-1 : ℝ)^t * (q^3)^(t^2)) =
      (-1 : ℝ)^(r.val : ℤ) * (q^(m^2)*(q^3)^(t^2))
  have hsign : (-1 : ℝ)^m * (-1 : ℝ)^t = (-1 : ℝ)^(r.val : ℤ) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      show m+t = 2*s+(r.val : ℤ) by dsimp [m]; ring,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      zpow_mul]
    norm_num
  calc
    _ = ((-1 : ℝ)^m * (-1 : ℝ)^t) *
      (q^(m^2)*(q^3)^(t^2)) := by ring
    _ = _ := by rw [hsign]

private lemma cubic_odd (q : ℝ) (hq : q ≠ 0) (p : ℤ × ℤ) :
    W q (cubicParity (1,p)) = q * B q (tcParity (0,p)) := by
  rcases p with ⟨s,t⟩
  change q^((2*s-t+1)^2) * (q^3)^(t^2) =
    q * (q^((s+t+0)^2+(s+t+0)) * (q^3)^((s-t)^2+(s-t)))
  simp only [add_zero]
  calc
    _ = q^((2*s-t+1)^2+3*t^2) := by
      rw [cube_zpow, zpow_add₀ hq]
    _ = q^(1+((s+t)^2+(s+t)+3*((s-t)^2+(s-t)))) := by
      congr 1 <;> ring
    _ = _ := by
      rw [zpow_add₀ hq, zpow_one, zpow_add₀ hq, ← cube_zpow]

private lemma cubic_half_reflection (q : ℝ) (p : ℤ × ℤ) :
    B q (tcParity (1,p)) = B q (tcParity (0,cubicReflect p)) := by
  rcases p with ⟨s,t⟩
  change q^((s+t+1)^2+(s+t+1)) * (q^3)^((s-t)^2+(s-t)) =
    q^((t+(s+1)+0)^2+(t+(s+1)+0)) *
      (q^3)^((t-(s+1))^2+(t-(s+1)))
  simp only [add_zero]
  rw [show s+t+1 = t+(s+1) by ring,
    show (s-t)^2+(s-t) = (t-(s+1))^2+(t-(s+1)) by ring]

/-- Jacobi's degree-three theta identity, by a parity split and a reflection
of the two half-integer lanes of m²+3n². -/
private theorem theta_degree_three (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    thetaThree q * thetaThree (q^3) =
      thetaTwo q * thetaTwo (q^3) + thetaFour q * thetaFour (q^3) := by
  have hq30 : 0 < q^3 := pow_pos hq0 _
  have hq31 : q^3 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hw : HasSum (W q) (thetaThree q * thetaThree (q^3)) :=
    tc_pair_hasSum (tc_hasA q hq0 hq1) (tc_hasA (q^3) hq30 hq31)
  have hv : HasSum (V q) (thetaFour q * thetaFour (q^3)) :=
    tc_pair_hasSum (tc_hasC q hq0 hq1) (tc_hasC (q^3) hq30 hq31)
  have hb : HasSum (B q) (tcBval q * tcBval (q^3)) :=
    tc_pair_hasSum (tc_hasB q hq0 hq1) (tc_hasB (q^3) hq30 hq31)
  have hwsp := split_sum cubicParity (W q) hw.summable
  rw [hw.tsum_eq] at hwsp
  have hvsp := split_sum cubicParity (V q) hv.summable
  rw [hv.tsum_eq] at hvsp
  have hv0 : (∑' p : ℤ × ℤ, V q (cubicParity (0,p))) =
      ∑' p : ℤ × ℤ, W q (cubicParity (0,p)) := by
    apply tsum_congr
    intro p
    simpa using cubic_sign q 0 p
  have hv1 : (∑' p : ℤ × ℤ, V q (cubicParity (1,p))) =
      -(∑' p : ℤ × ℤ, W q (cubicParity (1,p))) := by
    calc
      _ = ∑' p : ℤ × ℤ, (-W q (cubicParity (1,p))) := by
        apply tsum_congr
        intro p
        simpa using cubic_sign q 1 p
      _ = _ := tsum_neg
  rw [hv0,hv1] at hvsp
  have hbsp := split_sum tcParity (B q) hb.summable
  rw [hb.tsum_eq] at hbsp
  have hb1 : (∑' p : ℤ × ℤ, B q (tcParity (1,p))) =
      ∑' p : ℤ × ℤ, B q (tcParity (0,p)) := by
    calc
      _ = ∑' p : ℤ × ℤ, B q (tcParity (0,cubicReflect p)) :=
        tsum_congr (cubic_half_reflection q)
      _ = _ := cubicReflect.tsum_eq (fun p => B q (tcParity (0,p)))
  rw [hb1] at hbsp
  have hodd : (∑' p : ℤ × ℤ, W q (cubicParity (1,p))) =
      q * (∑' p : ℤ × ℤ, B q (tcParity (0,p))) := by
    calc
      _ = ∑' p : ℤ × ℤ, (q * B q (tcParity (0,p))) :=
        tsum_congr (cubic_odd q hq0.ne')
      _ = _ := tsum_mul_left
  have hroot : q^((1:ℝ)/4) * (q^3)^((1:ℝ)/4) = q := by
    rw [← Real.rpow_natCast_mul hq0.le 3 ((1:ℝ)/4), ← Real.rpow_add hq0]
    rw [show (1:ℝ)/4+((3:ℕ):ℝ)*((1:ℝ)/4)=1 by norm_num, Real.rpow_one]
  have htwo : thetaTwo q * thetaTwo (q^3) =
      q * (tcBval q * tcBval (q^3)) := by
    change (q^((1:ℝ)/4)*tcBval q)*((q^3)^((1:ℝ)/4)*tcBval (q^3)) = _
    calc
      _ = (q^((1:ℝ)/4)*(q^3)^((1:ℝ)/4)) *
          (tcBval q*tcBval (q^3)) := by ring
      _ = _ := by rw [hroot]
  rw [htwo]
  linear_combination hwsp - hvsp + 2*hodd - q*hbsp

private lemma K_bridge (x : ℝ) (hx : 0 ≤ x) :
    K x = completeEllipticK (Real.sqrt x) := by
  unfold K completeEllipticK
  rw [Real.sq_sqrt hx]

private lemma nome_bridge (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ellipticNome (Real.sqrt x) = nome x := by
  unfold ellipticNome ratioNome nome
  rw [show RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt x) = Real.sqrt (1-x) by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt hx0.le],
    ← K_bridge (1-x) (by linarith), ← K_bridge x hx0.le]
  congr 1 <;> ring

private theorem parameter_uniformization (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let q := nome x
    0 < q ∧ q < 1 ∧
      x = (thetaTwo q/thetaThree q)^4 ∧
      1-x = (thetaFour q/thetaThree q)^4 := by
  have hk0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hk1 : Real.sqrt x < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hx0.le hx1
  have h := elliptic_nome_uniformization (Real.sqrt x) hk0 hk1
  dsimp only at h
  rw [nome_bridge x hx0 hx1] at h
  obtain ⟨hq0,hq1,hmod,hcompl,_⟩ := h
  let q := nome x
  change 0 < q ∧ q < 1 ∧
      x = (thetaTwo q/thetaThree q)^4 ∧
      1-x = (thetaFour q/thetaThree q)^4
  have h3 := (theta_constants_pos q hq0 hq1).2.1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt x) = Real.sqrt (1-x) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt hx0.le]
  refine ⟨hq0,hq1,?_,?_⟩
  · calc
      x = (Real.sqrt x)^2 := (Real.sq_sqrt hx0.le).symm
      _ = (thetaModulus q)^2 := by rw [hmod]
      _ = _ := by
        unfold thetaModulus
        field_simp [h3.ne'] <;> ring
  · calc
      1-x = (Real.sqrt (1-x))^2 := (Real.sq_sqrt (by linarith)).symm
      _ = (thetaComplement q)^2 := by rw [← hc,hcompl]
      _ = _ := by
        unfold thetaComplement
        field_simp [h3.ne'] <;> ring

private lemma fourth_root (x : ℝ) (hx : 0 ≤ x) :
    rp (x^4) (1/4) = x := by
  unfold rp
  have hp := (Real.rpow_natCast_mul hx 4 ((1:ℝ)/4)).symm
  rw [show ((4:ℕ):ℝ)*((1:ℝ)/4)=1 by norm_num, Real.rpow_one] at hp
  exact hp

/-- Entry 17.3.10: `e17310` holds for all parameters. -/
theorem entry_17_3_10 (a b : ℝ) : RNotes.PartI.Chapter17.e17310 a b := by
  unfold RNotes.PartI.Chapter17.e17310
  intro hdeg
  rcases (show 0<a ∧ a<1 ∧ 0<b ∧ b<1 ∧ nome b=nome a^3 from hdeg) with
    ⟨ha0,ha1,hb0,hb1,hn⟩
  let q := nome a
  let r := nome b
  obtain ⟨hq0,hq1,ha,hac⟩ := parameter_uniformization a ha0 ha1
  obtain ⟨hr0,hr1,hb,hbc⟩ := parameter_uniformization b hb0 hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change 0 < r at hr0
  change r < 1 at hr1
  change r = q^3 at hn
  change a = (thetaTwo q/thetaThree q)^4 at ha
  change 1-a = (thetaFour q/thetaThree q)^4 at hac
  change b = (thetaTwo r/thetaThree r)^4 at hb
  change 1-b = (thetaFour r/thetaThree r)^4 at hbc
  obtain ⟨hq2,hq3,hq4⟩ := theta_constants_pos q hq0 hq1
  obtain ⟨hr2,hr3,hr4⟩ := theta_constants_pos r hr0 hr1
  have hth : thetaThree q * thetaThree r =
      thetaTwo q * thetaTwo r + thetaFour q * thetaFour r := by
    rw [hn]
    exact theta_degree_three q hq0 hq1
  let u := thetaTwo q*thetaTwo r/(thetaThree q*thetaThree r)
  let v := thetaFour q*thetaFour r/(thetaThree q*thetaThree r)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hab : a*b = u^4 := by
    rw [ha,hb,← mul_pow,div_mul_div_comm]
  have habc : (1-a)*(1-b) = v^4 := by
    rw [hac,hbc,← mul_pow,div_mul_div_comm]
  rw [hab,habc,fourth_root u hu,fourth_root v hv]
  dsimp only [u,v]
  rw [← add_div]
  apply (div_eq_iff (mul_ne_zero hq3.ne' hr3.ne')).2
  rw [one_mul]
  exact hth.symm

end RNotes.PartI.Chapter17.Entry_17_3_10


