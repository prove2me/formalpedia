-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_2_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T19:04:57.994819+00:00
-- url     : https://prove2.me/submissions/1bca401a-9904-4b3a-abb5-664022777276

import Definitions.hex_76.hex_c5.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaQuotient
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_9a.hex_1b.Def_RNotes_PartI_Chapter17_Entry_17_2_5
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_2_5`

Title: Eta quotient identity at n=7.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.2.5, p. 378, eq. (17.2.16).
Follows from: `RNotes.PartI.Chapter17.Entry_17_2_5.entry_17_2_5`. Proves statement def `RNotes.PartI.Chapter17.e17205` of Statements.lean, which is Entry 17.2.5 with u = set1u q = f q/(q^(1/6) f(q^5)), v = set1v q 7 = f(q^7)/(q^(7/6) f(q^35)); compared u, v and the equation term by term. Confidence high.
Difference: domain: the node is stated for complex w with Re w < 0 (q = exp w); the rnote statement is for real q with 0 < q < 1 only (real negative w = Real.log q). Non-real w needs an extra analytic-continuation step (both sides holomorphic on Re w < 0, Euler products nonvanishing there, identity theorem) that rnote does not provide.
Difference: definitions: ch17EtaQuotient w a b c = eulerF (exp (a w)) / (exp (c w) * eulerF (exp (b w))) with complex eulerF; rnote uses f q = (qPochhammerInfinity q q).re and real rpow q c. For real w = Real.log q these agree (Euler product real at real arguments, exp (c w) = q ^ c), so the node's u and v are the complex casts of rnote's real u and v (unchecked in Lean).
Difference: the equation itself is the same polynomial identity in u and v (same u, v prefactors and exponents).
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartIII.Chapter06
open UpperHalfPlane

private lemma entry17205_euler_eq (q : ℂ) :
    EtaProductPhase.eulerProduct q = eulerF q := by
  unfold EtaProductPhase.eulerProduct eulerF qPochInf
  apply tprod_congr
  intro n
  rw [pow_succ']

/-- The exponential coordinate w fixes the eta phase; no complex
fractional power or choice of logarithm is involved. -/
private lemma entry17205_eta_at_w (z w : ℂ)
    (hz : 2*(Real.pi : ℂ)*Complex.I*z = w) (d : ℝ) :
    ModularForm.eta ((d : ℂ)*z) =
      Complex.exp ((d : ℂ)*w/24)*eulerF (Complex.exp ((d : ℂ)*w)) := by
  have hp : (Real.pi : ℂ)*Complex.I*((d : ℂ)*z)/12 = (d : ℂ)*w/24 := by
    rw [← hz]
    ring
  have hq : 2*(Real.pi : ℂ)*Complex.I*((d : ℂ)*z) = (d : ℂ)*w := by
    rw [← hz]
    ring
  rw [EtaSTTransform.eta_eq_etaProduct, EtaProductPhase.etaProduct,
    EtaProductPhase.q, hp, hq, entry17205_euler_eq]

private lemma entry17205_eta_ratio (z w : ℂ)
    (hz : 2*(Real.pi : ℂ)*Complex.I*z = w) (a b c : ℝ)
    (hc : b = a+24*c) :
    ModularForm.eta ((a : ℂ)*z)/ModularForm.eta ((b : ℂ)*z) =
      ch17EtaQuotient w a b c := by
  have hcC : (b : ℂ) = (a : ℂ)+24*(c : ℂ) := by exact_mod_cast hc
  have hp : Complex.exp ((b : ℂ)*w/24) =
      Complex.exp ((a : ℂ)*w/24)*Complex.exp ((c : ℂ)*w) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hcC] <;> ring
  rw [entry17205_eta_at_w z w hz a, entry17205_eta_at_w z w hz b,
    hp, mul_assoc]
  unfold ch17EtaQuotient
  exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartIII.Chapter06
open UpperHalfPlane
theorem solution (w : ℂ) (hw : w.re < 0) :
    let u : ℂ := ch17EtaQuotient w 1 5 (1 / 6);
    let v : ℂ := ch17EtaQuotient w 7 35 (7 / 6);
    (((u * v) ^ 3) + ((5 / (u * v)) ^ 3)) = ((((-(((u / v) ^ 4) - ((v / u) ^ 4))) - (7 * (((u / v) ^ 3) + ((v / u) ^ 3)))) - (7 * (((u / v) ^ 2) - ((v / u) ^ 2)))) + (14 * ((u / v) + (v / u)))) := by
  let z : ℂ := ⟨w.im/(2*Real.pi), -w.re/(2*Real.pi)⟩
  have hz : 0 < z.im := by
    change 0 < -w.re/(2*Real.pi)
    exact div_pos (neg_pos.mpr hw) (mul_pos (by norm_num) Real.pi_pos)
  let τ : ℍ := ⟨z,hz⟩
  have hτ : 2*(Real.pi : ℂ)*Complex.I*(τ : ℂ) = w := by
    change 2*(Real.pi : ℂ)*Complex.I*z = w
    apply Complex.ext <;>
      simp [z, Complex.mul_re, Complex.mul_im] <;>
      field_simp [Real.pi_ne_zero] <;> ring
  have hu : ModularForm.eta (τ : ℂ)/ModularForm.eta (5*(τ : ℂ)) =
      ch17EtaQuotient w 1 5 (1/6) := by
    simpa only [Complex.ofReal_one, Complex.ofReal_ofNat, one_mul] using
      (entry17205_eta_ratio (τ : ℂ) w hτ 1 5 (1/6) (by norm_num))
  have hv : ModularForm.eta (7*(τ : ℂ))/ModularForm.eta (35*(τ : ℂ)) =
      ch17EtaQuotient w 7 35 (7/6) := by
    simpa only [Complex.ofReal_ofNat] using
      (entry17205_eta_ratio (τ : ℂ) w hτ 7 35 (7/6) (by norm_num))
  have h := RNotes.PartI.Chapter17.Entry_17_2_5.entry_17_2_5_eta τ
  dsimp only at h ⊢
  rw [hu,hv] at h
  exact h
