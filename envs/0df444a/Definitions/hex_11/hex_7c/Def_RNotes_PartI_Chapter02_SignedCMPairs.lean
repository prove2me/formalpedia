-- Prove2me | Definitions.hex_11.hex_7c.Def_RNotes_PartI_Chapter02_SignedCMPairs
-- name    : RNotes_PartI_Chapter02_SignedCMPairs
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:01:03.023111+00:00
-- url     : https://prove2.me/theorems/117c7853-0d93-5dbe-b12f-7e32ada76c6d
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.SignedCMPairs
-- statement:
--   Support module `RNotes.PartI.Chapter02.SignedCMPairs` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 58 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.SignedCMPairs of the rnote repository at 10f18208.

import Definitions.hex_a2.hex_7c.Def_RNotes_PartI_Chapter02_RRRealConvergence
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta
import Definitions.hex_d0.hex_74.Def_RNotes_PartI_Chapter02_RRQuinticProduct
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Definitions.hex_78.hex_71.Def_RNotes_PartI_Chapter17_Entry_17_3_11
import Definitions.hex_6b.hex_a6.Def_RNotes_PartI_Chapter02_AlgebraicReciprocity
import Definitions.hex_96.hex_56.Def_RNotes_PartI_Chapter02_SpecialValueReduction
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter02.SignedCMPairs

open Filter
open scoped Topology
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.AlgebraicReciprocity
  (q F A K F_pos K_pos F_inversion K_reciprocity)
open RNotes.PartI.Chapter03.RRThetaBridge
  (S_eq_rrUnit rrUnitR_cast rrUnitC qPochR_cast)
open RNotes.PartI.Chapter01.Entry_1_3_1_Products
  (U residueProduct)

private theorem fifthPow (x : ℝ) (hx : 0 < x) :
    (x^((1:ℝ)/5))^5 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

private theorem fifthRoot (x : ℝ) (hx : 0 < x) :
    (x^5)^((1:ℝ)/5) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

/-- The signed product defect, using the actual signed CF product bridge. -/
theorem signed_quintic (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    1/S x^5 - S x^5 = SpecialValueReduction.P x - 11 := by
  let t : ℝ := x^((1:ℝ)/5)
  have ht0 : 0 < t := Real.rpow_pos_of_pos h0 _
  have ht5 : t^5=x := fifthPow x h0
  have ht1 : t < 1 := by
    by_contra! hn
    have hp : (1:ℝ)^5 ≤ t^5 :=
      pow_le_pow_left₀ (by norm_num) hn 5
    rw [ht5] at hp
    norm_num at hp
    linarith
  let z : ℂ := -(t:ℂ)
  have hz : ‖z‖ < 1 := by
    simpa [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0] using ht1
  have hz0 : z ≠ 0 := by
    dsimp [z]
    exact neg_ne_zero.mpr (by exact_mod_cast ht0.ne')
  have hz5 : z^5 = -(x:ℂ) := by
    have hr : (-t)^5 = -x := by
      calc
        (-t)^5 = -(t^5) := by ring
        _ = _ := by rw [ht5]
    simpa only [z, Complex.ofReal_pow, Complex.ofReal_neg] using
      congrArg (fun v : ℝ => (v : ℂ)) hr
  have hz25 : z^25 = -((x^5:ℝ):ℂ) := by
    calc
      z^25=(z^5)^5 := by ring
      _ = -((x^5:ℝ):ℂ) := by rw [hz5]; push_cast; ring
  have hxabs : |-x| < 1 := by simpa [abs_of_pos h0] using h1
  have hrr : (S x:ℂ) = (t:ℂ)*U (-(x:ℂ)) := by
    rw [S_eq_rrUnit x h0 h1, Complex.ofReal_mul,
      rrUnitR_cast (-x) hxabs]
    simp only [Complex.ofReal_neg, U, residueProduct, pow_one, rrUnitC]
    rfl
  have hw : z*U (z^5) = -(S x:ℂ) := by
    rw [hz5,hrr]
    dsimp [z]
    ring
  have he (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
      (f y:ℂ) = RNotes.eulerFunction (-(y:ℂ)) := by
    have hy : |-y| < 1 := by simpa [abs_of_pos hy0] using hy1
    simpa only [f,RNotes.eulerFunction,Complex.ofReal_neg] using
      qPochR_cast (-y) (-y) hy
  have h5 : x^5 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h := RRQuinticProduct.rr_quintic_product_mul_pow z hz hz0
  rw [hw,hz5,hz25,← he x h0 h1,
    ← he (x^5) (pow_pos h0 5) h5] at h
  have hneg : (-(S x:ℂ))^5 = -((S x:ℂ)^5) := by ring
  rw [hneg] at h
  simp only [neg_mul,div_neg,sub_neg_eq_add] at h
  have hc : 1/(S x:ℂ)^5 - (S x:ℂ)^5 =
      (f x:ℂ)^6/((x:ℂ)*(f (x^5):ℂ)^6)-11 := by
    linear_combination -h
  unfold SpecialValueReduction.P
  exact_mod_cast hc

theorem nome_pos (a : ℝ) : 0 < q a := Real.exp_pos _

theorem nome_lt_one (a : ℝ) (ha : 0 < a) : q a < 1 := by
  unfold q
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) ha)

/-- Match the eta normalization to the signed quintic Euler quotient. -/
theorem K_eq_P (a : ℝ) (ha : 0 < a) :
    K a = SpecialValueReduction.P (q a) := by
  have hq5 : q (5*a)=q a^5 := by
    unfold q
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hF (b : ℝ) : F b^6 =
      Real.exp (-Real.pi*b/4)*f (q b)^6 := by
    have he : Real.exp (-Real.pi*b/24)^6 =
        Real.exp (-Real.pi*b/4) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    unfold F
    rw [mul_pow,he]
  have he : Real.exp (-Real.pi*(5*a)/4) =
      q a*Real.exp (-Real.pi*a/4) := by
    unfold q
    rw [← Real.exp_add]
    congr 1
    ring
  have hq0 := nome_pos a
  have hq1 := nome_lt_one a ha
  have hf5 : f (q a^5) ≠ 0 :=
    (SpecialValueReduction.f_pos _ (pow_pos hq0 5)
      (pow_lt_one₀ hq0.le hq1 (by decide))).ne'
  unfold K A SpecialValueReduction.P
  rw [div_pow,hF a,hF (5*a),he,hq5]
  field_simp [hf5,hq0.ne',Real.exp_ne_zero _] <;> ring

noncomputable def Pm (m a : ℝ) : ℝ := F a / F (m*a)
noncomputable def Qm (m a : ℝ) : ℝ := F (5*a) / F (5*(m*a))
noncomputable def Y (m a : ℝ) : ℝ := Qm m a / Pm m a

/-- Exact real modular equations, still to be supplied by E35/E57. -/
def M35At (a : ℝ) : Prop :=
  (Pm 3 a*Qm 3 a)^2 + 9/(Pm 3 a*Qm 3 a)^2 =
    Y 3 a^3 - 1/Y 3 a^3 + 5

def M57At (a : ℝ) : Prop :=
  (Pm 7 a*Qm 7 a)^2 + 5 + 49/(Pm 7 a*Qm 7 a)^2 =
    Y 7 a^3 + 5*Y 7 a^2 + 5/Y 7 a^2 - 1/Y 7 a^3

noncomputable def cmBase (m : ℝ) : ℝ := 1/Real.sqrt (5*m)

theorem cmBase_data (m : ℝ) (hm : 0 < m) :
    0 < cmBase m ∧
    5*m*(cmBase m)^2 = 1 ∧
    m*cmBase m = Real.sqrt (m/5) := by
  have hs : 0 < Real.sqrt (5*m) := Real.sqrt_pos.2 (by positivity)
  have hs2 := Real.sq_sqrt (show 0 ≤ 5*m by positivity)
  have ha : 0 < cmBase m := one_div_pos.mpr hs
  have hcm : 5*m*(cmBase m)^2=1 := by
    unfold cmBase
    field_simp [hs.ne'] <;> nlinarith only [hs2]
  have hsq : (m*cmBase m)^2 = (Real.sqrt (m/5))^2 := by
    rw [Real.sq_sqrt (by positivity)]
    linear_combination (m/5)*hcm
  have hf :
      (m*cmBase m-Real.sqrt (m/5)) *
      (m*cmBase m+Real.sqrt (m/5)) = 0 := by
    linear_combination hsq
  have hp : 0 < m*cmBase m+Real.sqrt (m/5) :=
    add_pos_of_pos_of_nonneg (mul_pos hm ha) (Real.sqrt_nonneg _)
  exact ⟨ha,hcm,sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hp.ne')⟩

private theorem cm_data (m a : ℝ) (hm : 0 < m) (ha : 0 < a)
    (hc : 5*m*a^2=1) :
    0 < Y m a ∧ (Pm m a*Qm m a)^2=m ∧
    K (m*a)=5*Real.sqrt 5*Y m a^3 ∧ K a*K (m*a)=125 := by
  let g := Real.sqrt (5:ℝ)
  have hg : 0 < g := Real.sqrt_pos.2 (by norm_num)
  have hg2 : g^2=5 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsa : (Real.sqrt a)^2=a := Real.sq_sqrt ha.le
  have hb : m*a=1/(5*a) := by
    apply (eq_div_iff (by positivity)).2
    nlinarith only [hc]
  have hb5 : 5*(m*a)=1/a := by
    apply (eq_div_iff ha.ne').2
    nlinarith only [hc]
  have hF1 : 0 < F a := F_pos ha
  have hF5 : 0 < F (5*a) := F_pos (by positivity)
  have hFb : F (m*a)=g*Real.sqrt a*F (5*a) := by
    rw [hb,F_inversion (5*a) (by positivity)]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5)]
  have hF5b : F (5*(m*a))=Real.sqrt a*F a := by
    rw [hb5,F_inversion a ha]
  have hYpos : 0 < Y m a := by
    unfold Y Pm Qm
    exact div_pos
      (div_pos hF5 (F_pos (by positivity)))
      (div_pos hF1 (F_pos (by positivity)))
  have hPQ : Pm m a*Qm m a=1/(g*a) := by
    unfold Pm Qm
    rw [hFb,hF5b]
    calc
      _ = 1/(g*(Real.sqrt a)^2) := by
        field_simp [hg.ne',hs.ne',hF1.ne',hF5.ne'] <;> ring
      _ = _ := by rw [hsa]
  have hPQ2 : (Pm m a*Qm m a)^2=m := by
    rw [hPQ,div_pow,one_pow,mul_pow,hg2]
    apply (div_eq_iff (by positivity)).2
    nlinarith only [hc]
  have hY : Y m a=g*(F (5*a)/F a)^2 := by
    unfold Y Pm Qm
    rw [hFb,hF5b]
    field_simp [hg.ne',hs.ne',hF1.ne',hF5.ne'] <;> ring
  have hA : A (m*a)=g*(F (5*a)/F a) := by
    unfold A
    rw [hFb,hF5b]
    field_simp [hs.ne',hF1.ne'] <;> ring
  have hg3 : g^3=5*g := by calc
    _ = g^2*g := by ring
    _ = _ := by rw [hg2]
  have hg6 : g^6=125 := by
    rw [show (6:ℕ)=2*3 by decide,pow_mul,hg2]
    norm_num
  have hK : K (m*a)=5*g*Y m a^3 := by
    rw [K,hA,hY]
    calc
      _ = 125*(F (5*a)/F a)^6 := by rw [mul_pow,hg6]
      _ = 5*g*(g*(F (5*a)/F a)^2)^3 := by
        rw [mul_pow,hg3]
        calc
          _ = 25*g^2*(F (5*a)/F a)^6 := by rw [hg2]; ring
          _ = _ := by ring
  have hrec : K a*K (m*a)=125 := by rw [hb,K_reciprocity a ha]
  exact ⟨hYpos,hPQ2,hK,hrec⟩

theorem sqrt5_bounds : 1 < Real.sqrt (5:ℝ) ∧
    Real.sqrt (5:ℝ) < 5/2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg (5:ℝ)
  constructor
  · by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 1+Real.sqrt (5:ℝ) by positivity)
    nlinarith only [hs,hp]
  · by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ Real.sqrt (5:ℝ)+5/2 by positivity)
    nlinarith only [hs,hp]

private theorem positive_gold (x : ℝ) (hx : 0 < x)
    (h : x-1/x=1) : x=(1+Real.sqrt 5)/2 := by
  let g : ℝ := (1+Real.sqrt 5)/2
  have hdiv : 1/x=x-1 := by linarith only [h]
  have hp : x^2-x-1=0 := by
    have he := (div_eq_iff hx.ne').mp hdiv
    nlinarith only [he]
  have hg : g^2-g-1=0 := by
    dsimp [g]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hf : (x-g)*(x+g-1)=0 := by linear_combination hp-hg
  have hp2 : 0 < x+g-1 := by
    dsimp [g]
    linarith [sqrt5_bounds.1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hp2.ne')

private theorem S_fifth_small (x : ℝ) (h0 : 0 < x) (h1 : x < 1)
    (h8 : x ≤ 1/8) : S x^5 < 1 := by
  obtain ⟨ht,hs⟩ := RRRealConvergence.srApprox_tendsto_S x h0 h1
  have hu : S x ≤ x^((1:ℝ)/5)/(1-x) :=
    le_of_tendsto ht
      (Eventually.of_forall (fun n =>
        (RRRealConvergence.srApprox_bounds x h0 h1 n).2))
  have h5 := pow_le_pow_left₀ hs.le hu 5
  rw [div_pow,fifthPow x h0] at h5
  have hd : (7/8:ℝ)^5 ≤ (1-x)^5 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 5
  calc
    S x^5 ≤ x/(1-x)^5 := h5
    _ ≤ (1/8:ℝ)/(1-x)^5 :=
      div_le_div_of_nonneg_right h8 (by positivity)
    _ ≤ (1/8:ℝ)/(7/8)^5 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
    _ < 1 := by norm_num

/-- The discriminant-15 pair, conditional only on the real M35 equation
    and the imported existing producers. -/
theorem K_pair15 (hM : M35At (cmBase 3)) :
    K (cmBase 3)=(25-5*Real.sqrt 5)/2 ∧
    K (3*cmBase 3)=(25+5*Real.sqrt 5)/2 := by
  let a := cmBase 3
  obtain ⟨ha,hcm,_⟩ := cmBase_data 3 (by norm_num)
  obtain ⟨hy,hpq,hK,hrec⟩ := cm_data 3 a (by norm_num) ha hcm
  change (Pm 3 a*Qm 3 a)^2 + 9/(Pm 3 a*Qm 3 a)^2 =
    Y 3 a^3-1/Y 3 a^3+5 at hM
  rw [hpq] at hM
  norm_num at hM
  have hgold : Y 3 a^3=(1+Real.sqrt 5)/2 :=
    positive_gold _ (pow_pos hy 3) (by
      simp only [one_div]
      linarith only [hM])
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hb : K (3*a)=(25+5*Real.sqrt 5)/2 := by
    rw [hK,hgold]
    nlinarith only [h2]
  have hc : ((25-5*Real.sqrt 5)/2)*((25+5*Real.sqrt 5)/2)=125 := by
    nlinarith only [h2]
  have hb0 := (K_pos (show 0 < 3*a by positivity)).ne'
  have hf : K a=(25-5*Real.sqrt 5)/2 := by
    apply mul_right_cancel₀ hb0
    rw [hrec,hb]
    exact hc.symm
  exact ⟨hf,hb⟩

/-- The discriminant-35 pair, with rigorous exclusion of the second root. -/
theorem K_pair35 (hM : M57At (cmBase 7)) :
    K (cmBase 7)=25-10*Real.sqrt 5 ∧
    K (7*cmBase 7)=25+10*Real.sqrt 5 := by
  let a := cmBase 7
  obtain ⟨ha,hcm,hbname⟩ := cmBase_data 7 (by norm_num)
  obtain ⟨hy,hpq,hK,hrec⟩ := cm_data 7 a (by norm_num) ha hcm
  have hbpos : 0 < 7*a := by positivity
  have hq8 : q (7*a) ≤ 1/8 := by
    change q (7*cmBase 7) ≤ 1/8
    rw [hbname]
    exact (SpecialValueReduction.nome_small 7 (by norm_num)).2
  have hs5 := S_fifth_small (q (7*a)) (nome_pos _) (nome_lt_one _ hbpos) hq8
  have hs := (RRRealConvergence.srApprox_tendsto_S
    (q (7*a)) (nome_pos _) (nome_lt_one _ hbpos)).2
  have hRR := signed_quintic (q (7*a)) (nome_pos _) (nome_lt_one _ hbpos)
  rw [← K_eq_P (7*a) hbpos] at hRR
  have hinv : 1 < 1/S (q (7*a))^5 :=
    (lt_div_iff₀ (pow_pos hs 5)).2 (by simpa using hs5)
  have hbig : 11 < K (7*a) := by linarith only [hRR,hs5,hinv]
  change (Pm 7 a*Qm 7 a)^2 + 5 + 49/(Pm 7 a*Qm 7 a)^2 =
    Y 7 a^3+5*Y 7 a^2+5/Y 7 a^2-1/Y 7 a^3 at hM
  rw [hpq] at hM
  norm_num at hM
  let y := Y 7 a
  have hy0 : 0 < y := hy
  have hf : (y-1/y-1)*(y-1/y+3)^2=0 := by
    calc
      _ = y^3+5*y^2+5/y^2-1/y^3-19 := by
        field_simp [hy0.ne'] <;> ring
      _ = 0 := by
        dsimp [y]
        simp only [one_div]
        linarith only [hM]
  have hgold : y=(1+Real.sqrt 5)/2 := by
    rcases mul_eq_zero.mp hf with hgood | hbad
    · exact positive_gold y hy0 (by linarith only [hgood])
    · have hbad' : y-1/y+3=0 :=
        (eq_zero_of_pow_eq_zero hbad)
      have hh : 3 < 1/y := by linarith only [hbad',hy0]
      have hlt : y < 1/3 := by
        have hh' := (lt_div_iff₀ hy0).mp hh
        linarith only [hh']
      have hle3 : y^3 ≤ (1/3:ℝ)^3 :=
        pow_le_pow_left₀ hy0.le hlt.le 3
      have hg3 : Real.sqrt (5:ℝ) ≤ 3 := by
        linarith [sqrt5_bounds.2]
      have hsmall : K (7*a) ≤ 15*(1/3:ℝ)^3 := by
        rw [hK]
        change 5*Real.sqrt 5*y^3 ≤ _
        have hc : 5*Real.sqrt 5 ≤ (15:ℝ) := by linarith only [hg3]
        calc
          _ ≤ 15*y^3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hy0.le 3)
          _ ≤ _ := mul_le_mul_of_nonneg_left hle3 (by norm_num : (0:ℝ) ≤ 15)
      norm_num at hsmall
      exfalso
      linarith only [hsmall,hbig]
  have hg2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hg3 : (Real.sqrt (5:ℝ))^3=5*Real.sqrt 5 := by
    calc
      _ = (Real.sqrt (5:ℝ))^2*Real.sqrt 5 := by ring
      _ = _ := by rw [hg2]
  have hgold3 : y^3=2+Real.sqrt 5 := by
    rw [hgold]
    nlinarith only [hg2,hg3]
  have hb : K (7*a)=25+10*Real.sqrt 5 := by
    rw [hK]
    change 5*Real.sqrt 5*y^3 = _
    rw [hgold3]
    nlinarith only [hg2]
  have hc : (25-10*Real.sqrt 5)*(25+10*Real.sqrt 5)=125 := by
    nlinarith only [hg2]
  have hf : K a=25-10*Real.sqrt 5 := by
    apply mul_right_cancel₀ (K_pos hbpos).ne'
    rw [hrec,hb]
    exact hc.symm
  exact ⟨hf,hb⟩

/-- Universal radical extraction, with the discriminant supplied explicitly
    rather than guessed by symbolic simplification. -/
theorem S_radical_of_K (a u D : ℝ) (ha : 0 < a)
    (hk : K a=11-2*u) (hD : 0 ≤ D)
    (hD2 : D^2=u^2+1) :
    S (q a)=(u+D)^((1:ℝ)/5) := by
  have h0 := nome_pos a
  have h1 := nome_lt_one a ha
  have hs := (RRRealConvergence.srApprox_tendsto_S (q a) h0 h1).2
  have hRR := signed_quintic (q a) h0 h1
  rw [← K_eq_P a ha,hk] at hRR
  have hdiv : 1/S (q a)^5 = S (q a)^5-2*u := by
    linarith only [hRR]
  have hquad : (S (q a)^5)^2-2*u*S (q a)^5-1=0 := by
    have hh := (div_eq_iff (pow_pos hs 5).ne').mp hdiv
    nlinarith only [hh]
  have hw := SpecialValueReduction.positive_quad_root
    u (S (q a)^5) (pow_pos hs 5) hquad
  have hd : Real.sqrt (u^2+1)=D := by
    rw [← hD2,Real.sqrt_sq hD]
  rw [hd] at hw
  calc
    S (q a) = (S (q a)^5)^((1:ℝ)/5) := (fifthRoot _ hs).symm
    _ = _ := by rw [hw]


/-- Signed specialization of the already proved complex cubic RR identity.
The fifth-root normalization uses only positive real roots. -/
private theorem signed_cubic15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    ((S z)^3 - S (z^3)) * (1 + S z * (S (z^3))^3) =
      3 * (S z)^2 * (S (z^3))^2 := by
  let t : ℝ := z^((1:ℝ)/5)
  let u := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR (-z)
  let v := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR (-(z^3))
  have ht0 : 0 < t := Real.rpow_pos_of_pos hz0 _
  have ht5 : t^5 = z := fifthPow z hz0
  have hz30 : 0 < z^3 := pow_pos hz0 3
  have hz31 : z^3 < 1 := pow_lt_one₀ hz0.le hz1 (by decide)
  have hzabs : |-z| < 1 := by simpa [abs_of_pos hz0] using hz1
  have hz3abs : |-(z^3)| < 1 := by simpa [abs_of_pos hz30] using hz31
  have hnorm : ‖((-z : ℝ) : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hzabs
  have hzero : ((-z : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (neg_ne_zero.mpr hz0.ne')
  have h := RNotes.PartI.Chapter03.RRDegreeThreeTheta.degreeThree_unitC
    ((-z : ℝ) : ℂ) hzero hnorm
  dsimp only at h
  have huc : (u : ℂ) = rrUnitC ((-z : ℝ) : ℂ) :=
    rrUnitR_cast (-z) hzabs
  have hcast : ((-(z^3) : ℝ) : ℂ) = (((-z : ℝ) : ℂ)^3) := by
    push_cast <;> ring
  have hvc : (v : ℂ) = rrUnitC (((-z : ℝ) : ℂ)^3) := by
    rw [← hcast]
    exact rrUnitR_cast (-(z^3)) hz3abs
  rw [← huc, ← hvc] at h
  have hreal : (v-u^3)*(1+(-z)^2*u*v^3)=3*(-z)*u^2*v^2 := by
    exact_mod_cast h
  have ht35 : (t^3)^5 = z^3 := by
    calc
      _ = (t^5)^3 := by ring
      _ = _ := by rw [ht5]
  have hroot : (z^3)^((1:ℝ)/5) = t^3 := by
    rw [← ht35]
    exact fifthRoot (t^3) (pow_pos ht0 3)
  have hu : S z = t*u := S_eq_rrUnit z hz0 hz1
  have hv : S (z^3) = t^3*v := by
    rw [S_eq_rrUnit (z^3) hz30 hz31, hroot]
  rw [neg_sq, ← ht5] at hreal
  rw [hu,hv]
  linear_combination -(t^3)*hreal

/-- Algebraic elimination at discriminant 15.  The cubic relation and the
positive reciprocal quintic defects force their trace to equal 25.
The unwanted branch has negative trace and is excluded by positivity. -/
private theorem cubic_trace15 (x y k l : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hk0 : 0 < k) (hl0 : 0 < l)
    (hcub : (x^3-y)*(1+x*y^3)=3*x^2*y^2)
    (hk : k=11+1/x^5-x^5) (hl : l=11+1/y^5-y^5)
    (hprod : k*l=125) :
    k+l=25 := by
  let p := x^2*y
  let r := x/y^2
  have hp0 : p ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx.ne') hy.ne'
  have hr0 : r ≠ 0 := div_ne_zero hx.ne' (pow_ne_zero 2 hy.ne')
  let A := p-1/p
  let B := r-1/r
  let C := p+1/p
  let D := r+1/r
  have hAB : A+B=3 := by
    calc
      _ = ((x^3-y)*(1+x*y^3))/(x^2*y^2) := by
        dsimp only [A,B,p,r]
        field_simp [hx.ne',hy.ne'] <;> ring
      _ = 3 := by
        rw [hcub]
        field_simp [hx.ne',hy.ne'] <;> ring
  have hx5 : x^5=p^2*r := by
    dsimp only [p,r]
    field_simp [hy.ne'] <;> ring
  have hy5 : y^5=p/r^2 := by
    dsimp only [p,r]
    field_simp [hx.ne',hy.ne'] <;> ring
  have hC2 : C^2=A^2+4 := by
    dsimp only [C,A]
    field_simp [hp0] <;> ring
  have hD2 : D^2=B^2+4 := by
    dsimp only [D,B]
    field_simp [hr0] <;> ring
  have hX : 2*(11-k)=A*C*D+(A^2+2)*B := by
    rw [hk,hx5]
    dsimp only [A,B,C,D]
    field_simp [hp0,hr0] <;> ring
  have hY : 2*(11-l)=A*(B^2+2)-C*B*D := by
    rw [hl,hy5]
    dsimp only [A,B,C,D]
    field_simp [hp0,hr0] <;> ring
  let t := A*B
  let d := A-B
  let c := C*D
  have hd2 : d^2=9-4*t := by
    dsimp only [d,t]
    linear_combination (A+B+3)*hAB
  have hc2 : c^2=t^2-8*t+52 := by
    dsimp only [c,t]
    rw [mul_pow,hC2,hD2]
    linear_combination 4*(A+B+3)*hAB
  have hsum : 2*(k+l)=38-3*t-d*c := by
    dsimp only [t,d,c]
    linear_combination -hX-hY-(A*B+2)*hAB
  have hdiff : 2*(l-k)=3*c+d*(t-2) := by
    dsimp only [t,d,c]
    linear_combination hX-hY+C*D*hAB
  have hscaled : (38-3*t-d*c)^2-(3*c+d*(t-2))^2=2000 := by
    calc
      _ = (2*(k+l))^2-(2*(l-k))^2 := by rw [hsum,hdiff]
      _ = _ := by linear_combination 16*hprod
  have hdc : 4*d*c=t^2-24*t-37 := by
    linear_combination (-1/16:ℝ)*hscaled +
      ((c^2-(t-2)^2)/16)*hd2 - (t/4)*hc2
  have hsq : (t^2-24*t-37)^2=16*(9-4*t)*(t^2-8*t+52) := by
    calc
      _ = (4*d*c)^2 := by rw [hdc]
      _ = 16*d^2*c^2 := by ring
      _ = _ := by rw [hd2,hc2]
  have hf : (t-1)*(t+29)*(t^2-12*t+211)=0 := by
    linear_combination hsq
  have hpos : 0 < t^2-12*t+211 := by
    nlinarith only [sq_nonneg (t-6)]
  have hpair : (t-1)*(t+29)=0 :=
    (mul_eq_zero.mp hf).resolve_right hpos.ne'
  have ht1 : t=1 := by
    rcases mul_eq_zero.mp hpair with ht | ht
    · exact sub_eq_zero.mp ht
    · have ht' : t = -29 := by linarith only [ht]
      have hdc' : d*c=375 := by
        rw [ht'] at hdc
        linarith only [hdc]
      rw [ht',hdc'] at hsum
      linarith only [hsum,hk0,hl0]
  rw [ht1] at hdc hsum
  have hdc' : d*c = -15 := by linarith only [hdc]
  rw [hdc'] at hsum
  linarith only [hsum]

/-- A coarse rational bound suffices to select the correct positive root.
We use exp(9/4) >= (9/8)^18 > 8, not a numerical oracle. -/
private theorem nome_cm_three_small : q (3*cmBase 3) ≤ 1/8 := by
  rw [(cmBase_data 3 (by norm_num)).2.2]
  have hs : (3/4:ℝ) ≤ Real.sqrt (3/5) := by
    by_contra! hh
    have hp := mul_nonneg (sub_nonneg.mpr hh.le)
      (show (0:ℝ) ≤ 3/4+Real.sqrt (3/5) by positivity)
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/5),hp]
  have hp : (9/4:ℝ) ≤ Real.pi*Real.sqrt (3/5) := by
    calc
      _ = 3*(3/4) := by norm_num
      _ ≤ _ := mul_le_mul Real.pi_gt_three.le hs (by norm_num) Real.pi_pos.le
  have he : (9/8:ℝ) ≤ Real.exp (1/8) := by
    linarith only [Real.add_one_le_exp (1/8:ℝ)]
  have hexp : (8:ℝ) ≤ Real.exp (Real.pi*Real.sqrt (3/5)) := by
    calc
      _ ≤ (9/8:ℝ)^18 := by norm_num
      _ ≤ (Real.exp (1/8))^18 := pow_le_pow_left₀ (by norm_num) he 18
      _ = Real.exp (9/4) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr hp
  unfold q
  rw [neg_mul,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith only [hexp]

/-- The exact M35 equation at the discriminant-15 CM point.
This proof uses the signed degree-three RR identity, quintic product
identity and eta inversion. It does not use an assumed modular equation,
a special-value premise, an eta-quotient modularity theorem, or Sturm. -/
theorem M35At_cmBase3 : M35At (cmBase 3) := by
  let a := cmBase 3
  obtain ⟨ha,hcm,_⟩ := cmBase_data 3 (by norm_num)
  obtain ⟨hy,hpq,hK,hrec⟩ := cm_data 3 a (by norm_num) ha hcm
  have hb : 0 < 3*a := by positivity
  have hq0 := nome_pos a
  have hq1 := nome_lt_one a ha
  have hqb0 := nome_pos (3*a)
  have hqb1 := nome_lt_one (3*a) hb
  have hq3 : q (3*a)=q a^3 := by
    unfold q
    rw [← Real.exp_nat_mul]
    congr 1 <;> ring
  have hcub := signed_cubic15 (q a) hq0 hq1
  rw [← hq3] at hcub
  have hs := (RRRealConvergence.srApprox_tendsto_S (q a) hq0 hq1).2
  have ht := (RRRealConvergence.srApprox_tendsto_S (q (3*a)) hqb0 hqb1).2
  have hRRa := signed_quintic (q a) hq0 hq1
  have hRRb := signed_quintic (q (3*a)) hqb0 hqb1
  rw [← K_eq_P a ha] at hRRa
  rw [← K_eq_P (3*a) hb] at hRRb
  have hka : K a=11+1/(S (q a))^5-(S (q a))^5 := by
    linarith only [hRRa]
  have hkb : K (3*a)=11+1/(S (q (3*a)))^5-(S (q (3*a)))^5 := by
    linarith only [hRRb]
  have htrace : K a+K (3*a)=25 :=
    cubic_trace15 _ _ _ _ hs ht (K_pos ha) (K_pos hb) hcub hka hkb hrec
  have hsmall : (S (q (3*a)))^5 < 1 :=
    S_fifth_small _ hqb0 hqb1 nome_cm_three_small
  have hinv : 1 < 1/(S (q (3*a)))^5 :=
    (lt_div_iff₀ (pow_pos ht 5)).2 (by simpa only [one_mul] using hsmall)
  have hbig : 11 < K (3*a) := by linarith only [hRRb,hsmall,hinv]
  have hg2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hg0 : 0 < Real.sqrt (5:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hquad : (K (3*a))^2-25*K (3*a)+125=0 := by
    linear_combination K (3*a)*htrace-hrec
  have hfac :
      (K (3*a)-(25-5*Real.sqrt 5)/2)*
      (K (3*a)-(25+5*Real.sqrt 5)/2)=0 := by
    linear_combination hquad-(25/4:ℝ)*hg2
  have hne : K (3*a)-(25-5*Real.sqrt 5)/2 ≠ 0 :=
    ne_of_gt (by linarith only [hbig,sqrt5_bounds.1])
  have hplus : K (3*a)=(25+5*Real.sqrt 5)/2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
  have hmult : (5*Real.sqrt 5)*(Y 3 a^3-(1+Real.sqrt 5)/2)=0 := by
    linear_combination hplus-hK-(5/2:ℝ)*hg2
  have hgold : Y 3 a^3=(1+Real.sqrt 5)/2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmult).resolve_left
      (mul_ne_zero (by norm_num) hg0.ne'))
  have hig : 1/((1+Real.sqrt (5:ℝ))/2)=(Real.sqrt 5-1)/2 := by
    apply (div_eq_iff (by positivity)).2
    nlinarith only [hg2]
  change (Pm 3 a*Qm 3 a)^2+9/(Pm 3 a*Qm 3 a)^2 =
    Y 3 a^3-1/Y 3 a^3+5
  rw [hpq,hgold,hig]
  ring


/-! ## Discriminant 35 via the degree-five and degree-seven theta relations

The degree-five product theorem is applied at both signs of the nome.
The degree-seven equation is applied at the pair a, 7a, where
7a = 1/(5a). Imaginary transformation then relates the latter theta
constants to those at 5a. No finite Sturm test is used. -/

open RNotes.PartI.Chapter02.AlgebraicReciprocity (H H_pos)
open RNotes.PartI.Chapter05.ThetaConstants
  (thetaTwo thetaThree thetaFour thetaModulus thetaComplement ratioNome
    theta_constants_pos theta_quartic theta_modulus_properties
    theta_imaginary_transform thetaTwo_product thetaThree_product thetaFour_product
    realQPoch)
open RNotes.PartI.Chapter05.ClassInvariantDefs (completeEllipticK compl)
open RNotes.PartI.Chapter05.ClassInvariantBridge (thetaModulus_period_ratio)
open RNotes.PartI.Chapter02.RRClassInvariantCore (Bc Cc uc vc mod5_product_complex)

private noncomputable def e57 (u : ℝ) := qPochR (u^2) (u^2)
private noncomputable def c57 (u : ℝ) := qPochR (-u) (u^2)

private theorem absPow57 (u : ℝ) (hu : |u| < 1) (n : ℕ) (hn : n ≠ 0) :
    |u^n| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg u) hu hn

private theorem nomePow57 (a : ℝ) (n : ℕ) : q ((n:ℝ)*a)=q a^n := by
  unfold q
  rw [← Real.exp_nat_mul]
  congr 1 <;> ring

private theorem realPoch57 (u v : ℝ) (hv : |v| < 1) :
    realQPoch u v = qPochR u v := by
  have h := qPochR_cast u v hv
  change (qPochR u v:ℂ)=RNotes.qPochhammerInfinity (u:ℂ) (v:ℂ) at h
  have hh := congrArg Complex.re h
  simpa only [realQPoch,Complex.ofReal_re] using hh.symm

private theorem e57_pos (u : ℝ) (hu : |u| < 1) : 0 < e57 u :=
  qPochR_pos _ _ (absPow57 u hu 2 (by decide)) (absPow57 u hu 2 (by decide))

private theorem c57_pos (u : ℝ) (hu : |u| < 1) : 0 < c57 u :=
  qPochR_pos _ _ (by simpa only [abs_neg] using hu) (absPow57 u hu 2 (by decide))

private theorem m57_product_both_signs (u : ℝ) (hu : |u| < 1) (hu0 : u ≠ 0) :
    let U := e57 u / e57 (u^5)
    let V := c57 u / c57 (u^5)
    U^4*V^4-U^2+u*U^2*V^6-5*u*V^2=0 := by
  dsimp only
  let U := e57 u/e57 (u^5)
  let V := c57 u/c57 (u^5)
  change U^4*V^4-U^2+u*U^2*V^6-5*u*V^2=0
  have hu5 := absPow57 u hu 5 (by decide)
  have he (v : ℝ) (hv : |v| < 1) : (e57 v:ℂ)=Bc (v:ℂ) := by
    unfold e57 Bc
    have hh := qPochR_cast (v^2) (v^2) (absPow57 v hv 2 (by decide))
    change (qPochR (v^2) (v^2):ℂ) =
      RNotes.qPochhammerInfinity ((v^2:ℝ):ℂ) ((v^2:ℝ):ℂ) at hh
    simpa only [Complex.ofReal_pow] using hh
  have hc (v : ℝ) (hv : |v| < 1) : (c57 v:ℂ)=Cc (v:ℂ) := by
    unfold c57 Cc
    simpa only [Complex.ofReal_pow,Complex.ofReal_neg] using
      qPochR_cast (-v) (v^2) (absPow57 v hv 2 (by decide))
  have hU : (U:ℂ)=uc (u:ℂ) := by
    dsimp only [U,uc]
    rw [Complex.ofReal_div,he u hu,he (u^5) hu5,Complex.ofReal_pow]
  have hV : (V:ℂ)=vc (u:ℂ) := by
    dsimp only [V,vc]
    rw [Complex.ofReal_div,hc u hu,hc (u^5) hu5,Complex.ofReal_pow]
  have hz : ‖(u:ℂ)‖ < 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hu
  have hz0 : (u:ℂ) ≠ 0 := by exact_mod_cast hu0
  have h := mod5_product_complex (u:ℂ) hz hz0
  rw [← hU,← hV] at h
  exact_mod_cast h

private theorem m57_theta_products (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    thetaTwo u=2*u^((1:ℝ)/4)*e57 u*qPochR (-(u^2)) (u^2)^2 ∧
    thetaThree u=e57 u*c57 u^2 ∧
    thetaFour u=e57 u*c57 (-u)^2 := by
  have hu : |u| < 1 := by simpa only [abs_of_pos hu0] using hu1
  have h2 := absPow57 u hu 2 (by decide)
  refine ⟨?_,?_,?_⟩
  · rw [thetaTwo_product u hu0 hu1,realPoch57 _ _ h2,realPoch57 _ _ h2] <;> rfl
  · rw [thetaThree_product u hu0 hu1,realPoch57 _ _ h2,realPoch57 _ _ h2] <;> rfl
  · rw [thetaFour_product u hu0 hu1,realPoch57 _ _ h2,realPoch57 _ _ h2]
    simp only [e57,c57,neg_neg,neg_sq]

private theorem m57_H (a : ℝ) :
    H a=Real.exp (-Real.pi*a/12)*e57 (q a) := by
  unfold H
  have hq : q (2*a)=q a^2 := nomePow57 a 2
  rw [hq] <;> rfl

private theorem m57_eta_theta (a : ℝ) (ha : 0 < a) :
    F a^2=thetaThree (q a)*H a ∧
    thetaTwo (q a)*thetaThree (q a)*thetaFour (q a)=2*H a^3 := by
  let u := q a
  have hu0 : 0 < u := nome_pos a
  have hu1 : u < 1 := nome_lt_one a ha
  have hu : |u| < 1 := by simpa only [abs_of_pos hu0] using hu1
  have h2 := absPow57 u hu 2 (by decide)
  obtain ⟨ht2,ht3,ht4⟩ := m57_theta_products u hu0 hu1
  have hf : F a=Real.exp (-Real.pi*a/24)*(c57 u*e57 u) := by
    unfold F f
    change Real.exp (-Real.pi*a/24)*qPochR (-u) (-u)=_
    have hs := qPochR_self_even_odd (-u) (by simpa only [abs_neg] using hu)
    rw [neg_sq] at hs
    rw [hs] <;> rfl
  have hh : H a=Real.exp (-Real.pi*a/12)*e57 u := m57_H a
  have hsq : Real.exp (-Real.pi*a/24)^2=Real.exp (-Real.pi*a/12) := by
    rw [← Real.exp_nat_mul]
    congr 1 <;> ring
  have hcu : Real.exp (-Real.pi*a/12)^3=Real.exp (-Real.pi*a/4) := by
    rw [← Real.exp_nat_mul]
    congr 1 <;> ring
  have hr : u^((1:ℝ)/4)=Real.exp (-Real.pi*a/4) := by
    rw [Real.rpow_def_of_pos hu0]
    dsimp only [u,q]
    rw [Real.log_exp]
    congr 1 <;> ring
  have hUV : c57 u*c57 (-u)=qPochR (u^2) ((u^2)^2) := by
    unfold c57
    rw [neg_neg,neg_sq]
    have hn : ‖(u:ℂ)^2‖ < 1 := by
      rw [← Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs]
      exact h2
    have h := RNotes.qPochhammerInfinity_mul_neg (u:ℂ) ((u:ℂ)^2) hn
    apply Complex.ofReal_injective
    have h4 := absPow57 (u^2) h2 2 (by decide)
    push_cast
    rw [qPochR_cast _ _ h2,qPochR_cast _ _ h2,qPochR_cast _ _ h4]
    push_cast
    change RNotes.qPochhammerInfinity (-(u:ℂ)) ((u:ℂ)^2) *
      RNotes.qPochhammerInfinity (u:ℂ) ((u:ℂ)^2) =
      RNotes.qPochhammerInfinity ((u:ℂ)^2) (((u:ℂ)^2)^2)
    rw [mul_comm]
    exact h
  have hW : qPochR (-(u^2)) (u^2)*qPochR (u^2) ((u^2)^2)=1 :=
    qPochR_euler (u^2) h2
  change F a^2=thetaThree u*H a ∧
    thetaTwo u*thetaThree u*thetaFour u=2*H a^3
  constructor
  · rw [hf,ht3,hh,mul_pow,hsq]
    ring
  · rw [ht2,ht3,ht4,hh,mul_pow,hcu,hr]
    calc
      _ = 2*Real.exp (-Real.pi*a/4)*e57 u^3*
        (qPochR (-(u^2)) (u^2)*(c57 u*c57 (-u)))^2 := by ring
      _ = _ := by rw [hUV,hW]; ring

private noncomputable def X57 (a : ℝ) := thetaTwo (q a)/thetaTwo (q (5*a))
private noncomputable def V57 (a : ℝ) := thetaFour (q a)/thetaFour (q (5*a))
private noncomputable def Z57 (a : ℝ) := thetaThree (q a)/thetaThree (q (5*a))
private noncomputable def J57 (a : ℝ) := H a/H (5*a)
private noncomputable def E57 (a : ℝ) := thetaTwo (q (5*a))/thetaThree (q (5*a))
private noncomputable def B57 (a : ℝ) := thetaFour (q (5*a))/thetaThree (q (5*a))

private theorem m57_ratio_data (a : ℝ) (ha : 0 < a) :
    0 < X57 a ∧ 0 < V57 a ∧ 0 < Z57 a ∧
    0 < E57 a ∧ 0 < B57 a ∧
    J57 a^3=X57 a*V57 a*Z57 a ∧
    K a=J57 a^3*Z57 a^3 ∧
    E57 a^4+B57 a^4=1 ∧
    X57 a^4*E57 a^4+V57 a^4*B57 a^4=Z57 a^4 := by
  have hb : 0 < 5*a := by positivity
  obtain ⟨h2,h3,h4⟩ := theta_constants_pos (q a) (nome_pos _) (nome_lt_one _ ha)
  obtain ⟨h2b,h3b,h4b⟩ := theta_constants_pos (q (5*a)) (nome_pos _) (nome_lt_one _ hb)
  have hHa := H_pos ha
  have hHb := H_pos hb
  obtain ⟨hFa,hTa⟩ := m57_eta_theta a ha
  obtain ⟨hFb,hTb⟩ := m57_eta_theta (5*a) hb
  refine ⟨div_pos h2 h2b,div_pos h4 h4b,div_pos h3 h3b,
    div_pos h2b h3b,div_pos h4b h3b,?_,?_,?_,?_⟩
  · unfold J57 X57 V57 Z57
    rw [div_pow]
    have hA : H a^3=thetaTwo (q a)*thetaThree (q a)*thetaFour (q a)/2 := by
      linarith only [hTa]
    have hB : H (5*a)^3=thetaTwo (q (5*a))*thetaThree (q (5*a))*thetaFour (q (5*a))/2 := by
      linarith only [hTb]
    rw [hA,hB]
    field_simp [h2b.ne',h3b.ne',h4b.ne'] <;> ring
  · have hh : (F a/F (5*a))^2=J57 a*Z57 a := by
      rw [div_pow,hFa,hFb]
      unfold J57 Z57
      field_simp [h3b.ne',hHb.ne'] <;> ring
    unfold K A
    rw [show (6:ℕ)=2*3 by decide,pow_mul,hh,mul_pow]
  · have h := theta_quartic (q (5*a)) (nome_pos _) (nome_lt_one _ hb)
    unfold E57 B57
    rw [div_pow,div_pow,← add_div,← h,div_self (pow_ne_zero 4 h3b.ne')]
  · have h := theta_quartic (q a) (nome_pos _) (nome_lt_one _ ha)
    have hX : X57 a*E57 a=thetaTwo (q a)/thetaThree (q (5*a)) := by
      unfold X57 E57
      field_simp [h2b.ne',h3b.ne'] <;> ring
    have hY : V57 a*B57 a=thetaFour (q a)/thetaThree (q (5*a)) := by
      unfold V57 B57
      field_simp [h4b.ne',h3b.ne'] <;> ring
    rw [← mul_pow,← mul_pow,hX,hY]
    unfold Z57
    rw [div_pow,div_pow,div_pow,← add_div,← h]

private theorem m57_degree_five (a : ℝ) (ha : 0 < a) :
    J57 a^3*(Z57 a^2-1)+Z57 a^3-5*Z57 a=0 ∧
    J57 a^3*(V57 a^2-1)-V57 a^3+5*V57 a=0 := by
  let u := q a
  have hu0 : 0 < u := nome_pos _
  have hu1 : u < 1 := nome_lt_one _ ha
  have hu : |u| < 1 := by simpa only [abs_of_pos hu0] using hu1
  have hu5 := absPow57 u hu 5 (by decide)
  have hq5 : q (5*a)=u^5 := nomePow57 a 5
  let U := e57 u/e57 (u^5)
  let V := c57 u/c57 (u^5)
  let W := c57 (-u)/c57 (-(u^5))
  have he0 := (e57_pos (u^5) hu5).ne'
  have hc0 := (c57_pos (u^5) hu5).ne'
  have hd0 := (c57_pos (-(u^5)) (by simpa only [abs_neg] using hu5)).ne'
  have h := m57_product_both_signs u hu hu0.ne'
  change U^4*V^4-U^2+u*U^2*V^6-5*u*V^2=0 at h
  have hn := m57_product_both_signs (-u) (by simpa only [abs_neg] using hu)
    (neg_ne_zero.mpr hu0.ne')
  have hneg5 : (-u)^5=-(u^5) := by ring
  dsimp only at hn
  rw [hneg5] at hn
  simp only [e57,neg_sq] at hn
  change U^4*W^4-U^2+(-u)*U^2*W^6-5*(-u)*W^2=0 at hn
  obtain ⟨_,h3,h4⟩ := m57_theta_products u hu0 hu1
  obtain ⟨_,h3b,h4b⟩ := m57_theta_products (u^5) (pow_pos hu0 5)
    (pow_lt_one₀ hu0.le hu1 (by decide))
  have hZ : Z57 a=U*V^2 := by
    unfold Z57
    rw [hq5]
    change thetaThree u/thetaThree (u^5)=_
    rw [h3,h3b]
    dsimp only [U,V]
    field_simp [he0,hc0] <;> ring
  have hY : V57 a=U*W^2 := by
    unfold V57
    rw [hq5]
    change thetaFour u/thetaFour (u^5)=_
    rw [h4,h4b]
    dsimp only [U,W]
    field_simp [he0,hd0] <;> ring
  have hJ : J57 a=Real.exp (Real.pi*a/3)*U := by
    unfold J57
    rw [m57_H a,m57_H (5*a),hq5]
    change Real.exp (-Real.pi*a/12)*e57 u/
      (Real.exp (-Real.pi*(5*a)/12)*e57 (u^5))=_
    have hExp : Real.exp (-Real.pi*a/12)=
        Real.exp (Real.pi*a/3)*Real.exp (-Real.pi*(5*a)/12) := by
      rw [← Real.exp_add]
      congr 1 <;> ring
    rw [hExp]
    dsimp only [U]
    field_simp [Real.exp_ne_zero _,he0] <;> ring
  have hExp : Real.exp (Real.pi*a/3)^3*u=1 := by
    dsimp only [u,q]
    rw [← Real.exp_nat_mul,← Real.exp_add]
    rw [show ((3:ℕ):ℝ)*(Real.pi*a/3)+ -Real.pi*a=0 by norm_num <;> ring,
      Real.exp_zero]
  have hU3 : J57 a^3*u=U^3 := by
    rw [hJ,mul_pow]
    calc
      _ = (Real.exp (Real.pi*a/3)^3*u)*U^3 := by ring
      _ = _ := by rw [hExp,one_mul]
  constructor
  · have hh : U^3*(Z57 a^2-1)+u*(Z57 a^3-5*Z57 a)=0 := by
      rw [hZ]
      linear_combination U*h
    rw [← hU3] at hh
    have hzero : u*(J57 a^3*(Z57 a^2-1)+Z57 a^3-5*Z57 a)=0 := by
      linear_combination hh
    exact (mul_eq_zero.mp hzero).resolve_left hu0.ne'
  · have hh : U^3*(V57 a^2-1)-u*(V57 a^3-5*V57 a)=0 := by
      rw [hY]
      linear_combination U*hn
    rw [← hU3] at hh
    have hzero : u*(J57 a^3*(V57 a^2-1)-V57 a^3+5*V57 a)=0 := by
      linear_combination hh
    exact (mul_eq_zero.mp hzero).resolve_left hu0.ne'

private theorem m57_nome_modulus (a : ℝ) (ha : 0 < a) :
    RNotes.PartI.Chapter17.nome (thetaModulus (q a)^2)=q a := by
  let t := thetaModulus (q a)
  have ht := theta_modulus_properties (q a) (nome_pos _) (nome_lt_one _ ha)
  have ht1 : t < 1 := ht.2.1
  have ht0 : 0 < t := ht.1
  have hnon : 0 ≤ 1-t^2 := by
    have h := mul_nonneg (sub_nonneg.mpr ht1.le) (show 0 ≤ 1+t by positivity)
    nlinarith only [h]
  have hK : RNotes.PartI.Chapter17.K (t^2)=completeEllipticK t := rfl
  have hC : RNotes.PartI.Chapter17.K (1-t^2)=
      completeEllipticK (RNotes.PartI.Chapter05.ClassInvariantDefs.compl t) := by
    unfold completeEllipticK RNotes.PartI.Chapter17.K RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt hnon]
  have h := thetaModulus_period_ratio a ha
  change completeEllipticK (RNotes.PartI.Chapter05.ClassInvariantDefs.compl t)/
    completeEllipticK t=a at h
  change RNotes.PartI.Chapter17.nome (t^2)=q a
  unfold RNotes.PartI.Chapter17.nome
  rw [hK,hC,mul_div_assoc,h] <;> rfl

private theorem m57_root8 (t : ℝ) (ht : 0 < t) :
    ((t^(4:ℕ))^((1:ℝ)/8))^2=t := by
  rw [← Real.rpow_natCast_mul ht.le 4,← Real.rpow_mul_natCast ht.le _ 2]
  rw [show ((4:ℕ):ℝ)*(1/8)*((2:ℕ):ℝ)=1 by norm_num,Real.rpow_one]

/-- The only degree-seven input is the proved elliptic modular equation
at the explicit theta-constructed moduli. -/
private theorem m57_cross (a : ℝ) (ha : 0 < a) (hcm : 35*a^2=1) :
    E57 a*B57 a*(X57 a+V57 a+2*Real.sqrt (X57 a*V57 a))=Z57 a := by
  have hb : 0 < 5*a := by positivity
  have hc : 0 < 7*a := by positivity
  have hinv : 1/(5*a)=7*a := by
    apply (div_eq_iff (show 5*a ≠ 0 by positivity)).2
    linear_combination -hcm
  let u := q a
  let v := q (7*a)
  let α := thetaModulus u^2
  let β := thetaModulus v^2
  obtain ⟨hu0,hu1,huc⟩ := theta_modulus_properties u (nome_pos _) (nome_lt_one _ ha)
  obtain ⟨hv0,hv1,hvc⟩ := theta_modulus_properties v (nome_pos _) (nome_lt_one _ hc)
  have hα0 : 0 < α := pow_pos hu0 2
  have hα1 : α < 1 := pow_lt_one₀ hu0.le hu1 (by decide)
  have hβ0 : 0 < β := pow_pos hv0 2
  have hβ1 : β < 1 := pow_lt_one₀ hv0.le hv1 (by decide)
  have hαnome : RNotes.PartI.Chapter17.nome α=u := m57_nome_modulus a ha
  have hβnome : RNotes.PartI.Chapter17.nome β=v := m57_nome_modulus (7*a) hc
  have hdeg : RNotes.PartI.Chapter17.Degree 7 α β := by
    refine ⟨hα0,hα1,hβ0,hβ1,?_⟩
    rw [hαnome,hβnome]
    exact nomePow57 a 7
  have hs := RNotes.PartI.Chapter17.Entry_17_3_11.entry_17_3_11 α β hdeg
  let P := RNotes.PartI.Chapter17.A α β
  let Q := RNotes.PartI.Chapter17.B α β
  change P+Q=1 at hs
  have hP0 : 0 < P := Real.rpow_pos_of_pos (mul_pos hα0 hβ0) _
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos
    (mul_pos (sub_pos.mpr hα1) (sub_pos.mpr hβ1)) _
  have hαc : 1-α=thetaComplement u^2 := by
    calc
      1-α = (Real.sqrt (1-α))^2 :=
        (Real.sq_sqrt (sub_nonneg.mpr hα1.le)).symm
      _ = thetaComplement u^2 := congrArg (fun x : ℝ => x^2) huc
  have hβc : 1-β=thetaComplement v^2 := by
    calc
      1-β = (Real.sqrt (1-β))^2 :=
        (Real.sq_sqrt (sub_nonneg.mpr hβ1.le)).symm
      _ = thetaComplement v^2 := congrArg (fun x : ℝ => x^2) hvc
  obtain ⟨h2,h3,h4⟩ := theta_constants_pos u (nome_pos _) (nome_lt_one _ ha)
  obtain ⟨h2b,h3b,h4b⟩ := theta_constants_pos (q (5*a)) (nome_pos _) (nome_lt_one _ hb)
  obtain ⟨h2c,h3c,h4c⟩ := theta_constants_pos v (nome_pos _) (nome_lt_one _ hc)
  have hS : 0 < Real.sqrt (5*a) := Real.sqrt_pos.2 hb
  have htrans := theta_imaginary_transform (5*a) hb
  change thetaThree (q (1/(5*a)))=Real.sqrt (5*a)*thetaThree (q (5*a)) ∧
    thetaTwo (q (1/(5*a)))=Real.sqrt (5*a)*thetaFour (q (5*a)) ∧
    thetaFour (q (1/(5*a)))=Real.sqrt (5*a)*thetaTwo (q (5*a)) at htrans
  rw [hinv] at htrans
  obtain ⟨hi3,hi2,hi4⟩ := htrans
  change thetaThree v=_ at hi3
  change thetaTwo v=_ at hi2
  change thetaFour v=_ at hi4
  let x := X57 a
  let y := V57 a
  let z := Z57 a
  let w := E57 a*B57 a
  have hx : 0 < x := div_pos h2 h2b
  have hy : 0 < y := div_pos h4 h4b
  have hz : 0 < z := div_pos h3 h3b
  have hw : 0 < w := mul_pos (div_pos h2b h3b) (div_pos h4b h3b)
  let r := Real.sqrt (x*y)
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos hx hy)
  have hr2 : r^2=x*y := Real.sq_sqrt (mul_nonneg hx.le hy.le)
  have h3a : thetaThree (q a) ≠ 0 := h3.ne'
  have hab : α*β=(x*w/z)^4 := by
    dsimp only [α,β,x,w,z,X57,E57,B57,Z57]
    unfold thetaModulus
    rw [hi2,hi3]
    dsimp only [u]
    field_simp [h2b.ne',h3b.ne',h4b.ne',h3a,hS.ne'] <;> ring
  have hcd : (1-α)*(1-β)=(y*w/z)^4 := by
    rw [hαc,hβc]
    dsimp only [y,w,z,V57,E57,B57,Z57]
    unfold thetaComplement
    rw [hi4,hi3]
    dsimp only [u]
    field_simp [h2b.ne',h3b.ne',h4b.ne',h3a,hS.ne'] <;> ring
  have hP2 : P^2=x*w/z := by
    dsimp only [P,RNotes.PartI.Chapter17.A,RNotes.PartI.Chapter17.rp]
    rw [hab]
    exact m57_root8 _ (div_pos (mul_pos hx hw) hz)
  have hQ2 : Q^2=y*w/z := by
    dsimp only [Q,RNotes.PartI.Chapter17.B,RNotes.PartI.Chapter17.rp]
    rw [hcd]
    exact m57_root8 _ (div_pos (mul_pos hy hw) hz)
  have hPQ2 : (P*Q)^2=(w*r/z)^2 := by
    rw [mul_pow,hP2,hQ2,div_pow,mul_pow,hr2]
    field_simp [hz.ne'] <;> ring
  have hfac : (P*Q-w*r/z)*(P*Q+w*r/z)=0 := by
    linear_combination hPQ2
  have hPQ : P*Q=w*r/z := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
    (add_pos (mul_pos hP0 hQ0) (div_pos (mul_pos hw hr) hz)).ne')
  have h1 : P^2+Q^2+2*(P*Q)=1 := by
    calc
      _ = (P+Q)^2 := by ring
      _ = _ := by rw [hs] <;> norm_num
  rw [hP2,hQ2,hPQ] at h1
  have hh : (x*w+y*w+2*(w*r))/z=1 := by
    calc
      _ = x*w/z+y*w/z+2*(w*r/z) := by ring
      _ = _ := h1
  have hh' := (div_eq_iff hz.ne').mp hh
  change w*(x+y+2*r)=z
  linear_combination hh'

/-! The following certificate is entirely over the real numbers; its
hypotheses are the exact equations derived above. -/
private def Cpoly57 (p : ℝ) := (p+1)*(p+5)
private def Bpoly57 (p : ℝ) := p^2+4*p+5
private def Apoly57 (p : ℝ) := p^2+2*p+5
private def Npoly57 (p : ℝ) :=
  (p+5)^2*(p+1)^2*(Bpoly57 p^2-2*p^2)-(p+5)^4-p^4*(p+1)^4
private def Dpoly57 (p : ℝ) :=
  (p+5)^2*(p+1)^2*Apoly57 p*Cpoly57 p*Bpoly57 p^2
private def Lpoly57 (p : ℝ) :=
  Dpoly57 p-Npoly57 p*(Cpoly57 p^2+24*Cpoly57 p*p+16*p^2)
private def Rpoly57 (p : ℝ) := 8*Npoly57 p*(Cpoly57 p+4*p)
private def Tpoly57 (p : ℝ) :=
  p^2*(p+5)^4-50*p*(p+5)^2*(p+1)^2+125*(p+1)^4
private def Extra57 (p : ℝ) :=
  p^6+34*p^5+443*p^4+1644*p^3+2215*p^2+850*p+125

set_option maxHeartbeats 2000000 in
private theorem certificate57 (p : ℝ) :
    Lpoly57 p^2-p*Cpoly57 p*Rpoly57 p^2=
      Apoly57 p^2*Bpoly57 p^4*Tpoly57 p*Extra57 p := by
  unfold Lpoly57 Rpoly57 Npoly57 Dpoly57 Cpoly57 Bpoly57 Apoly57 Tpoly57 Extra57
  ring

set_option maxHeartbeats 2000000 in
private theorem algebra57 (x y z e f j k : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hj : j^3=x*y*z) (hk : k=j^3*z^3)
    (hZ : j^3*(z^2-1)+z^3-5*z=0)
    (hY : j^3*(y^2-1)-y^3+5*y=0)
    (he : e^4+f^4=1)
    (hf : x^4*e^4+y^4*f^4=z^4)
    (hc : e*f*(x+y+2*Real.sqrt (x*y))=z) :
    k^2-50*k+125=0 := by
  let p := x*y
  let s := x+y
  let r := Real.sqrt p
  have hp : 0 < p := mul_pos hx hy
  have hr2 : r^2=p := Real.sq_sqrt hp.le
  have hpz : (p+1)*z^2=p+5 := by
    have hh : z*((p+1)*z^2-(p+5))=0 := by
      rw [hj] at hZ
      dsimp only [p]
      linear_combination hZ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hz.ne')
  have hsum0 : (y+z)*y*(s-(p+1)*z)=0 := by
    rw [hj] at hY
    dsimp only [s,p] at hpz ⊢
    linear_combination -hY-y*hpz
  have hsum : s=(p+1)*z := sub_eq_zero.mp ((mul_eq_zero.mp hsum0).resolve_left
    (mul_ne_zero (add_pos hy hz).ne' hy.ne'))
  have hs2 : s^2=Cpoly57 p := by
    rw [hsum,mul_pow]
    unfold Cpoly57
    linear_combination (p+1)*hpz
  have hxy2 : x^2+y^2=Bpoly57 p := by
    unfold Bpoly57
    dsimp only [s,p,Cpoly57] at hs2 ⊢
    linear_combination hs2
  have hdiff2 : (x-y)^2=Apoly57 p := by
    unfold Apoly57
    dsimp only [s,p,Cpoly57] at hs2 ⊢
    linear_combination hs2
  have hxy4 : x^4+y^4=Bpoly57 p^2-2*p^2 := by
    calc
      _ = (x^2+y^2)^2-2*p^2 := by dsimp only [p]; ring
      _ = _ := by rw [hxy2]
  have hdiff4 : (x^4-y^4)^2=Apoly57 p*Cpoly57 p*Bpoly57 p^2 := by
    calc
      _ = (x-y)^2*s^2*(x^2+y^2)^2 := by dsimp only [s]; ring
      _ = _ := by rw [hdiff2,hs2,hxy2]
  have hz4 : (p+1)^2*z^4=(p+5)^2 := by
    calc
      _ = ((p+1)*z^2)^2 := by ring
      _ = _ := by rw [hpz]
  have hz8 : (p+1)^4*z^8=(p+5)^4 := by
    calc
      _ = ((p+1)^2*z^4)^2 := by ring
      _ = _ := by rw [hz4]; ring
  have heq1 : z^4-y^4=(x^4-y^4)*e^4 := by
    linear_combination -hf+y^4*he
  have heq2 : x^4-z^4=(x^4-y^4)*f^4 := by
    linear_combination hf-x^4*he
  have hraw : (x^4-y^4)^2*(e*f)^4=z^4*(x^4+y^4)-z^8-p^4 := by
    calc
      _ = ((x^4-y^4)*e^4)*((x^4-y^4)*f^4) := by ring
      _ = (z^4-y^4)*(x^4-z^4) := by rw [← heq1,← heq2]
      _ = _ := by dsimp only [p]; ring
  have hN : (p+1)^4*(z^4*(x^4+y^4)-z^8-p^4)=Npoly57 p := by
    rw [hxy4]
    unfold Npoly57
    linear_combination (p+1)^2*(Bpoly57 p^2-2*p^2)*hz4-hz8
  have hD : (p+1)^4*z^4*(x^4-y^4)^2=Dpoly57 p := by
    rw [hdiff4]
    unfold Dpoly57
    linear_combination (p+1)^2*Apoly57 p*Cpoly57 p*Bpoly57 p^2*hz4
  have hc' : e*f*(s+2*r)=z := hc
  have hND : Npoly57 p*(s+2*r)^4=Dpoly57 p := by
    rw [← hN,← hraw]
    calc
      _ = (p+1)^4*(x^4-y^4)^2*(e*f*(s+2*r))^4 := by ring
      _ = _ := by rw [hc',← hD] <;> ring
  have h4 : (s+2*r)^4=Cpoly57 p^2+24*Cpoly57 p*p+16*p^2+
      8*s*r*(Cpoly57 p+4*p) := by
    linear_combination (s^2+Cpoly57 p+24*r^2+8*s*r)*hs2+
      (24*Cpoly57 p+16*(r^2+p)+32*s*r)*hr2
  rw [h4] at hND
  have hLR : Lpoly57 p=s*r*Rpoly57 p := by
    unfold Lpoly57 Rpoly57
    linear_combination -hND
  have hzero : Lpoly57 p^2-p*Cpoly57 p*Rpoly57 p^2=0 := by
    rw [hLR]
    calc
      _ = (s^2*r^2-p*Cpoly57 p)*Rpoly57 p^2 := by ring
      _ = _ := by rw [hs2,hr2]; ring
  rw [certificate57] at hzero
  have hA : 0 < Apoly57 p := by unfold Apoly57; positivity
  have hB : 0 < Bpoly57 p := by unfold Bpoly57; positivity
  have hE : 0 < Extra57 p := by unfold Extra57; positivity
  have hT : Tpoly57 p=0 := by
    have hh := (mul_eq_zero.mp hzero).resolve_right hE.ne'
    have hh' := (mul_eq_zero.mp hh).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hA.ne') (pow_ne_zero 4 hB.ne'))
    exact hh'
  have hk' : k=p*z^4 := by rw [hk,hj]; dsimp only [p]; ring
  have hkD : (p+1)^2*k=p*(p+5)^2 := by rw [hk']; linear_combination p*hz4
  have hpoly : (p+1)^4*(k^2-50*k+125)=0 := by
    calc
      _ = ((p+1)^2*k)^2-50*((p+1)^2*k)*(p+1)^2+125*(p+1)^4 := by ring
      _ = Tpoly57 p := by rw [hkD]; unfold Tpoly57; ring
      _ = _ := hT
  exact (mul_eq_zero.mp hpoly).resolve_left
    (pow_ne_zero 4 (add_pos hp (by norm_num)).ne')

/-- Exact discriminant-35 modular input. No conditional modular form
producer or assumed special value occurs in the derivation. -/
theorem M57At_cmBase7 : M57At (cmBase 7) := by
  let a := cmBase 7
  obtain ⟨ha,hcm,hbname⟩ := cmBase_data 7 (by norm_num)
  have hcm' : 35*a^2=1 := by linear_combination hcm
  obtain ⟨hx,hy,hz,he,hf,hj,hk,hE,hF⟩ := m57_ratio_data a ha
  obtain ⟨hZ,hY⟩ := m57_degree_five a ha
  have hcross := m57_cross a ha hcm'
  have hpoly : K a^2-50*K a+125=0 :=
    algebra57 _ _ _ _ _ _ _ hx hy hz hj hk hZ hY hE hF hcross
  obtain ⟨hy0,hpq,hK,hrec⟩ := cm_data 7 a (by norm_num) ha hcm
  have htrace0 : K a*(K a+K (7*a)-50)=0 := by
    linear_combination hpoly+hrec
  have htrace : K a+K (7*a)=50 :=
    sub_eq_zero.mp ((mul_eq_zero.mp htrace0).resolve_left (K_pos ha).ne')
  have hb : 0 < 7*a := by positivity
  have hq8 : q (7*a) ≤ 1/8 := by
    change q (7*cmBase 7) ≤ 1/8
    rw [hbname]
    exact (SpecialValueReduction.nome_small 7 (by norm_num)).2
  have hs5 := S_fifth_small (q (7*a)) (nome_pos _) (nome_lt_one _ hb) hq8
  have hs := (RRRealConvergence.srApprox_tendsto_S
    (q (7*a)) (nome_pos _) (nome_lt_one _ hb)).2
  have hRR := signed_quintic (q (7*a)) (nome_pos _) (nome_lt_one _ hb)
  rw [← K_eq_P (7*a) hb] at hRR
  have hinv : 1 < 1/S (q (7*a))^5 :=
    (lt_div_iff₀ (pow_pos hs 5)).2 (by simpa only [one_mul] using hs5)
  have hbig : 11 < K (7*a) := by linarith only [hRR,hs5,hinv]
  have hg2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hg0 : 0 < Real.sqrt (5:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hgL : 2 < Real.sqrt (5:ℝ) := by
    by_contra! hh
    have hm := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 2+Real.sqrt (5:ℝ) by positivity)
    nlinarith only [hm,hg2]
  have hquad : K (7*a)^2-50*K (7*a)+125=0 := by
    linear_combination K (7*a)*htrace-hrec
  have hfac : (K (7*a)-(25-10*Real.sqrt 5))*
      (K (7*a)-(25+10*Real.sqrt 5))=0 := by
    linear_combination hquad-100*hg2
  have hne : K (7*a)-(25-10*Real.sqrt 5) ≠ 0 :=
    ne_of_gt (by linarith only [hbig,hgL])
  have hplus : K (7*a)=25+10*Real.sqrt 5 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
  have hmult : 5*Real.sqrt 5*(Y 7 a^3-(2+Real.sqrt 5))=0 := by
    linear_combination hplus-hK-5*hg2
  have hcube : Y 7 a^3=2+Real.sqrt 5 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmult).resolve_left
      (mul_ne_zero (by norm_num) hg0.ne'))
  let g := (1+Real.sqrt (5:ℝ))/2
  have hg : 0 < g := by dsimp [g]; positivity
  have hg3 : g^3=2+Real.sqrt 5 := by
    dsimp only [g]
    linear_combination ((Real.sqrt (5:ℝ)+3)/8)*hg2
  have hfactor : (Y 7 a-g)*(Y 7 a^2+Y 7 a*g+g^2)=0 := by
    linear_combination hcube-hg3
  have hgold : Y 7 a=g := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right
    (show 0 < Y 7 a^2+Y 7 a*g+g^2 by positivity).ne')
  have hig : 1/g=g-1 := by
    apply (div_eq_iff hg.ne').2
    dsimp only [g]
    nlinarith only [hg2]
  have hgold_eq : g-1/g=1 := by linarith only [hig]
  have hlast : g^3+5*g^2+5/g^2-1/g^3=19 := by
    have he : (g-1/g-1)*(g-1/g+3)^2=
        g^3+5*g^2+5/g^2-1/g^3-19 := by
      field_simp [hg.ne'] <;> ring
    rw [hgold_eq] at he
    linarith only [he]
  change (Pm 7 a*Qm 7 a)^2+5+49/(Pm 7 a*Qm 7 a)^2=
    Y 7 a^3+5*Y 7 a^2+5/Y 7 a^2-1/Y 7 a^3
  rw [hpq,hgold,hlast]
  norm_num

end RNotes.PartI.Chapter02.SignedCMPairs


