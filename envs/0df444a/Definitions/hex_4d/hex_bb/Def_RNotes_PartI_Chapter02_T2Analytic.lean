-- Prove2me | Definitions.hex_4d.hex_bb.Def_RNotes_PartI_Chapter02_T2Analytic
-- name    : RNotes_PartI_Chapter02_T2Analytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:34:48.767579+00:00
-- url     : https://prove2.me/theorems/4dbbee5c-7b47-596a-aa6c-e9e3bcb8f47b
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.T2Analytic
-- statement:
--   Support module `RNotes.PartI.Chapter02.T2Analytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 57 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.T2Analytic of the rnote repository at 10f18208.

import Definitions.hex_29.hex_15.Def_RNotes_PartI_Chapter02_T2Radicals
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_22.hex_82.Def_RNotes_PartI_Chapter03_RRConvergentBridge
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter02.T2Analytic
open Filter
open scoped BigOperators Topology
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T2Algebra
open RNotes.PartI.Chapter02.T2Radicals (rad1 rad2 match_radicals)
open RNotes.PartI.Chapter02.Entry_2_5_1
open RNotes.PartI.Chapter01.Entry_1_3_1_Products
open RNotes.PartI.Chapter03.RRConvergentBridge

noncomputable abbrev E (r : ℝ) : ℝ := qPochR r r
noncomputable def poch (r : ℝ) (a b : ℕ) : ℝ :=
  qPochR (r^a) (r^b)

lemma pow_lt (r : ℝ) (h0 : 0<r) (h1 : r<1)
    (n : ℕ) (hn : n≠0) : r^n<1 :=
  pow_lt_one₀ h0.le h1 hn

lemma abs_pow_lt (r : ℝ) (h0 : 0<r) (h1 : r<1)
    (n : ℕ) (hn : n≠0) : |r^n|<1 := by
  rw [abs_of_pos (pow_pos h0 _)]
  exact pow_lt r h0 h1 n hn

lemma poch_pos (r : ℝ) (h0 : 0<r) (h1 : r<1)
    (a b : ℕ) (ha : a≠0) (hb : b≠0) : 0<poch r a b :=
  qPochR_pos _ _ (abs_pow_lt r h0 h1 a ha)
    (abs_pow_lt r h0 h1 b hb)

lemma E_pos (r : ℝ) (h0 : 0<r) (h1 : r<1) : 0<E r :=
  qPochR_pos _ _ (by simpa [abs_of_pos h0] using h1)
    (by simpa [abs_of_pos h0] using h1)

lemma fifth_root (q : ℝ) (hq : 0<q) :
    (q^((1:ℝ)/5))^5=q := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hq.le]
  norm_num

/-! ## Product transport and the first-power identity -/

lemma poch_cast (a b : ℝ) (hb : |b|<1) :
    (qPochR a b : ℂ)=RNotes.qPochhammerInfinity (a:ℂ) (b:ℂ) := by
  have h : HasProd (fun n : ℕ => 1-a*b^n) (qPochR a b) :=
    (qPochR_multipliable a b hb).hasProd
  have hc := h.map Complex.ofRealHom Complex.continuous_ofReal
  have hc' : HasProd (RNotes.qPochhammerFactor (a:ℂ) (b:ℂ))
      (qPochR a b:ℂ) := by
    first | (have hsimpa_aux := hc; simp [Function.comp_def, RNotes.qPochhammerFactor] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hc; simp [Function.comp_def, RNotes.qPochhammerFactor] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact hc
          | (delta Function.comp_def; simpa [Function.comp_def, RNotes.qPochhammerFactor] using hc)
          | (delta RNotes.qPochhammerFactor; simpa [Function.comp_def, RNotes.qPochhammerFactor] using hc)
          | (convert hc using 2 <;> first | rfl | (funext n; simp [Function.comp_def, RNotes.qPochhammerFactor]) | simp [Function.comp_def, RNotes.qPochhammerFactor])
          | simpa [Function.comp_def, RNotes.qPochhammerFactor] using hc
  exact hc'.tprod_eq.symm

lemma E_cast (r : ℝ) (h0 : 0<r) (h1 : r<1) :
    (E r:ℂ)=RNotes.eulerFunction (r:ℂ) :=
  poch_cast _ _ (by simpa [abs_of_pos h0] using h1)

noncomputable def unit (q : ℝ) : ℝ :=
  qPochR q (q^5)*qPochR (q^4) (q^5) /
    (qPochR (q^2) (q^5)*qPochR (q^3) (q^5))

lemma unit_pos (q : ℝ) (h0 : 0<q) (h1 : q<1) : 0<unit q := by
  have h5 := abs_pow_lt q h0 h1 5 (by decide)
  unfold unit
  exact div_pos
    (mul_pos (qPochR_pos _ _ (by simpa [abs_of_pos h0] using h1) h5)
      (qPochR_pos _ _ (abs_pow_lt q h0 h1 4 (by decide)) h5))
    (mul_pos (qPochR_pos _ _ (abs_pow_lt q h0 h1 2 (by decide)) h5)
      (qPochR_pos _ _ (abs_pow_lt q h0 h1 3 (by decide)) h5))

lemma unit_cast (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    (unit q:ℂ)=U (q:ℂ) := by
  have h5 := abs_pow_lt q h0 h1 5 (by decide)
  unfold unit U residueProduct
  simp only [Complex.ofReal_div,Complex.ofReal_mul,pow_one]
  rw [poch_cast _ _ h5,poch_cast _ _ h5,poch_cast _ _ h5,
    poch_cast _ _ h5]
  push_cast <;> rfl

theorem R_product (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    R q=q^((1:ℝ)/5)*unit q := by
  have hn : ‖(q:ℂ)‖<1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have hratio : RNotes.PartI.Chapter03.H (q:ℂ) /
      RNotes.PartI.Chapter03.G (q:ℂ)=U (q:ℂ) := by
    rw [RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_H _ hn,
      RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_G _ hn]
    have hA := residueProduct_ne_zero (q:ℂ) hn 1 (by decide)
    have hB := residueProduct_ne_zero (q:ℂ) hn 2 (by decide)
    have hC := residueProduct_ne_zero (q:ℂ) hn 3 (by decide)
    have hD := residueProduct_ne_zero (q:ℂ) hn 4 (by decide)
    simp only [residueProduct,pow_one] at hA hB hC hD
    unfold U residueProduct
    simp only [pow_one]
    field_simp [hA,hB,hC,hD] <;> ring
  have ht := rrApprox_tendsto_real_H_div_G q h0 h1
  rw [hratio,← unit_cast q h0 h1,Complex.ofReal_re] at ht
  exact R_eq_of_tendsto ht

theorem R_pos (q : ℝ) (h0 : 0<q) (h1 : q<1) : 0<R q := by
  rw [R_product q h0 h1]
  exact mul_pos (Real.rpow_pos_of_pos h0 _) (unit_pos q h0 h1)

noncomputable def P (r : ℝ) : ℝ := E r/(r*E (r^25))

theorem P_pos (r : ℝ) (h0 : 0<r) (h1 : r<1) : 0<P r :=
  div_pos (E_pos r h0 h1)
    (mul_pos h0 (E_pos _ (pow_pos h0 _) (pow_lt r h0 h1 25 (by decide))))

theorem first_power (r : ℝ) (h0 : 0<r) (h1 : r<1) :
    P r=1/R (r^5)-1-R (r^5) := by
  have h50 : 0<r^5 := pow_pos h0 _
  have h51 := pow_lt r h0 h1 5 (by decide)
  have h250 : 0<r^25 := pow_pos h0 _
  have h251 := pow_lt r h0 h1 25 (by decide)
  have hn : ‖(r:ℂ)‖<1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have hc := reciprocal_identity (r:ℂ) hn
  have h5 : (r:ℂ)^5=((r^5:ℝ):ℂ) := by norm_cast
  have h25 : (r:ℂ)^25=((r^25:ℝ):ℂ) := by norm_cast
  rw [h5,h25,← E_cast r h0 h1,← E_cast _ h250 h251,
    ← unit_cast _ h50 h51] at hc
  have he : E r=E (r^25)*(1/unit (r^5)-r-r^2*unit (r^5)) := by
    exact_mod_cast hc
  have hr : (r^5)^((1:ℝ)/5)=r := by
    rw [← Real.rpow_natCast,← Real.rpow_mul h0.le]
    norm_num
  have hR := R_product (r^5) h50 h51
  rw [hr] at hR
  unfold P
  rw [hR,he]
  field_simp [h0.ne',(E_pos _ h250 h251).ne',
    (unit_pos _ h50 h51).ne'] <;> ring

/-! ## Exact ratio bounds, with real prefixProd convergence -/

def G25 (x : ℝ) : ℝ := ∑ i ∈ Finset.range 25,x^i
noncomputable def F25 (x : ℝ) : ℝ := 1/G25 x

lemma G25_lower (x : ℝ) (hx : 0≤x) : 1+x+x^2≤G25 x := by
  have h : (∑ i ∈ Finset.range 3,x^i)≤G25 x := by
    unfold G25
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by decide : 3≤25))
      (fun i _ _ => pow_nonneg hx _)
  simpa [Finset.sum_range_succ] using h

lemma G25_pos (x : ℝ) (hx : 0≤x) : 0<G25 x := by
  linarith [G25_lower x hx,sq_nonneg x]

lemma F25_pos (x : ℝ) (hx : 0≤x) : 0<F25 x :=
  one_div_pos.mpr (G25_pos x hx)

lemma F25_le_one (x : ℝ) (hx : 0≤x) : F25 x≤1 := by
  unfold F25
  apply (div_le_iff₀ (G25_pos x hx)).2
  linarith [G25_lower x hx,sq_nonneg x]

lemma F25_anti {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    F25 y≤F25 x := by
  have hg : G25 x≤G25 y := by
    unfold G25
    exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ hx hxy i)
  exact one_div_le_one_div_of_le (G25_pos x hx) hg

lemma F25_eq (x : ℝ) (hx : 0≤x) (hx1 : x<1) :
    F25 x=(1-x)/(1-x^25) := by
  have h : G25 x*(x-1)=x^25-1 := geom_sum_mul x 25
  have h' : G25 x*(1-x)=1-x^25 := by linear_combination -h
  have h25 : x^25<1 := pow_lt_one₀ hx hx1 (by decide)
  unfold F25
  field_simp [(G25_pos x hx).ne',(sub_pos.mpr h25).ne'] <;>
    linarith [h']

noncomputable def prefixProd (r : ℝ) (a b n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n,(1-r^(a+b*i))

noncomputable def ratio (r : ℝ) (a b : ℕ) : ℝ :=
  poch r a b/poch (r^25) a b

noncomputable def ratioPrefix (r : ℝ) (a b n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n,F25 (r^(a+b*i))

lemma prefix_tendsto (r : ℝ) (h0 : 0<r) (h1 : r<1)
    (a b : ℕ) (hb : b≠0) :
    Tendsto (prefixProd r a b) atTop (nhds (poch r a b)) := by
  have hh := (qPochR_multipliable (r^a) (r^b)
    (abs_pow_lt r h0 h1 b hb)).tendsto_prod_tprod_nat
  change Tendsto (fun n : ℕ => ∏ i ∈ Finset.range n,(1-r^a*(r^b)^i))
    atTop (nhds (poch r a b)) at hh
  apply hh.congr
  intro n
  unfold prefixProd
  apply Finset.prod_congr rfl
  intro i hi
  rw [pow_add,pow_mul]

lemma ratioPrefix_eq (r : ℝ) (h0 : 0<r) (h1 : r<1)
    (a b n : ℕ) (ha : a≠0) :
    ratioPrefix r a b n=prefixProd r a b n/prefixProd (r^25) a b n := by
  induction n with
  | zero => simp [ratioPrefix,prefixProd]
  | succ n ih =>
      simp only [ratioPrefix,prefixProd,Finset.prod_range_succ]
      change ratioPrefix r a b n*F25 (r^(a+b*n)) =
        (prefixProd r a b n*(1-r^(a+b*n))) /
          (prefixProd (r^25) a b n*(1-(r^25)^(a+b*n)))
      rw [ih,F25_eq _ (pow_nonneg h0.le _) (pow_lt r h0 h1 _ (by omega))]
      have he : (r^25)^(a+b*n)=(r^(a+b*n))^25 := by
        rw [← pow_mul,← pow_mul,Nat.mul_comm 25]
      rw [he,div_mul_div_comm]

lemma ratio_tendsto (r : ℝ) (h0 : 0<r) (h1 : r<1)
    (a b : ℕ) (ha : a≠0) (hb : b≠0) :
    Tendsto (ratioPrefix r a b) atTop (nhds (ratio r a b)) := by
  have h250 : 0<r^25 := pow_pos h0 _
  have h251 := pow_lt r h0 h1 25 (by decide)
  have h := (prefix_tendsto r h0 h1 a b hb).div
    (prefix_tendsto _ h250 h251 a b hb)
    (poch_pos _ h250 h251 a b ha hb).ne'
  exact h.congr (fun n => (ratioPrefix_eq r h0 h1 a b n ha).symm)

lemma ratio_pos (r : ℝ) (h0 : 0<r) (h1 : r<1)
    (a b : ℕ) (ha : a≠0) (hb : b≠0) : 0<ratio r a b :=
  div_pos (poch_pos r h0 h1 a b ha hb)
    (poch_pos _ (pow_pos h0 _) (pow_lt r h0 h1 25 (by decide)) a b ha hb)

lemma ratioPrefix_nonneg (r : ℝ) (hr : 0≤r) (a b n : ℕ) :
    0≤ratioPrefix r a b n := by
  unfold ratioPrefix
  exact Finset.prod_nonneg (fun i _ => (F25_pos _ (pow_nonneg hr _)).le)

lemma ratioPrefix_first (r : ℝ) (hr : 0≤r) (a b n : ℕ) :
    ratioPrefix r a b (n+1)≤F25 (r^a) := by
  induction n with
  | zero => simp [ratioPrefix]
  | succ n ih =>
      have he : ratioPrefix r a b (n+1+1)=
          ratioPrefix r a b (n+1)*F25 (r^(a+b*(n+1))) := by
        simp [ratioPrefix,Finset.prod_range_succ]
      rw [he]
      calc
        _≤ratioPrefix r a b (n+1)*1 :=
          mul_le_mul_of_nonneg_left (F25_le_one _ (pow_nonneg hr _))
            (ratioPrefix_nonneg r hr a b _)
        _≤_ := by simpa using ih

lemma ratio_first (r : ℝ) (h0 : 0<r) (h1 : r<1)
    (a b : ℕ) (ha : a≠0) (hb : b≠0) : ratio r a b≤F25 (r^a) := by
  apply le_of_tendsto (ratio_tendsto r h0 h1 a b ha hb)
  refine eventually_atTop.2 ⟨1,?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact ratioPrefix_first r h0.le a b n

lemma ratio_anti {r s : ℝ} (hr : 0<r) (hr1 : r<1)
    (hs : 0<s) (hs1 : s<1) (hrs : r≤ s)
    (a b : ℕ) (ha : a≠0) (hb : b≠0) :
    ratio s a b≤ratio r a b := by
  apply le_of_tendsto_of_tendsto (ratio_tendsto s hs hs1 a b ha hb)
    (ratio_tendsto r hr hr1 a b ha hb)
  apply Eventually.of_forall
  intro n
  unfold ratioPrefix
  apply Finset.prod_le_prod
  · intro i hi
    exact (F25_pos _ (pow_nonneg hs.le _)).le
  · intro i hi
    exact F25_anti (pow_nonneg hr.le _) (pow_le_pow_left₀ hr.le hrs _)

lemma P_eq_ratio (r : ℝ) : P r=ratio r 1 1/r := by
  unfold P ratio poch
  simp only [pow_one]
  ring

theorem P_anti {r s : ℝ} (hr : 0<r) (hr1 : r<1)
    (hs : 0<s) (hs1 : s<1) (hrs : r≤ s) :
    P s≤P r := by
  rw [P_eq_ratio,P_eq_ratio]
  calc
    _≤ratio r 1 1/s :=
      div_le_div_of_nonneg_right
        (ratio_anti hr hr1 hs hs1 hrs 1 1 (by decide) (by decide)) hs.le
    _≤_ := div_le_div_of_nonneg_left
      (ratio_pos r hr hr1 1 1 (by decide) (by decide)).le hr hrs

noncomputable def tR (r : ℝ) : ℝ := r*ratio r 1 2

theorem tR_pos (r : ℝ) (h0 : 0<r) (h1 : r<1) : 0<tR r :=
  mul_pos h0 (ratio_pos r h0 h1 1 2 (by decide) (by decide))

theorem tR_le_third (r : ℝ) (h0 : 0<r) (h1 : r<1) : tR r≤1/3 := by
  have h := ratio_first r h0 h1 1 2 (by decide) (by decide)
  rw [pow_one] at h
  have hG : 0<1+r+r^2 := by positivity
  calc
    tR r≤r*F25 r := mul_le_mul_of_nonneg_left h h0.le
    _≤r*(1/(1+r+r^2)) := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le hG (G25_lower r h0.le)) h0.le
    _=r/(1+r+r^2) := by ring
    _≤1/3 := by
      apply (div_le_iff₀ hG).2
      nlinarith [sq_nonneg (r-1)]

theorem tR_eq_PQ (r : ℝ) (h0 : 0<r) (h1 : r<1) :
    tR r=P r/P (r^2) := by
  have h250 : 0<r^25 := pow_pos h0 _
  have h251 := pow_lt r h0 h1 25 (by decide)
  have hA := qPochR_self_even_odd r (by simpa [abs_of_pos h0] using h1)
  have hB := qPochR_self_even_odd (r^25)
    (abs_pow_lt r h0 h1 25 (by decide))
  have hY : E (r^2)≠0 := (E_pos _ (pow_pos h0 _)
    (pow_lt r h0 h1 2 (by decide))).ne'
  have hW : E ((r^25)^2)≠0 := (E_pos _ (pow_pos h250 _)
    (pow_lt _ h250 h251 2 (by decide))).ne'
  have hC : qPochR (r^25) ((r^25)^2)≠0 := (qPochR_pos _ _
    (abs_pow_lt r h0 h1 25 (by decide))
    (abs_pow_lt _ h250 h251 2 (by decide))).ne'
  unfold tR ratio poch P
  simp only [pow_one]
  rw [show (r^2)^25=(r^25)^2 by ring]
  change E r=qPochR r (r^2)*E (r^2) at hA
  change E (r^25)=qPochR (r^25) ((r^25)^2)*E ((r^25)^2) at hB
  rw [hA,hB]
  have h50 : (r^25)^2=r^50 := by ring
  simp only [h50] at hW hC ⊢
  field_simp [h0.ne',hY,hW,hC] <;> ring

/-! ## Exact endpoint, from imaginary-axis eta inversion -/

noncomputable def y0 : ℝ := Real.sqrt 2/10
noncomputable def r0 : ℝ := nome251 y0

lemma y0_pos : 0<y0 := by unfold y0; positivity
lemma y0_sq : y0^2=1/50 := by
  unfold y0
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  norm_num
lemma r0_pos : 0<r0 := nome251_pos _
lemma r0_lt_one : r0<1 := nome251_lt_one _ y0_pos

lemma r0_pow : r0^5=Real.exp (-Real.pi*Real.sqrt 2) := by
  unfold r0
  rw [← nome251_mul_nat y0 5]
  unfold nome251 y0
  congr 1
  norm_num
  ring

lemma P_at_nome (y : ℝ) (hy : 0<y) :
    P (nome251 y)=etaR251 y/etaR251 (25*y) := by
  have hn : nome251 (25*y)=nome251 y^25 := by
    simpa using nome251_mul_nat y 25
  have hf : Real.exp (-Real.pi*(25*y)/12)=
      Real.exp (-Real.pi*y/12)*nome251 y := by
    unfold nome251
    rw [← Real.exp_add]
    congr 1
    ring
  have hr0 := nome251_pos y
  have hr1 := nome251_lt_one y hy
  have hE := E_pos _ (pow_pos hr0 25) (pow_lt _ hr0 hr1 25 (by decide))
  unfold P etaR251
  rw [hn,hf]
  change E (nome251 y)/(nome251 y*E (nome251 y^25)) =
    (Real.exp (-Real.pi*y/12)*E (nome251 y)) /
      (Real.exp (-Real.pi*y/12)*nome251 y*E (nome251 y^25))
  field_simp [Real.exp_ne_zero _,hr0.ne',hE.ne'] <;> ring

theorem PQ_at_cutoff : P r0*P (r0^2)=5 := by
  let y := y0
  have hy : 0<y := y0_pos
  have hy2 : y^2=1/50 := y0_sq
  have h1 : 1/y=50*y := by
    apply (div_eq_iff hy.ne').2
    nlinarith
  have h2 : 1/(2*y)=25*y := by
    apply (div_eq_iff (mul_pos (by norm_num) hy).ne').2
    nlinarith
  have hA := etaR251_inv_sq y hy
  have hB := etaR251_inv_sq (2*y) (by positivity)
  rw [h1] at hA
  rw [h2] at hB
  have hp : P r0=etaR251 y/etaR251 (25*y) := P_at_nome y hy
  have hq : P (r0^2)=etaR251 (2*y)/etaR251 (50*y) := by
    have hn : nome251 (2*y)=r0^2 := by
      simpa [r0,y] using nome251_mul_nat y 2
    rw [← hn,P_at_nome (2*y) (by positivity)]
    congr 2 <;> ring
  have hden : etaR251 (25*y)^2*etaR251 (50*y)^2 =
      (1/25:ℝ)*(etaR251 y^2*etaR251 (2*y)^2) := by
    rw [hA,hB]
    calc
      _=(2*y^2)*(etaR251 y^2*etaR251 (2*y)^2) := by ring
      _=_ := by rw [hy2]; ring
  have hs : (P r0*P (r0^2))^2=(5:ℝ)^2 := by
    rw [hp,hq,mul_pow,div_pow,div_pow,div_mul_div_comm,hden]
    have hη0 := etaR251_pos y hy
    have hη2 := etaR251_pos (2*y) (by positivity)
    field_simp [hη0.ne',hη2.ne'] <;> ring
  exact sq_unique
    (mul_pos (P_pos r0 r0_pos r0_lt_one)
      (P_pos _ (pow_pos r0_pos _) (pow_lt r0 r0_pos r0_lt_one 2 (by decide)))).le
    (by norm_num) hs

theorem PQ_ge_cutoff (r : ℝ) (h0 : 0<r) (h1 : r<1) (hr : r≤r0) :
    5≤P r*P (r^2) := by
  rw [← PQ_at_cutoff]
  exact mul_le_mul
    (P_anti h0 h1 r0_pos r0_lt_one hr)
    (P_anti (pow_pos h0 _) (pow_lt r h0 h1 2 (by decide))
      (pow_pos r0_pos _) (pow_lt r0 r0_pos r0_lt_one 2 (by decide))
      (pow_le_pow_left₀ h0.le hr 2))
    (P_pos _ (pow_pos r0_pos _) (pow_lt r0 r0_pos r0_lt_one 2 (by decide))).le
    (P_pos r h0 h1).le

/-! ## Literal t₂ connection and final assembly -/

noncomputable def tCore (q : ℝ) : ℝ := tR (q^((1:ℝ)/5))

theorem tCore_eq (q : ℝ) (h0 : 0<q) :
    tCore q=q^((1:ℝ)/5)*chi (-(q^((1:ℝ)/5)))/chi (-q^5) := by
  let r := q^((1:ℝ)/5)
  have hr : r^5=q := fifth_root q h0
  have h25 : r^25=q^5 := by rw [← hr]; ring
  change r*ratio r 1 2=r*chi (-r)/chi (-q^5)
  unfold ratio poch
  simp only [pow_one,chi_neg]
  rw [h25]
  ring

/-- Explicit interface for the one remaining external degree-two producer.
It is not an axiom and is not asserted true merely by defining it. -/
def DegreeTwo : Prop :=
  ∀ q : ℝ, 0<q → q<1 →
    (R (q^2)-R q^2)/(R (q^2)+R q^2)=R q*R (q^2)^2

/-- All other analytic and radical steps, independently of the status
of the local proof of Entry 3.2.10(a). -/
theorem both_of_le_from_degreeTwo (hdeg : DegreeTwo) (q : ℝ)
    (h0 : 0<q) (hq : q≤Real.exp (-Real.pi*Real.sqrt 2)) :
    R q=rad1 (tCore q) ∧ R (q^2)=rad2 (tCore q) := by
  have hq1 : q<1 := by
    rw [← r0_pow] at hq
    exact hq.trans_lt (pow_lt r0 r0_pos r0_lt_one 5 (by decide))
  let r := q^((1:ℝ)/5)
  have hr0 : 0<r := Real.rpow_pos_of_pos h0 _
  have hr5 : r^5=q := fifth_root q h0
  have hr1 : r<1 := Real.rpow_lt_one h0.le hq1 (by norm_num)
  have hrle : r≤r0 := by
    by_contra! hn
    have hh : r0^5<r^5 := by
      gcongr
      exact r0_pos.le
    rw [r0_pow,hr5] at hh
    exact (not_lt_of_ge hq) hh
  let t := tCore q
  let p := P r
  let p2 := P (r^2)
  let s := p*t
  let u := R q
  let v := R (q^2)
  have ht : 0<t := tR_pos r hr0 hr1
  have htb : t≤1/3 := tR_le_third r hr0 hr1
  have hp : 0<p := P_pos r hr0 hr1
  have hp2 : 0<p2 := P_pos _ (pow_pos hr0 _) (pow_lt r hr0 hr1 2 (by decide))
  have hs : 0<s := mul_pos hp ht
  have htPQ : t=p/p2 := tR_eq_PQ r hr0 hr1
  have htp : t*p2=p := (eq_div_iff hp2.ne').mp htPQ
  have hP : p=s/t := by dsimp [s]; field_simp [ht.ne']
  have hQ : p2=s/t^2 := by
    apply (eq_div_iff (pow_ne_zero _ ht.ne')).2
    dsimp [s]
    linear_combination t*htp
  have hu : 0<u := R_pos q h0 hq1
  have hv : 0<v := R_pos _ (pow_pos h0 _) (pow_lt q h0 hq1 2 (by decide))
  have hPu := first_power r hr0 hr1
  rw [hr5] at hPu
  have hPv := first_power (r^2) (pow_pos hr0 _) (pow_lt r hr0 hr1 2 (by decide))
  rw [show (r^2)^5=q^2 by rw [← hr5]; ring] at hPv
  have hP' : p=1/u-1-u := hPu
  have hQ' : p2=1/v-1-v := hPv
  have hPQ : 5≤p*p2 := PQ_ge_cutoff r hr0 hr1 hrle
  have hden : v+u^2≠0 := by positivity
  have hcross0 := (div_eq_iff hden).mp (hdeg q h0 hq1)
  have hc : cross u v=0 := by unfold cross; linear_combination hcross0
  have hM := etaPoly_of_cross u v p p2 hu hv hP' hQ' hc
  obtain ⟨hd,hi1,hi2⟩ := inverse_data t s p p2 u v ht htb hs
    hP hQ hP' hQ' hM hPQ
  exact match_radicals t u v ht htb hu hv hd hi1 hi2

/-- This wrapper needs the actual local degree-two theorem to be axiom-clean.
Accessible main still admits it; do not misreport acceptance. -/
theorem both_of_le (q : ℝ) (h0 : 0<q)
    (hq : q≤Real.exp (-Real.pi*Real.sqrt 2)) :
    R q=rad1 (tCore q) ∧ R (q^2)=rad2 (tCore q) :=
  both_of_le_from_degreeTwo
    RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a q h0 hq

end RNotes.PartI.Chapter02.T2Analytic


