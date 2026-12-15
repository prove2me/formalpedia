-- Prove2me | Definitions.hex_22.hex_f9.Def_RNotes_PartI_Chapter17_Entry_17_4_4
-- name    : RNotes_PartI_Chapter17_Entry_17_4_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:01:31.381306+00:00
-- url     : https://prove2.me/theorems/22f9f93f-e419-51a0-8fbc-5c08b75de6e4
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_4_4
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_4_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 96 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_4_4 of the rnote repository at 4d5ddaa8.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_7f.hex_12.Def_RNotes_PartI_Chapter17_TruncatedResidue
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_11.hex_09.Def_RNotes_PartI_Chapter17_Degree23EulerProducts
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_58.hex_85.Def_RNotes_PartI_Chapter03_RRDegreeTwoAnalytic
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part I, Entry 17.4.4

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.4.4.
The statement is the proposition `RNotes.PartI.Chapter17.e17404` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_4_4

open RNotes RNotes.PartI.Chapter17

open scoped BigOperators Topology MatrixGroups ModularForm
open Filter UpperHalfPlane
open RNotes.PartIII.Chapter06
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
  (eulerDisk643 hasSum_qPochInfPS_complex643 hasSum_coeff_mul643)
open RNotesQseries.PartIV.Ch19
  (qPochInfPS coeff_qPochInfPS_int_eq_pentagonalSign
    map_qPochInfPS constantCoeff_qPochInfPS)
open RNotesQseries.PartI.Ch04Franklin (pentagonalSign)
open RNotes.PartI.Chapter17.TruncatedResidue

private def numerator {F : Type*} [CommRing F] (t a b s : F) : F :=
  let p := t-a-b
  let r := 4*a*b
  let w := (s-a-b)*t+a*b
  w*(p^2-w)^2-r*t*(p^3-r*t)

private lemma numerator_scale {F : Type*} [CommRing F] (u t a b s : F) :
    numerator (u*t) (u*a) (u*b) (u*s) = u^6*numerator t a b s := by
  unfold numerator
  ring

private def normalizedN {F : Type*} [CommRing F] (q x y z w : F) : F :=
  numerator (y^7*w^2) (2*q^7*x*z^2*y^4*w^2)
    (x^2*z*y^4*w^2) (x^2*z^7+4*q^28*x^2*z*y^2*w^4)

private def denominatorN {F : Type*} [CommRing F] (x y z w : F) : F :=
  x^8*y^22*z^8*w^12

private noncomputable def eps (F : Type*) [CommRing F] (d : ℕ) : PowerSeries F :=
  if hd : d ≠ 0 then PowerSeries.expand d hd (qPochInfPS F) else 1

private noncomputable def pairPS (F : Type*) [CommRing F] (d : ℕ) : PowerSeries F :=
  eps F d * eps F (55*d)

private noncomputable def Nps (F : Type*) [CommRing F] : PowerSeries F :=
  normalizedN PowerSeries.X (pairPS F 1) (pairPS F 2) (pairPS F 4) (pairPS F 8)

private noncomputable def Dps (F : Type*) [CommRing F] : PowerSeries F :=
  denominatorN (pairPS F 1) (pairPS F 2) (pairPS F 4) (pairPS F 8)

/-! ## Vanishing of the first coefficients of `Nps ℤ`

Kronecker substitution (`TruncatedResidue`): the residue of `Nps ℤ` modulo
`2^(nbits*289)` is computed from the residues of the eta factors and vanishes,
and every coefficient of `Nps ℤ` up to degree 288 is below `2^nbits` in
absolute value, so these coefficients vanish. -/

/-- Bits per coefficient. -/
private def nbits : ℕ := 1100

private lemma coeffBound_epsZ (d : ℕ) (hd : d ≠ 0) : CoeffBound 288 (eps ℤ d) 1 := by
  rw [eps,dif_pos hd]
  exact coeffBound_eta 288 d hd

/-- Coefficient bound for `numerator t a b s`. -/
private def numBound (T A Bb S : ℤ) : ℤ :=
  let m := mulFactor 288
  let P := T+A+Bb
  let R := m*(4*A*Bb)
  let W := m*((S+A+Bb)*T)+m*(A*Bb)
  let RT := m*(R*T)
  m*(W*powBound 288 (powBound 288 P 2+W) 2)+m*(RT*(powBound 288 P 3+RT))

private lemma coeffBound_numerator {t a b s : PowerSeries ℤ} {T A Bb S : ℤ}
    (ht : CoeffBound 288 t T) (ha : CoeffBound 288 a A) (hb : CoeffBound 288 b Bb)
    (hs : CoeffBound 288 s S) : CoeffBound 288 (numerator t a b s) (numBound T A Bb S) := by
  have hp := coeffBound_sub (coeffBound_sub ht ha) hb
  have h4a : CoeffBound 288 (4*a) (4*A) := by
    simpa only [Nat.cast_ofNat] using coeffBound_natMul 4 ha
  have hr := coeffBound_mul h4a hb
  have hw := coeffBound_add (coeffBound_mul (coeffBound_sub (coeffBound_sub hs ha) hb) ht)
    (coeffBound_mul ha hb)
  have h1 := coeffBound_mul hw (coeffBound_pow (coeffBound_sub (coeffBound_pow hp 2) hw) 2)
  have hrt := coeffBound_mul hr ht
  have h2 := coeffBound_mul hrt (coeffBound_sub (coeffBound_pow hp 3) hrt)
  exact coeffBound_sub h1 h2

private lemma coeffBound_Nps : ∃ K, CoeffBound 288 (Nps ℤ) K ∧ K < 2^nbits := by
  have hP (d : ℕ) (hd : d ≠ 0) : CoeffBound 288 (pairPS ℤ d) (mulFactor 288*(1*1)) :=
    coeffBound_mul (coeffBound_epsZ d hd) (coeffBound_epsZ (55*d) (by omega))
  have hx := hP 1 (by norm_num)
  have hy := hP 2 (by norm_num)
  have hz := hP 4 (by norm_num)
  have hw := hP 8 (by norm_num)
  have h2q : CoeffBound 288 (2*PowerSeries.X^7) (2*1) := by
    simpa only [Nat.cast_ofNat] using coeffBound_natMul 2 (coeffBound_X_pow (N := 288) 7)
  have h4q : CoeffBound 288 (4*PowerSeries.X^28) (4*1) := by
    simpa only [Nat.cast_ofNat] using coeffBound_natMul 4 (coeffBound_X_pow (N := 288) 28)
  have ht := coeffBound_mul (coeffBound_pow hy 7) (coeffBound_pow hw 2)
  have ha := coeffBound_mul (coeffBound_mul (coeffBound_mul (coeffBound_mul h2q hx)
    (coeffBound_pow hz 2)) (coeffBound_pow hy 4)) (coeffBound_pow hw 2)
  have hb := coeffBound_mul (coeffBound_mul (coeffBound_mul (coeffBound_pow hx 2) hz)
    (coeffBound_pow hy 4)) (coeffBound_pow hw 2)
  have hs := coeffBound_add (coeffBound_mul (coeffBound_pow hx 2) (coeffBound_pow hz 7))
    (coeffBound_mul (coeffBound_mul (coeffBound_mul (coeffBound_mul h4q (coeffBound_pow hx 2))
      hz) (coeffBound_pow hy 2)) (coeffBound_pow hw 4))
  exact ⟨_,coeffBound_numerator ht ha hb hs,by decide +kernel⟩

private lemma map_normalizedN {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q x y z w : R) :
    f (normalizedN q x y z w) = normalizedN (f q) (f x) (f y) (f z) (f w) := by
  simp only [normalizedN,numerator,map_sub,map_add,map_mul,map_pow,map_ofNat]

private lemma residueHom_eps (d : ℕ) (hd : d ≠ 0) :
    residueHom 288 nbits (eps ℤ d) =
      ((etaRes 288 nbits d (288/d+1) : ℕ) : ZMod (residueModulus 288 nbits)) := by
  rw [eps,dif_pos hd]
  exact residueHom_eta 288 nbits d hd (by norm_num)

/-- Residue of `pairPS ℤ d`, as an integer. -/
private def pairRes (d : ℕ) : ℤ :=
  ((etaRes 288 nbits d (288/d+1) : ℕ) : ℤ)*((etaRes 288 nbits (55*d) (288/(55*d)+1) : ℕ) : ℤ)

private lemma residueHom_pairPS (d : ℕ) (hd : d ≠ 0) :
    residueHom 288 nbits (pairPS ℤ d) = (Int.castRingHom _) (pairRes d) := by
  rw [pairPS,map_mul,residueHom_eps d hd,residueHom_eps (55*d) (by omega),pairRes,map_mul,
    eq_intCast,eq_intCast,Int.cast_natCast,Int.cast_natCast]

/-- `normalizedN` of the integer residues is divisible by the modulus. -/
private theorem Nps_emod :
    normalizedN ((2:ℤ)^nbits) (pairRes 1) (pairRes 2) (pairRes 4) (pairRes 8) %
      (residueModulus 288 nbits : ℤ) = 0 := by
  decide +kernel

private lemma residueHom_Nps : residueHom 288 nbits (Nps ℤ) = 0 := by
  have hq : residueHom 288 nbits PowerSeries.X = (Int.castRingHom _) ((2:ℤ)^nbits) := by
    rw [residueHom_X 288 nbits (by norm_num),digitBase,map_pow,map_ofNat]
  have h : (Int.castRingHom (ZMod (residueModulus 288 nbits)))
      (normalizedN ((2:ℤ)^nbits) (pairRes 1) (pairRes 2) (pairRes 4) (pairRes 8)) = 0 :=
    intCast_eq_zero_of_emod Nps_emod
  rw [map_normalizedN] at h
  rw [Nps,map_normalizedN,hq,residueHom_pairPS 1 (by norm_num),residueHom_pairPS 2 (by norm_num),
    residueHom_pairPS 4 (by norm_num),residueHom_pairPS 8 (by norm_num)]
  exact h

private theorem Nps_int_zero (n : ℕ) (hn : n ≤ 288) : (Nps ℤ).coeff n=0 := by
  obtain ⟨K,hK,hlt⟩ := coeffBound_Nps
  exact coeff_eq_zero_of_residue 288 nbits hK hlt residueHom_Nps n hn

private lemma map_eps (d : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (eps ℤ d) = eps ℂ d := by
  by_cases hd : d ≠ 0
  · simp only [eps,dif_pos hd,PowerSeries.map_expand,map_qPochInfPS]
  · simp [eps,hd]

private lemma map_Nps :
    PowerSeries.map (Int.castRingHom ℂ) (Nps ℤ) = Nps ℂ := by
  simp only [Nps,normalizedN,numerator,pairPS,map_mul,map_add,map_sub,map_pow,
    map_ofNat,PowerSeries.map_X,map_eps]

private lemma Nps_zero (n : ℕ) (hn : n ≤ 288) : (Nps ℂ).coeff n=0 := by
  rw [← map_Nps,PowerSeries.coeff_map,Nps_int_zero n hn,map_zero]

private lemma Dps_zero_coeff : (Dps ℂ).coeff 0=1 := by
  simp [Dps,denominatorN,pairPS,eps,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_qPochInfPS]

-- All the following series realizations assert actual complex HasSum.
private def Realizes (p : PowerSeries ℂ) (q a : ℂ) : Prop :=
  HasSum (fun n : ℕ => p.coeff n*q^n) a

private lemma r_X (q : ℂ) (m : ℕ) : Realizes (PowerSeries.X^m) q (q^m) := by
  unfold Realizes
  have h := hasSum_single
    (f := fun n : ℕ => ((PowerSeries.X : PowerSeries ℂ)^m).coeff n*q^n)
    m (fun n hn => by simp [PowerSeries.coeff_X_pow,hn])
  simpa [PowerSeries.coeff_X_pow] using h

private lemma r_C (q c : ℂ) : Realizes (PowerSeries.C c) q c := by
  unfold Realizes
  have h := hasSum_single
    (f := fun n : ℕ => (PowerSeries.C c).coeff n*q^n)
    0 (fun n hn => by simp [PowerSeries.coeff_C,hn])
  simpa [PowerSeries.coeff_C] using h

private lemma r_nat (q : ℂ) (n : ℕ) : Realizes (n : PowerSeries ℂ) q (n : ℂ) := by
  simpa using r_C q (n : ℂ)

private lemma r_add {p r : PowerSeries ℂ} {q a b : ℂ}
    (hp : Realizes p q a) (hr : Realizes r q b) : Realizes (p+r) q (a+b) := by
  unfold Realizes at *
  simpa only [map_add,add_mul] using hp.add hr

private lemma r_sub {p r : PowerSeries ℂ} {q a b : ℂ}
    (hp : Realizes p q a) (hr : Realizes r q b) : Realizes (p-r) q (a-b) := by
  unfold Realizes at *
  simpa only [map_sub,sub_mul] using hp.sub hr

private lemma r_mul {p r : PowerSeries ℂ} {q a b : ℂ}
    (hp : Realizes p q a) (hr : Realizes r q b) : Realizes (p*r) q (a*b) :=
  hasSum_coeff_mul643 p r q a b hp hr

private lemma r_pow {p : PowerSeries ℂ} {q a : ℂ}
    (hp : Realizes p q a) (n : ℕ) : Realizes (p^n) q (a^n) := by
  induction n with
  | zero => simpa only [pow_zero] using r_X q 0
  | succ n ih => simpa only [pow_succ] using r_mul ih hp

private lemma r_eps (d : ℕ) (hd : d ≠ 0) (q : ℂ) (hq : ‖q‖ < 1) :
    Realizes (eps ℂ d) q (eulerDisk643 (q^d)) := by
  have hqd : ‖q^d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hd
  let g : ℕ → ℕ := fun n => d*n
  have hi : Function.Injective g := fun a b h => mul_left_cancel₀ hd h
  have hout : ∀ n ∉ Set.range g, (eps ℂ d).coeff n*q^n=0 := by
    intro n hn
    have hnd : ¬ d ∣ n := by
      rintro ⟨k,hk⟩
      exact hn ⟨k,hk.symm⟩
    simp only [eps,dif_pos hd,PowerSeries.coeff_expand,if_neg hnd,zero_mul]
  unfold Realizes
  apply (hi.hasSum_iff hout).mp
  have h := hasSum_qPochInfPS_complex643 (q^d) hqd
  convert h using 1
  funext n
  change (eps ℂ d).coeff (d*n)*q^(d*n)=(qPochInfPS ℂ).coeff n*(q^d)^n
  rw [eps,dif_pos hd,PowerSeries.coeff_expand_mul,pow_mul]

private noncomputable def pairValue (q : ℂ) (d : ℕ) : ℂ :=
  eulerDisk643 (q^d)*eulerDisk643 (q^(55*d))

private lemma r_pair (q : ℂ) (hq : ‖q‖ < 1) (d : ℕ) (hd : d ≠ 0) :
    Realizes (pairPS ℂ d) q (pairValue q d) := by
  exact r_mul (r_eps d hd q hq) (r_eps (55*d) (Nat.mul_ne_zero (by decide) hd) q hq)

private lemma r_numerator {q t a b s : ℂ} {T A B S : PowerSeries ℂ}
    (ht : Realizes T q t) (ha : Realizes A q a) (hb : Realizes B q b)
    (hs : Realizes S q s) :
    Realizes (numerator T A B S) q (numerator t a b s) := by
  unfold numerator
  have hp := r_sub (r_sub ht ha) hb
  have hr := r_mul (r_mul (r_nat q 4) ha) hb
  have hw := r_add (r_mul (r_sub (r_sub hs ha) hb) ht) (r_mul ha hb)
  exact r_sub (r_mul hw (r_pow (r_sub (r_pow hp 2) hw) 2))
    (r_mul (r_mul hr ht) (r_sub (r_pow hp 3) (r_mul hr ht)))

private lemma r_N (q : ℂ) (hq : ‖q‖ < 1) :
    Realizes (Nps ℂ) q
      (normalizedN q (pairValue q 1) (pairValue q 2) (pairValue q 4) (pairValue q 8)) := by
  have hx := r_pair q hq 1 (by decide)
  have hy := r_pair q hq 2 (by decide)
  have hz := r_pair q hq 4 (by decide)
  have hw := r_pair q hq 8 (by decide)
  unfold Nps normalizedN
  apply r_numerator
  · exact r_mul (r_pow hy 7) (r_pow hw 2)
  · exact r_mul (r_mul (r_mul (r_mul (r_mul (r_nat q 2) (r_X q 7)) hx)
      (r_pow hz 2)) (r_pow hy 4)) (r_pow hw 2)
  · exact r_mul (r_mul (r_mul (r_pow hx 2) hz) (r_pow hy 4)) (r_pow hw 2)
  · exact r_add (r_mul (r_pow hx 2) (r_pow hz 7))
      (r_mul (r_mul (r_mul (r_mul (r_mul (r_nat q 4) (r_X q 28))
        (r_pow hx 2)) hz) (r_pow hy 2)) (r_pow hw 4))

private lemma r_D (q : ℂ) (hq : ‖q‖ < 1) :
    Realizes (Dps ℂ) q
      (denominatorN (pairValue q 1) (pairValue q 2) (pairValue q 4) (pairValue q 8)) := by
  unfold Dps denominatorN
  exact r_mul (r_mul (r_mul (r_pow (r_pair q hq 1 (by decide)) 8)
    (r_pow (r_pair q hq 2 (by decide)) 22))
    (r_pow (r_pair q hq 4 (by decide)) 8)) (r_pow (r_pair q hq 8 (by decide)) 12)

private noncomputable def phase (z : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ)*Complex.I*z/12)

private lemma phase24 (z : ℂ) : phase z^24=Function.Periodic.qParam 1 z := by
  unfold phase Function.Periodic.qParam
  rw [← Complex.exp_nsmul]
  congr 1
  norm_num [nsmul_eq_mul] <;> ring

private lemma eta_scaled (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d:ℂ)*z)=
      phase z^d*eulerDisk643 (Function.Periodic.qParam 1 z^d) := by
  have hp : Complex.exp ((Real.pi : ℂ)*Complex.I*((d:ℂ)*z)/12)=phase z^d := by
    unfold phase
    rw [← Complex.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul] <;> ring
  have hq : EtaProductPhase.q ((d:ℂ)*z)=Function.Periodic.qParam 1 z^d := by
    unfold EtaProductPhase.q Function.Periodic.qParam
    rw [← Complex.exp_nsmul]
    congr 1
    simp [nsmul_eq_mul] <;> ring
  rw [EtaSTTransform.eta_eq_etaProduct,EtaProductPhase.etaProduct,hp,hq]
  <;> rfl

private noncomputable def etaPair (d : ℕ) (z : ℂ) : ℂ :=
  ModularForm.eta ((d:ℂ)*z)*ModularForm.eta (((55*d:ℕ):ℂ)*z)

private lemma etaPair_value (d : ℕ) (z : ℂ) :
    etaPair d z=phase z^(56*d)*pairValue (Function.Periodic.qParam 1 z) d := by
  unfold etaPair pairValue
  rw [eta_scaled d,eta_scaled (55*d),show 56*d=d+55*d by omega,pow_add]
  ring

private def etaNumer {F : Type*} [CommRing F] (x y z w : F) : F :=
  numerator (y^7*w^2) (2*x*z^2*y^4*w^2) (x^2*z*y^4*w^2)
    (x^2*z^7+4*x^2*z*y^2*w^4)

private lemma etaNumer_value (z : ℂ) :
    etaNumer (etaPair 1 z) (etaPair 2 z) (etaPair 4 z) (etaPair 8 z) =
      (Function.Periodic.qParam 1 z)^420 *
        normalizedN (Function.Periodic.qParam 1 z)
          (pairValue (Function.Periodic.qParam 1 z) 1)
          (pairValue (Function.Periodic.qParam 1 z) 2)
          (pairValue (Function.Periodic.qParam 1 z) 4)
          (pairValue (Function.Periodic.qParam 1 z) 8) := by
  let q := Function.Periodic.qParam 1 z
  let x := pairValue q 1
  let y := pairValue q 2
  let v := pairValue q 4
  let w := pairValue q 8
  have h1 : etaPair 1 z=phase z^56*x := by simpa [x,q] using etaPair_value 1 z
  have h2 : etaPair 2 z=phase z^112*y := by simpa [y,q] using etaPair_value 2 z
  have h4 : etaPair 4 z=phase z^224*v := by simpa [v,q] using etaPair_value 4 z
  have h8 : etaPair 8 z=phase z^448*w := by simpa [w,q] using etaPair_value 8 z
  have hq : q=phase z^24 := (phase24 z).symm
  change etaNumer (etaPair 1 z) (etaPair 2 z) (etaPair 4 z) (etaPair 8 z) =
    q^420*normalizedN q x y v w
  rw [etaNumer,h1,h2,h4,h8]
  have ht : (phase z^112*y)^7*(phase z^448*w)^2=q^70*(y^7*w^2) := by
    rw [hq]; ring
  have ha : 2*(phase z^56*x)*(phase z^224*v)^2*(phase z^112*y)^4*
      (phase z^448*w)^2=q^70*(2*q^7*x*v^2*y^4*w^2) := by
    rw [hq]; ring
  have hb : (phase z^56*x)^2*(phase z^224*v)*(phase z^112*y)^4*
      (phase z^448*w)^2=q^70*(x^2*v*y^4*w^2) := by
    rw [hq]; ring
  have hs : (phase z^56*x)^2*(phase z^224*v)^7+
      4*(phase z^56*x)^2*(phase z^224*v)*(phase z^112*y)^2*
        (phase z^448*w)^4=q^70*(x^2*v^7+4*q^28*x^2*v*y^2*w^4) := by
    rw [hq]; ring
  rw [ht,ha,hb,hs,numerator_scale,normalizedN]
  rw [← pow_mul] <;> norm_num

private lemma etaD_value (z : ℂ) :
    denominatorN (etaPair 1 z) (etaPair 2 z) (etaPair 4 z) (etaPair 8 z)=
      (Function.Periodic.qParam 1 z)^420 *
        denominatorN (pairValue (Function.Periodic.qParam 1 z) 1)
          (pairValue (Function.Periodic.qParam 1 z) 2)
          (pairValue (Function.Periodic.qParam 1 z) 4)
          (pairValue (Function.Periodic.qParam 1 z) 8) := by
  simp only [denominatorN,etaPair_value]
  rw [← phase24 z]
  norm_num <;> ring


-- The 58 signed eta rows of the weight-four residual.
private structure EtaRow where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  w : ℤ

private def erow : Fin 58 → EtaRow :=
  ![⟨-6, 13, -1, -2, 1⟩,
    ⟨-4, 7, 3, -2, 4⟩,
    ⟨-2, 7, 1, -2, 1⟩,
    ⟨-4, 6, 6, -4, -2⟩,
    ⟨-4, 8, 0, 0, 16⟩,
    ⟨-3, 3, 8, -4, 2⟩,
    ⟨-3, 5, 2, 0, -16⟩,
    ⟨-2, 3, 7, -4, 1⟩,
    ⟨-2, 5, 1, 0, -8⟩,
    ⟨-2, 1, 7, -2, 28⟩,
    ⟨0, 1, 5, -2, 4⟩,
    ⟨-2, 0, 10, -4, -8⟩,
    ⟨-2, 2, 4, 0, -64⟩,
    ⟨-1, 0, 9, -4, -2⟩,
    ⟨-1, 2, 3, 0, 16⟩,
    ⟨2, 1, 3, -2, 1⟩,
    ⟨0, 0, 8, -4, -2⟩,
    ⟨0, 2, 2, 0, 16⟩,
    ⟨-2, -1, 13, -6, 1⟩,
    ⟨-2, 3, 1, 2, 112⟩,
    ⟨-6, 15, -7, 2, 4⟩,
    ⟨-4, 9, -3, 2, 16⟩,
    ⟨-2, 9, -5, 2, 4⟩,
    ⟨-4, 10, -6, 4, -32⟩,
    ⟨-3, 7, -4, 4, 32⟩,
    ⟨-2, 7, -5, 4, 16⟩,
    ⟨0, 3, -1, 2, 16⟩,
    ⟨-2, 4, -2, 4, -128⟩,
    ⟨-1, 4, -3, 4, -32⟩,
    ⟨2, 3, -3, 2, 4⟩,
    ⟨0, 4, -4, 4, -32⟩,
    ⟨-2, 5, -5, 6, 64⟩,
    ⟨-7, 17, -6, 0, -2⟩,
    ⟨-6, 14, -4, 0, 8⟩,
    ⟨-5, 14, -5, 0, 2⟩,
    ⟨-5, 11, -2, 0, -24⟩,
    ⟨-4, 11, -3, 0, 12⟩,
    ⟨-3, 11, -4, 0, 6⟩,
    ⟨-3, 8, -1, 0, -24⟩,
    ⟨-2, 8, -2, 0, 16⟩,
    ⟨-1, 8, -3, 0, -6⟩,
    ⟨-1, 5, 0, 0, 24⟩,
    ⟨0, 5, -1, 0, 12⟩,
    ⟨1, 5, -2, 0, -2⟩,
    ⟨-6, 17, -7, 0, -1⟩,
    ⟨-4, 14, -6, 0, 2⟩,
    ⟨-2, 11, -5, 0, -3⟩,
    ⟨0, 8, -4, 0, 2⟩,
    ⟨2, 5, -3, 0, -1⟩,
    ⟨-3, 7, 2, -2, -4⟩,
    ⟨-3, 9, -4, 2, -16⟩,
    ⟨-2, 4, 4, -2, 8⟩,
    ⟨-2, 6, -2, 2, 32⟩,
    ⟨-1, 4, 3, -2, 4⟩,
    ⟨-1, 6, -3, 2, 16⟩,
    ⟨1, 2, 1, 0, 24⟩,
    ⟨2, 2, 0, 0, 8⟩,
    ⟨3, 2, -1, 0, 2⟩]

private def drow : EtaRow := ⟨8,22,8,12,0⟩

private def exps (r : EtaRow) (d : ℕ) : ℤ :=
  if d=1 ∨ d=55 then r.a else if d=2 ∨ d=110 then r.b else
    if d=4 ∨ d=220 then r.c else if d=8 ∨ d=440 then r.d else 0

private lemma divisors440 : (440:ℕ).divisors =
    {1,2,4,5,8,10,11,20,22,40,44,55,88,110,220,440} := by decide

private def charRoot (k : ℕ) (r : EtaRow) : ℚ :=
  (55:ℚ)^(k/2)*(2:ℚ)^(r.b+2*r.c+3*r.d)

-- Scale the signed cusp sum by 440, so that the certificate is integral.
private lemma cusp440_of_int (r : ℕ → ℤ) (c : ℕ)
    (h : 0 ≤ ∑ d ∈ (440:ℕ).divisors,
      (Nat.gcd c d : ℤ)^2 * r d * ((440 / d : ℕ) : ℤ)) :
    0 ≤ etaQuotientCuspOrder 440 c r := by
  unfold etaQuotientCuspOrder
  apply mul_nonneg
  · exact div_nonneg (etaQuotientCuspWidth_pos 440 c (by decide)).le (by norm_num)
  · have he :
        (∑ d ∈ (440:ℕ).divisors,
          (Nat.gcd c d : ℚ)^2 * (r d : ℚ) / (d : ℚ)) * 440 =
        ((∑ d ∈ (440:ℕ).divisors,
          (Nat.gcd c d : ℤ)^2 * r d * ((440 / d : ℕ) : ℤ) : ℤ) : ℚ) := by
      rw [Finset.sum_mul, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro d hd
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]
      ring
    have hq : (0 : ℚ) ≤
        ((∑ d ∈ (440:ℕ).divisors,
          (Nat.gcd c d : ℤ)^2 * r d * ((440 / d : ℕ) : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast h
    rw [← he] at hq
    linarith only [hq]

/-- Exponent sums over the divisors of 440 only see the eight divisors `d` and `55*d`
with `d ∣ 8`. -/
private lemma sum_exps (f : ℕ → ℤ) (r : EtaRow) :
    ∑ d ∈ (440:ℕ).divisors, f d * exps r d =
      r.a*(f 1+f 55)+r.b*(f 2+f 110)+r.c*(f 4+f 220)+r.d*(f 8+f 440) := by
  rw [divisors440]
  simp [Finset.sum_insert,exps]
  ring

private lemma prod_exps (f : ℕ → ℚ) (r : EtaRow) :
    ∏ d ∈ (440:ℕ).divisors, f d ^ exps r d =
      (f 1*f 55)^r.a*(f 2*f 110)^r.b*(f 4*f 220)^r.c*(f 8*f 440)^r.d := by
  rw [divisors440]
  simp [Finset.prod_insert,exps,mul_zpow]
  ring

private lemma charArg_exps (r : EtaRow) :
    etaCharacterArgument 440 (exps r) = (55:ℚ)^r.a*220^r.b*880^r.c*3520^r.d := by
  unfold etaCharacterArgument
  rw [prod_exps (fun d => (d:ℚ)) r]
  norm_num

private lemma char_square (r : EtaRow) (k : ℕ) (hk : Even k)
    (hs : r.a+r.b+r.c+r.d = k) :
    etaCharacterArgument 440 (exps r) = charRoot k r^2 := by
  have h55 : (55:ℚ) ≠ 0 := by norm_num
  have h2 : (2:ℚ) ≠ 0 := by norm_num
  obtain ⟨m,rfl⟩ := hk
  have hm : (m+m)/2 = m := by omega
  rw [charArg_exps,charRoot,hm,mul_pow,← pow_mul,
    ← zpow_natCast ((2:ℚ)^(r.b+2*r.c+3*r.d)) 2,← zpow_mul,
    show (220:ℚ) = 55*2^(2:ℤ) by norm_num,show (880:ℚ) = 55*2^(4:ℤ) by norm_num,
    show (3520:ℚ) = 55*2^(6:ℤ) by norm_num,mul_zpow,mul_zpow,mul_zpow,
    ← zpow_mul,← zpow_mul,← zpow_mul,← zpow_natCast (55:ℚ) (m*2)]
  have e1 : ((m*2 : ℕ) : ℤ) = r.a+r.b+r.c+r.d := by
    rw [hs]
    push_cast
    ring
  have e2 : (r.b+2*r.c+3*r.d)*((2:ℕ):ℤ) = 2*r.b+4*r.c+6*r.d := by
    push_cast
    ring
  rw [e1,e2,zpow_add₀ h55,zpow_add₀ h55,zpow_add₀ h55,zpow_add₀ h2,zpow_add₀ h2]
  ring

/-- Scaled order at the cusp `1/c` of the eta quotient of a row. -/
private def cuspValue (c : ℕ) (r : EtaRow) : ℤ :=
  r.a*((Nat.gcd c 1:ℤ)^2*440+(Nat.gcd c 55:ℤ)^2*8)+
    r.b*((Nat.gcd c 2:ℤ)^2*220+(Nat.gcd c 110:ℤ)^2*4)+
    r.c*((Nat.gcd c 4:ℤ)^2*110+(Nat.gcd c 220:ℤ)^2*2)+
    r.d*((Nat.gcd c 8:ℤ)^2*55+(Nat.gcd c 440:ℤ)^2*1)

/-- The arithmetic conditions of the eta-quotient criterion for a row of weight `k`. -/
private def rowOK (k : ℕ) (r : EtaRow) : Bool :=
  decide (r.a+r.b+r.c+r.d = k) &&
    decide ((56*r.a+112*r.b+224*r.c+448*r.d) % 24 = 0) &&
    decide ((448*r.a+224*r.b+112*r.c+56*r.d) % 24 = 0) &&
    [1,2,4,5,8,10,11,20,22,40,44,55,88,110,220,440].all (fun c => decide (0 ≤ cuspValue c r))

private lemma criterion_of_rowOK (k : ℕ) (r : EtaRow) (hk : Even k) (h : rowOK k r = true) :
    EtaQuotientCriterion 440 (exps r) k := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hs,hinf⟩,hzero⟩,hcusp⟩ := h
  refine ⟨by norm_num,by positivity,?_,?_,?_,?_,⟨charRoot k r,char_square r k hk hs⟩,?_⟩
  · rw [etaQuotientWeight_eq_iff]
    have h1 := sum_exps (fun _ => 1) r
    simp only [one_mul] at h1
    rw [h1]
    linarith
  · obtain ⟨m,rfl⟩ := hk
    exact ⟨m,by push_cast; ring⟩
  · unfold etaInfinityNumerator
    rw [sum_exps (fun d => (d:ℤ)) r]
    convert Int.dvd_of_emod_eq_zero hinf using 1
    push_cast
    ring
  · unfold etaZeroNumerator
    rw [sum_exps (fun d => ((440/d:ℕ):ℤ)) r]
    convert Int.dvd_of_emod_eq_zero hzero using 1
    simp only [Nat.reduceDiv,Nat.cast_ofNat,Nat.cast_one]
    ring
  · intro c hc
    apply cusp440_of_int
    have h1 := sum_exps (fun d => (Nat.gcd c d:ℤ)^2*((440/d:ℕ):ℤ)) r
    have h2 : ∑ d ∈ (440:ℕ).divisors, (Nat.gcd c d:ℤ)^2*exps r d*((440/d:ℕ):ℤ) =
        ∑ d ∈ (440:ℕ).divisors, (Nat.gcd c d:ℤ)^2*((440/d:ℕ):ℤ)*exps r d :=
      Finset.sum_congr rfl (fun d _ => by ring)
    have h3 : ∑ d ∈ (440:ℕ).divisors, (Nat.gcd c d:ℤ)^2*exps r d*((440/d:ℕ):ℤ) =
        cuspValue c r := by
      rw [h2,h1,cuspValue]
      simp only [Nat.reduceDiv,Nat.cast_ofNat,Nat.cast_one]
    rw [h3]
    rw [divisors440] at hc
    exact hcusp c (by simpa using hc)

private lemma rows_ok : ∀ i : Fin 58, rowOK 4 (erow i) = true := by
  decide +kernel

private theorem rowCriterion (i : Fin 58) :
    EtaQuotientCriterion 440 (exps (erow i)) 4 :=
  criterion_of_rowOK 4 (erow i) ⟨2,rfl⟩ (rows_ok i)

private theorem dCriterion : EtaQuotientCriterion 440 (exps drow) 50 :=
  criterion_of_rowOK 50 drow ⟨25,rfl⟩ (by decide +kernel)

private noncomputable def pairMon (r : EtaRow) (a b c d : ℂ) : ℂ :=
  a^r.a*b^r.b*c^r.c*d^r.d

private lemma eta_row (r : EtaRow) (z : ℂ) :
    etaQuotient 440 (exps r) z =
      pairMon r (etaPair 1 z) (etaPair 2 z) (etaPair 4 z) (etaPair 8 z) := by
  unfold etaQuotient pairMon etaPair
  rw [divisors440]
  simp [Finset.prod_insert,exps,mul_zpow] <;> ac_rfl

private lemma eta_drow (z : ℂ) :
    etaQuotient 440 (exps drow) z =
      denominatorN (etaPair 1 z) (etaPair 2 z) (etaPair 4 z) (etaPair 8 z) := by
  rw [eta_row]
  norm_num [pairMon,drow,denominatorN]

private def clearedMon (r : EtaRow) (a b c d : ℂ) : ℂ :=
  a^(r.a+8).toNat*b^(r.b+22).toNat*c^(r.c+8).toNat*d^(r.d+12).toNat

private lemma zpow_clear (a : ℂ) (ha : a ≠ 0) (r : ℤ) (n : ℕ)
    (h : 0 ≤ r+(n:ℤ)) : a^r*a^n=a^(r+(n:ℤ)).toNat := by
  rw [← zpow_natCast a n,← zpow_add₀ ha,← zpow_natCast a (r+(n:ℤ)).toNat,
    Int.toNat_of_nonneg h]

private lemma row_clear (i : Fin 58) (a b c d : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    pairMon (erow i) a b c d*denominatorN a b c d=
      clearedMon (erow i) a b c d := by
  have h1 : 0 ≤ (erow i).a+8 := by fin_cases i <;> decide
  have h2 : 0 ≤ (erow i).b+22 := by fin_cases i <;> decide
  have h3 : 0 ≤ (erow i).c+8 := by fin_cases i <;> decide
  have h4 : 0 ≤ (erow i).d+12 := by fin_cases i <;> decide
  unfold pairMon denominatorN clearedMon
  calc
    _ = (a^(erow i).a*a^8)*(b^(erow i).b*b^22)*
        (c^(erow i).c*c^8)*(d^(erow i).d*d^12) := by ring
    _ = _ := by
      rw [zpow_clear a ha _ 8 (by simpa using h1),
        zpow_clear b hb _ 22 (by simpa using h2),
        zpow_clear c hc _ 8 (by simpa using h3),
        zpow_clear d hd _ 12 (by simpa using h4)] <;> (first | rfl | norm_num)

private lemma cleared_sum (a b c d : ℂ) :
    (∑ i : Fin 58, ((erow i).w:ℂ)*clearedMon (erow i) a b c d)=
      etaNumer a b c d := by
  norm_num [Fin.sum_univ_succ,erow,clearedMon,etaNumer,numerator]
  <;> (try simp only [
    show (1:ℤ).toNat = 1 by decide, show (2:ℤ).toNat = 2 by decide, show (3:ℤ).toNat = 3 by decide,
    show (4:ℤ).toNat = 4 by decide, show (5:ℤ).toNat = 5 by decide, show (6:ℤ).toNat = 6 by decide,
    show (7:ℤ).toNat = 7 by decide, show (8:ℤ).toNat = 8 by decide, show (9:ℤ).toNat = 9 by decide,
    show (10:ℤ).toNat = 10 by decide, show (11:ℤ).toNat = 11 by decide, show (12:ℤ).toNat = 12 by decide,
    show (13:ℤ).toNat = 13 by decide, show (14:ℤ).toNat = 14 by decide, show (15:ℤ).toNat = 15 by decide,
    show (16:ℤ).toNat = 16 by decide, show (17:ℤ).toNat = 17 by decide, show (18:ℤ).toNat = 18 by decide,
    show (21:ℤ).toNat = 21 by decide, show (22:ℤ).toNat = 22 by decide, show (23:ℤ).toNat = 23 by decide,
    show (24:ℤ).toNat = 24 by decide, show (25:ℤ).toNat = 25 by decide, show (26:ℤ).toNat = 26 by decide,
    show (27:ℤ).toNat = 27 by decide, show (28:ℤ).toNat = 28 by decide, show (29:ℤ).toNat = 29 by decide,
    show (30:ℤ).toNat = 30 by decide, show (31:ℤ).toNat = 31 by decide, show (32:ℤ).toNat = 32 by decide,
    show (33:ℤ).toNat = 33 by decide, show (35:ℤ).toNat = 35 by decide, show (36:ℤ).toNat = 36 by decide,
    show (37:ℤ).toNat = 37 by decide, show (39:ℤ).toNat = 39 by decide])
  <;> ring

private lemma etaPair_ne (d : ℕ) (hd : 0 < d) (τ : ℍ) : etaPair d (τ:ℂ) ≠ 0 := by
  have h (n : ℕ) (hn : 0 < n) : (n:ℂ)*(τ:ℂ) ∈ upperHalfPlaneSet := by
    change 0 < ((n:ℂ)*(τ:ℂ)).im
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    simpa [Complex.mul_im] using mul_pos hnR τ.im_pos
  exact mul_ne_zero (ModularForm.eta_ne_zero (h d hd))
    (ModularForm.eta_ne_zero (h (55*d) (Nat.mul_pos (by decide) hd)))

-- The residual itself is weight 4. Multiplying by the positive eta
-- denominator of weight 50 is only for the coefficient bridge.
private theorem etaNumer_zero (τ : ℍ) :
    etaNumer (etaPair 1 (τ:ℂ)) (etaPair 2 (τ:ℂ))
      (etaPair 4 (τ:ℂ)) (etaPair 8 (τ:ℂ))=0 := by
  classical
  choose F hF using fun i : Fin 58 =>
    etaQuotientModularCriterion 440 (exps (erow i)) 4 (rowCriterion i)
  obtain ⟨D,hD⟩ := etaQuotientModularCriterion 440 (exps drow) 50 dCriterion
  let G : ModularForm (Gamma0Real 440) 4 :=
    ∑ i : Fin 58, ((erow i).w:ℂ) • F i
  have hGD (z : ℍ) : (G.mul D) z =
      etaNumer (etaPair 1 (z:ℂ)) (etaPair 2 (z:ℂ))
        (etaPair 4 (z:ℂ)) (etaPair 8 (z:ℂ)) := by
    change G z*D z=_
    rw [hD,eta_drow]
    have hG : G z=∑ i : Fin 58, ((erow i).w:ℂ)*
        pairMon (erow i) (etaPair 1 (z:ℂ)) (etaPair 2 (z:ℂ))
          (etaPair 4 (z:ℂ)) (etaPair 8 (z:ℂ)) := by
      let evalZ : ModularForm (Gamma0Real 440) 4 →+ ℂ :=
        { toFun := fun f => f z
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change evalZ (∑ i : Fin 58, ((erow i).w:ℂ) • F i) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      change ((erow i).w:ℂ) * F i z = _
      rw [hF i z, eta_row]
    rw [hG,Finset.sum_mul]
    simp_rw [mul_assoc,row_clear _ _ _ _ _
      (etaPair_ne 1 (by decide) z) (etaPair_ne 2 (by decide) z)
      (etaPair_ne 4 (by decide) z) (etaPair_ne 8 (by decide) z)]
    exact cleared_sum _ _ _ _
  have hp := gamma0_one_mem_strictPeriods 440
  have hDexp : UpperHalfPlane.qExpansion 1 D =
      (PowerSeries.X:PowerSeries ℂ)^420*Dps ℂ := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique
      (c := fun m : ℕ => ((PowerSeries.X:PowerSeries ℂ)^420*Dps ℂ).coeff m)
      (f := D) (by norm_num : (0:ℝ)<1) hp ?_ n
    intro z
    rw [hD z,eta_drow,etaD_value]
    have hz : ‖Function.Periodic.qParam 1 (z:ℂ)‖<1 :=
      Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos
    simpa only [Realizes,smul_eq_mul] using r_mul (r_X _ 420) (r_D _ hz)
  have hGDexp : UpperHalfPlane.qExpansion 1 (G.mul D) =
      (PowerSeries.X:PowerSeries ℂ)^420*Nps ℂ := by
    ext n
    symm
    refine ModularFormClass.qExpansion_coeff_unique
      (c := fun m : ℕ => ((PowerSeries.X:PowerSeries ℂ)^420*Nps ℂ).coeff m)
      (f := G.mul D) (by norm_num : (0:ℝ)<1) hp ?_ n
    intro z
    rw [hGD z,etaNumer_value]
    have hz : ‖Function.Periodic.qParam 1 (z:ℂ)‖<1 :=
      Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos
    simpa only [Realizes,smul_eq_mul] using r_mul (r_X _ 420) (r_N _ hz)
  have hm := ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1) hp G D
  rw [hGDexp,hDexp] at hm
  have hc : (PowerSeries.X:PowerSeries ℂ)^420*Nps ℂ =
      PowerSeries.X^420*(UpperHalfPlane.qExpansion 1 G*Dps ℂ) := by
    rw [hm]; ring
  have hN : Nps ℂ=UpperHalfPlane.qExpansion 1 G*Dps ℂ :=
    mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) hc
  have hoD : (Dps ℂ).order=0 := by
    apply le_antisymm _ bot_le
    exact PowerSeries.order_le 0 (by rw [Dps_zero_coeff]; norm_num)
  have ho : (Nps ℂ).order=(UpperHalfPlane.qExpansion 1 G).order := by
    rw [hN,PowerSeries.order_mul,hoD,add_zero]
  have horder : (289:ℕ∞) ≤ (Nps ℂ).order :=
    PowerSeries.nat_le_order (Nps ℂ) 289 (fun n hn => Nps_zero n (by omega))
  have hG0 : G=0 := by
    apply sturm_theorem 440 4 (by decide)
    intro n hn
    have hb : SturmBound 440 4=288 := by
      have hpr : Nat.primeFactors 440 = {2,5,11} := by
        first
        | decide +kernel
        | rw [show (440:ℕ)=2*(2*(2*(5*11))) by decide,
            Nat.primeFactors_mul (by decide) (by decide),
            Nat.primeFactors_mul (by decide) (by decide),
            Nat.primeFactors_mul (by decide) (by decide),
            Nat.primeFactors_mul (by decide) (by decide),
            Nat.Prime.primeFactors (by decide : Nat.Prime 2),
            Nat.Prime.primeFactors (by decide : Nat.Prime 5),
            Nat.Prime.primeFactors (by decide : Nat.Prime 11)] <;> decide +kernel
      norm_num [SturmBound, Gamma0_index, gamma0Rad, hpr, Finset.prod_insert]
    rw [hb] at hn
    change (UpperHalfPlane.qExpansion 1 G).coeff n=0
    apply PowerSeries.coeff_of_lt_order
    rw [← ho]
    exact lt_of_lt_of_le (by exact_mod_cast (show n<289 by omega)) horder
  rw [← hGD τ,hG0]
  change (0:ℂ)*D τ=0
  exact zero_mul _

private theorem normalized_zero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    normalizedN q (pairValue q 1) (pairValue q 2) (pairValue q 4) (pairValue q 8)=0 := by
  let τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one (by norm_num) hq hq0⟩
  have hτ : Function.Periodic.qParam 1 (τ:ℂ)=q :=
    Function.Periodic.qParam_right_inv (by norm_num) hq0
  have h := etaNumer_zero τ
  rw [etaNumer_value,hτ] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hq0)


open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter03.RRDegreeTwoAnalytic (poch_cast)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ClassInvariantBridge
open RNotes.PartI.Chapter05.ThetaConstants

private noncomputable abbrev E (q : ℝ) : ℝ := qPochR q q

private lemma powlt (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : q^n < 1 := pow_lt_one₀ h0.le h1 hn

private lemma Epos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < E q :=
  qPochR_pos _ _ (by simpa [abs_of_pos h0] using h1)
    (by simpa [abs_of_pos h0] using h1)

private lemma realPoch_eq (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q=qPochR a q := by
  have h := congrArg Complex.re (poch_cast a q hq)
  simpa [realQPoch] using h.symm

private lemma theta_euler (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q=E (q^2)^5/(E q^2*E (q^4)^2) ∧
    thetaTwo q=2*q^((1:ℝ)/4)*E (q^4)^2/E (q^2) ∧
    thetaFour q=E q^2/E (q^2) := by
  have hq : |q| < 1 := by simpa [abs_of_pos h0] using h1
  have h20 : 0 < q^2 := pow_pos h0 _
  have h21 := powlt q h0 h1 2 (by decide)
  have hq2 : |q^2|<1 := by simpa [abs_of_pos h20] using h21
  have he1 := Epos q h0 h1
  have he2 := Epos (q^2) h20 h21
  have he4 := Epos (q^4) (pow_pos h0 _) (powlt q h0 h1 4 (by decide))
  have hv : qPochR q (q^2)=E q/E (q^2) :=
    (eq_div_iff he2.ne').2 (qPochR_self_even_odd q hq).symm
  have hw : qPochR (-(q^2)) (q^2)=E (q^4)/E (q^2) := by
    apply (eq_div_iff he2.ne').2
    simpa only [show (q^2)^2=q^4 by ring] using qPochR_neg_mul_self (q^2) hq2
  have hn := qPochR_self_even_odd (-q) (by simpa only [abs_neg] using hq)
  rw [neg_sq] at hn
  have hthree := RNotes.PartI.Chapter17.Degree23EulerProducts.euler_three_real q h0 h1
  change E (-q)*E q*E (q^4)=E (q^2)^3 at hthree
  change E (-q)=qPochR (-q) (q^2)*E (q^2) at hn
  rw [hn] at hthree
  have hu : qPochR (-q) (q^2)=E (q^2)^2/(E q*E (q^4)) := by
    apply (eq_div_iff (mul_ne_zero he1.ne' he4.ne')).2
    apply mul_right_cancel₀ he2.ne'
    linear_combination hthree
  refine ⟨?_,?_,?_⟩
  · rw [thetaThree_product q h0 h1,realPoch_eq _ _ hq2,realPoch_eq _ _ hq2,hu]
    change E (q^2)*(E (q^2)^2/(E q*E (q^4)))^2=_
    field_simp [he1.ne',he4.ne'] <;> ring
  · rw [thetaTwo_product q h0 h1,realPoch_eq _ _ hq2,realPoch_eq _ _ hq2,hw]
    change 2*q^((1:ℝ)/4)*E (q^2)*(E (q^4)/E (q^2))^2=_
    field_simp [he2.ne'] <;> ring
  · rw [thetaFour_product q h0 h1,realPoch_eq _ _ hq2,realPoch_eq _ _ hq2,hv]
    change E (q^2)*(E q/E (q^2))^2=_
    field_simp [he2.ne'] <;> ring

private noncomputable def pairReal (q : ℝ) (d : ℕ) : ℝ :=
  E (q^d)*E ((q^55)^d)

private lemma pairReal_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (d : ℕ) (hd : d ≠ 0) : 0 < pairReal q d := by
  unfold pairReal
  exact mul_pos (Epos _ (pow_pos h0 _) (powlt q h0 h1 d hd))
    (Epos _ (pow_pos (pow_pos h0 55) d)
      (powlt _ (pow_pos h0 55) (powlt q h0 h1 55 (by decide)) d hd))

private lemma Ecast (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (E x:ℂ)=eulerDisk643 (x:ℂ) := by
  rw [show E x=qPochR x x from rfl,poch_cast x x (by simpa [abs_of_pos h0] using h1)]
  unfold qPochhammerInfinity eulerDisk643
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private lemma pair_cast (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (d : ℕ) (hd : d ≠ 0) : (pairReal q d:ℂ)=pairValue (q:ℂ) d := by
  unfold pairReal pairValue
  rw [Complex.ofReal_mul,Ecast _ (pow_pos h0 _) (powlt q h0 h1 d hd),
    Ecast _ (pow_pos (pow_pos h0 55) d)
      (powlt _ (pow_pos h0 55) (powlt q h0 h1 55 (by decide)) d hd),
    Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_pow,← pow_mul]

private noncomputable def ZT (q : ℝ) := thetaThree q*thetaThree (q^55)
private noncomputable def XT (q : ℝ) := thetaTwo q*thetaTwo (q^55)
private noncomputable def YT (q : ℝ) := thetaFour q*thetaFour (q^55)
private noncomputable def TT (q : ℝ) := ZT (q^2)+XT (q^2)

private lemma theta_pairs (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    let x := pairReal q 1
    let y := pairReal q 2
    let z := pairReal q 4
    ZT q=y^5/(x^2*z^2) ∧ XT q=4*q^14*z^2/y ∧ YT q=x^2/y := by
  dsimp only
  have h550 : 0 < q^55 := pow_pos h0 _
  have h551 := powlt q h0 h1 55 (by decide)
  obtain ⟨h3,h2,h4⟩ := theta_euler q h0 h1
  obtain ⟨h3',h2',h4'⟩ := theta_euler (q^55) h550 h551
  have hroot : q^((1:ℝ)/4)*(q^55)^((1:ℝ)/4)=q^14 := by
    have h : (q^55)^((1:ℝ)/4)=q^((55:ℝ)/4) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul h0.le]
      congr 1 <;> norm_num
    rw [h,← Real.rpow_add h0,
      show (1:ℝ)/4+55/4=((14:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have e1 := Epos q h0 h1
  have e2 := Epos (q^2) (pow_pos h0 _) (powlt q h0 h1 2 (by decide))
  have e4 := Epos (q^4) (pow_pos h0 _) (powlt q h0 h1 4 (by decide))
  have f1 := Epos (q^55) h550 h551
  have f2 := Epos ((q^55)^2) (pow_pos h550 _) (powlt _ h550 h551 2 (by decide))
  have f4 := Epos ((q^55)^4) (pow_pos h550 _) (powlt _ h550 h551 4 (by decide))
  refine ⟨?_,?_,?_⟩
  · unfold ZT pairReal
    rw [h3,h3']
    simp only [pow_one]
    field_simp [e1.ne',e4.ne',f1.ne',f4.ne'] <;> ring
  · unfold XT pairReal
    rw [h2,h2']
    calc
      _ = 4*(q^((1:ℝ)/4)*(q^55)^((1:ℝ)/4))*
        (E (q^4)*E ((q^55)^4))^2/(E (q^2)*E ((q^55)^2)) := by
          field_simp [e2.ne',f2.ne'] <;> ring
      _ = _ := by rw [hroot]
  · unfold YT pairReal
    rw [h4,h4']
    simp only [pow_one]
    field_simp [e2.ne',f2.ne'] <;> ring

private lemma pair_square (q : ℝ) (d : ℕ) :
    pairReal (q^2) d=pairReal q (2*d) := by
  unfold pairReal
  rw [pow_mul q 2 d,show (q^2)^55=(q^55)^2 by ring,pow_mul (q^55) 2 d]

private lemma theta_sum (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ZT q^2+XT q^2+YT q^2=2*TT q^2 := by
  have h550 : 0 < q^55 := pow_pos h0 _
  have h551 := powlt q h0 h1 55 (by decide)
  obtain ⟨h3,h4,h2⟩ := theta_duplication q h0 h1
  obtain ⟨h3',h4',h2'⟩ := theta_duplication (q^55) h550 h551
  rw [show (q^55)^2=(q^2)^55 by ring] at h3' h4' h2'
  unfold ZT XT YT TT
  simp only [ZT,XT,mul_pow,h3,h4,h2,h3',h4',h2']
  ring

private lemma positive_square_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a^2=b^2) : a=b := by
  have hh : (a-b)*(a+b)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (add_pos ha hb).ne')

private lemma K_sqrt (a : ℝ) (ha : 0 ≤ a) :
    completeEllipticK (Real.sqrt a)=K a := by
  simp only [completeEllipticK,K,Real.sq_sqrt ha]

private lemma nome_eq (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ellipticNome (Real.sqrt a)=nome a := by
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a)=Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha]
  rw [ellipticNome,hc,K_sqrt a ha,K_sqrt (1-a) (sub_nonneg.mpr ha1)]
  unfold ratioNome nome
  congr 1
  ring

private lemma param_theta (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    let q := nome a
    0 < q ∧ q < 1 ∧
      a = (thetaTwo q/thetaThree q)^4 ∧
      1-a = (thetaFour q/thetaThree q)^4 := by
  dsimp only
  have hk0 := Real.sqrt_pos.mpr ha
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha.le ha1
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [nome_eq a ha.le ha1.le] at h
  refine ⟨h.1,h.2.1,?_,?_⟩
  · calc
      a = (Real.sqrt a)^2 := (Real.sq_sqrt ha.le).symm
      _ = _ := by rw [h.2.2.1]; unfold thetaModulus; ring
  · have hc := h.2.2.2.1
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl at hc
    rw [Real.sq_sqrt ha.le] at hc
    calc
      1-a = (Real.sqrt (1-a))^2 :=
        (Real.sq_sqrt (sub_nonneg.mpr ha1.le)).symm
      _ = _ := by rw [hc]; unfold thetaComplement; ring


private lemma eighth_fourth (t : ℝ) (ht : 0 < t) :
    ((t ^ (4 : ℕ)) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) = t := by
  rw [← Real.rpow_natCast_mul ht.le 4]
  rw [← Real.rpow_mul_natCast ht.le _ 2]
  rw [show ((4 : ℕ) : ℝ) * (1/8) * ((2 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

/-- Entry 17.4.4 is obtained by specializing the modular-form identity
at the real nome and clearing its strictly positive denominator. -/
private theorem degree55 (a b : ℝ) (hdeg : Degree 55 a b) :
    Q a b*(P a b^2-Q a b)^2=R a b*(P a b^3-R a b) := by
  obtain ⟨ha,ha1,hb,hb1,hn⟩ := hdeg
  let q := nome a
  obtain ⟨hq0,hq1,haa,hac⟩ := param_theta a ha ha1
  obtain ⟨_,_,hbb,hbc⟩ := param_theta b hb hb1
  change 0 < q at hq0
  change q < 1 at hq1
  rw [hn] at hbb hbc
  change a=(thetaTwo q/thetaThree q)^4 at haa
  change 1-a=(thetaFour q/thetaThree q)^4 at hac
  change b=(thetaTwo (q^55)/thetaThree (q^55))^4 at hbb
  change 1-b=(thetaFour (q^55)/thetaThree (q^55))^4 at hbc
  have h550 : 0 < q^55 := pow_pos hq0 _
  have h551 := powlt q hq0 hq1 55 (by decide)
  obtain ⟨ht2,ht3,ht4⟩ := theta_constants_pos q hq0 hq1
  obtain ⟨hu2,hu3,hu4⟩ := theta_constants_pos (q^55) h550 h551
  have hZ0 : 0 < ZT q := mul_pos ht3 hu3
  have hX0 : 0 < XT q := mul_pos ht2 hu2
  have hY0 : 0 < YT q := mul_pos ht4 hu4
  have hab : a*b=(XT q/ZT q)^4 := by
    rw [haa,hbb]
    unfold XT ZT
    field_simp [ht3.ne',hu3.ne'] <;> ring
  have hcomp : (1-a)*(1-b)=(YT q/ZT q)^4 := by
    rw [hac,hbc]
    unfold YT ZT
    field_simp [ht3.ne',hu3.ne'] <;> ring
  have hA2 : A a b^2=XT q/ZT q := by
    unfold A rp
    rw [hab]
    exact eighth_fourth _ (div_pos hX0 hZ0)
  have hB2 : B a b^2=YT q/ZT q := by
    unfold B rp
    rw [hcomp]
    exact eighth_fourth _ (div_pos hY0 hZ0)
  have hA0 : 0 < A a b := Real.rpow_pos_of_pos (mul_pos ha hb) _
  have hB0 : 0 < B a b :=
    Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)) _
  have hC : C a b=A a b*B a b := by
    unfold C A B rp
    rw [show a*b*(1-a)*(1-b)=(a*b)*((1-a)*(1-b)) by ring]
    exact Real.mul_rpow (mul_nonneg ha.le hb.le)
      (mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hb1.le))
  have hsa : Real.sqrt (a*b)=(XT q/ZT q)^2 := by
    rw [hab,show (XT q/ZT q)^4=((XT q/ZT q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hsb : Real.sqrt ((1-a)*(1-b))=(YT q/ZT q)^2 := by
    rw [hcomp,show (YT q/ZT q)^4=((YT q/ZT q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hrad : 0 < (1+Real.sqrt (a*b)+Real.sqrt ((1-a)*(1-b)))/2 := by positivity
  have hS0 : 0 < S a b := Real.sqrt_pos.2 hrad
  have hSsq : S a b^2=(1+(XT q/ZT q)^2+(YT q/ZT q)^2)/2 := by
    unfold S
    rw [Real.sq_sqrt hrad.le,hsa,hsb]
  have hSrel : 2*ZT q^2*S a b^2=ZT q^2+XT q^2+YT q^2 := by
    rw [hSsq]
    field_simp [hZ0.ne'] <;> ring
  have h20 : 0 < q^2 := pow_pos hq0 _
  have h21 := powlt q hq0 hq1 2 (by decide)
  obtain ⟨h22,h23,_⟩ := theta_constants_pos (q^2) h20 h21
  obtain ⟨h552,h553,_⟩ := theta_constants_pos ((q^2)^55)
    (pow_pos h20 _) (powlt _ h20 h21 55 (by decide))
  have hT0 : 0 < TT q := add_pos (mul_pos h23 h553) (mul_pos h22 h552)
  have hST : ZT q*S a b=TT q := by
    apply positive_square_eq (mul_pos hZ0 hS0) hT0
    rw [mul_pow]
    linear_combination (1/2:ℝ)*hSrel+(1/2:ℝ)*theta_sum q hq0 hq1
  let x := pairReal q 1
  let y := pairReal q 2
  let z := pairReal q 4
  let w := pairReal q 8
  have hx : 0 < x := pairReal_pos q hq0 hq1 1 (by decide)
  have hy : 0 < y := pairReal_pos q hq0 hq1 2 (by decide)
  have hz : 0 < z := pairReal_pos q hq0 hq1 4 (by decide)
  have hw : 0 < w := pairReal_pos q hq0 hq1 8 (by decide)
  obtain ⟨hZ,hX,hY⟩ := theta_pairs q hq0 hq1
  change ZT q=y^5/(x^2*z^2) at hZ
  change XT q=4*q^14*z^2/y at hX
  change YT q=x^2/y at hY
  have hA : A a b=2*q^7*x*z^2/y^3 := by
    apply positive_square_eq hA0 (by positivity)
    rw [hA2,hX,hZ]
    field_simp [hx.ne',hy.ne',hz.ne'] <;> ring
  have hB : B a b=x^2*z/y^3 := by
    apply positive_square_eq hB0 (by positivity)
    rw [hB2,hY,hZ]
    field_simp [hx.ne',hy.ne',hz.ne'] <;> ring
  obtain ⟨hZ2,hX2,_⟩ := theta_pairs (q^2) h20 h21
  rw [pair_square q 1,pair_square q 2,pair_square q 4] at hZ2
  rw [pair_square q 2,pair_square q 4] at hX2
  change ZT (q^2)=z^5/(y^2*w^2) at hZ2
  change XT (q^2)=4*(q^2)^14*w^2/z at hX2
  have hS : S a b=x^2*z^7/(y^7*w^2)+4*q^28*x^2*z*w^2/y^5 := by
    have h := hST
    unfold TT at h
    rw [hZ,hZ2,hX2] at h
    apply mul_left_cancel₀ (div_ne_zero (pow_ne_zero _ hy.ne')
      (mul_ne_zero (pow_ne_zero _ hx.ne') (pow_ne_zero _ hz.ne')))
    rw [h]
    field_simp [hx.ne',hy.ne',hz.ne',hw.ne'] <;> ring
  have hqC : ‖(q:ℂ)‖<1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0] using hq1
  have hqC0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hc := normalized_zero (q:ℂ) hqC hqC0
  rw [← pair_cast q hq0 hq1 1 (by decide),← pair_cast q hq0 hq1 2 (by decide),
    ← pair_cast q hq0 hq1 4 (by decide),← pair_cast q hq0 hq1 8 (by decide)] at hc
  have hN : normalizedN q x y z w=0 := by
    have hc' : ((normalizedN q x y z w : ℝ) : ℂ) = 0 := by
      calc
        _ = normalizedN (q:ℂ) (x:ℂ) (y:ℂ) (z:ℂ) (w:ℂ) := by
          unfold normalizedN numerator
          dsimp only
          push_cast <;> rfl
        _ = 0 := hc
    exact_mod_cast hc'
  let t := y^7*w^2
  have ht : 0 < t := by dsimp [t]; positivity
  have hna : 2*q^7*x*z^2*y^4*w^2=A a b*t := by
    rw [hA]
    dsimp [t]
    field_simp [hy.ne'] <;> ring
  have hnb : x^2*z*y^4*w^2=B a b*t := by
    rw [hB]
    dsimp [t]
    field_simp [hy.ne'] <;> ring
  have hns : x^2*z^7+4*q^28*x^2*z*y^2*w^4=S a b*t := by
    rw [hS]
    dsimp [t]
    field_simp [hy.ne',hw.ne'] <;> ring
  change numerator t _ _ _=0 at hN
  rw [hna,hnb,hns] at hN
  have hf : numerator t (A a b*t) (B a b*t) (S a b*t)=
      t^6*(Q a b*(P a b^2-Q a b)^2-R a b*(P a b^3-R a b)) := by
    unfold numerator P Q R
    rw [hC]
    ring
  rw [hf] at hN
  exact sub_eq_zero.mp ((mul_eq_zero.mp hN).resolve_left (pow_ne_zero _ ht.ne'))


/-- Entry 17.4.4: `e17404` holds for all parameters. -/
theorem entry_17_4_4 (a b:ℝ) : RNotes.PartI.Chapter17.e17404 a b := by
  exact degree55 a b

end RNotes.PartI.Chapter17.Entry_17_4_4


