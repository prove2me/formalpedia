-- Prove2me | Definitions.hex_27.hex_20.Def_RNotes_PartI_Chapter17_Degree39Certificate
-- name    : RNotes_PartI_Chapter17_Degree39Certificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:01:17.247393+00:00
-- url     : https://prove2.me/theorems/2720abd7-5fbd-503c-b7d0-12978eae23a9
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Degree39Certificate
-- statement:
--   Support module `RNotes.PartI.Chapter17.Degree39Certificate` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 49 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Degree39Certificate of the rnote repository at 4d5ddaa8.

import Definitions.hex_e3.hex_9b.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Series
import Definitions.hex_7f.hex_12.Def_RNotes_PartI_Chapter17_TruncatedResidue

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Vanishing of the first coefficients of the degree-39 polynomial

Let `u, v, w` be the three eta-product power series of `uPS`, `vPS`, `wPS`
and `F` the degree-seven polynomial below. This module proves that the
coefficients of `F u v w` vanish up to `cutoff = 592`, the range required by
the Sturm bound at level 156 and weight 24.

The proof is a Kronecker substitution (`TruncatedResidue`): truncation at degree
`cutoff` followed by evaluation at `2^digitBits` is a ring homomorphism to
`ZMod (2^(digitBits*(cutoff+1)))`. The residue of `F u v w` is computed from
the residues of the eta factors, and it vanishes. Euler's pentagonal theorem
bounds every coefficient of `F u v w` up to the cutoff by an explicit integer
below `2^digitBits`, so all these coefficients vanish.
-/
namespace RNotes.PartI.Chapter17.Degree39Certificate

open RNotes.PartI.Chapter15.Entry1591Series (ep epD epN)
open scoped BigOperators
open RNotes.PartI.Chapter17.TruncatedResidue

noncomputable section

def cutoff : ℕ := 592
def count (d : ℕ) : ℕ := cutoff/d+1

def rowPS (R : Type*) [CommRing R] (a b c s : ℕ) : PowerSeries R :=
  PowerSeries.X^s *
    (epD R 1 (by decide))^a *
    (epD R 39 (by decide))^a *
    (epD R 2 (by decide))^b *
    (epD R 78 (by decide))^b *
    (epD R 4 (by decide))^c *
    (epD R 156 (by decide))^c

def rowFinitePS (a b c s : ℕ) : PowerSeries ℤ :=
  PowerSeries.X^s *
    (epN ℤ 1 (count 1))^a *
    (epN ℤ 39 (count 39))^a *
    (epN ℤ 2 (count 2))^b *
    (epN ℤ 78 (count 78))^b *
    (epN ℤ 4 (count 4))^c *
    (epN ℤ 156 (count 156))^c

def Agrees {R : Type*} [CommRing R] (p q : PowerSeries R) : Prop :=
  ∀ n ≤ cutoff, p.coeff n = q.coeff n

theorem agrees_refl {R : Type*} [CommRing R] (p : PowerSeries R) : Agrees p p :=
  fun _ _ => rfl

theorem agrees_mul {R : Type*} [CommRing R] {p p' q q' : PowerSeries R}
    (hp : Agrees p p') (hq : Agrees q q') : Agrees (p*q) (p'*q') := by
  intro n hn
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t.1+t.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  rw [hp _ (by omega),hq _ (by omega)]

theorem agrees_pow {R : Type*} [CommRing R] {p q : PowerSeries R}
    (hp : Agrees p q) (a : ℕ) : Agrees (p^a) (q^a) := by
  induction a with
  | zero => simpa only [pow_zero] using agrees_refl (1 : PowerSeries R)
  | succ a ih => simpa only [pow_succ] using agrees_mul ih hp

theorem epN_eq_expand (R : Type*) [CommRing R] (d N : ℕ) (hd : d ≠ 0) :
    epN R d N = PowerSeries.expand d hd
      (∏ k ∈ Finset.range N, (1-PowerSeries.X^(k+1))) := by
  simp [epN,map_prod,map_sub,map_pow,PowerSeries.expand_X,← pow_mul]

theorem epD_agrees (d : ℕ) (hd : d ≠ 0) :
    Agrees (epD ℤ d hd) (epN ℤ d (count d)) := by
  intro n hn
  rw [epN_eq_expand ℤ d (count d) hd,epD,
    PowerSeries.coeff_expand,PowerSeries.coeff_expand]
  split_ifs with h
  · unfold ep
    apply RNotesQseries.PartIV.Ch19.coeff_qPochInfPS_eq_coeff_finite_product_of_lt
    unfold count
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn)
  · rfl

theorem row_agrees (a b c s : ℕ) : Agrees (rowPS ℤ a b c s) (rowFinitePS a b c s) := by
  unfold rowPS rowFinitePS
  exact agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_refl _) (agrees_pow (epD_agrees 1 (by decide)) _)) (agrees_pow (epD_agrees 39 (by decide)) _)) (agrees_pow (epD_agrees 2 (by decide)) _)) (agrees_pow (epD_agrees 78 (by decide)) _)) (agrees_pow (epD_agrees 4 (by decide)) _)) (agrees_pow (epD_agrees 156 (by decide)) _)

theorem row_map (a b c s : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (rowPS ℤ a b c s) = rowPS ℂ a b c s := by
  simp [rowPS,epD,ep,PowerSeries.map_expand,
    RNotesQseries.PartIV.Ch19.map_qPochInfPS]

def uPS (R : Type*) [CommRing R] : PowerSeries R := rowPS R 0 3 0 0
def vPS (R : Type*) [CommRing R] : PowerSeries R := 2*rowPS R 1 0 2 5
def wPS (R : Type*) [CommRing R] : PowerSeries R := rowPS R 2 0 1 0

def pp {R : Type*} [CommRing R] (x y z : R) : R := x-(y+z)
def tt {R : Type*} [CommRing R] (x y z : R) : R :=
  x*(y+z)*pp x y z+(y*z)*(5*x+(y+z))
def hh {R : Type*} [CommRing R] (x y z : R) : R := x*x+y*y+z*z
def gg {R : Type*} [CommRing R] (x y z : R) : R :=
  pp x y z*pp x y z*pp x y z-16*x*(y*z)
def F {R : Type*} [CommRing R] (x y z : R) : R :=
  4*pp x y z*tt x y z*tt x y z-gg x y z*hh x y z*hh x y z

-- Pair-polynomial, expressed entirely in variables of the same degree.
def G {R : Type*} [CommRing R] (a b c d : R) : R :=
  4*(a-b)*((a+d)*(a+d)*c+a*((5*d-c)*(5*d-c))+2*((a+d)*(5*d-c)*b))-
    ((a-b)*(a-2*b+c)-16*(a*d))*((a+c-2*d)*(a+c-2*d))

theorem G_eq {R : Type*} [CommRing R] (x y z : R) :
    G (x*x) (x*(y+z)) ((y+z)*(y+z)) (y*z) = x*F x y z := by
  simp only [G,F,tt,gg,hh,pp]
  ring

/-! ## Coefficient bounds -/

/-- Coefficient bound for `rowPS ℤ a b c s`. -/
def rowBound (a b c : ℕ) : ℤ :=
  mulFactor cutoff*(mulFactor cutoff*(mulFactor cutoff*(mulFactor cutoff*(mulFactor cutoff*(mulFactor cutoff*(1*powBound cutoff 1 a)*
    powBound cutoff 1 a)*powBound cutoff 1 b)*powBound cutoff 1 b)*
    powBound cutoff 1 c)*powBound cutoff 1 c)

theorem coeffBound_row (a b c s : ℕ) :
    CoeffBound cutoff (rowPS ℤ a b c s) (rowBound a b c) := by
  have he (d : ℕ) (hd : d ≠ 0) : CoeffBound cutoff (epD ℤ d hd) 1 := coeffBound_eta cutoff d hd
  unfold rowPS rowBound
  exact coeffBound_mul (coeffBound_mul (coeffBound_mul (coeffBound_mul (coeffBound_mul
    (coeffBound_mul (coeffBound_X_pow s) (coeffBound_pow (he 1 _) a))
    (coeffBound_pow (he 39 _) a)) (coeffBound_pow (he 2 _) b))
    (coeffBound_pow (he 78 _) b)) (coeffBound_pow (he 4 _) c))
    (coeffBound_pow (he 156 _) c)

def ppBound (U V W : ℤ) : ℤ := U+(V+W)
def ttBound (U V W : ℤ) : ℤ :=
  mulFactor cutoff*(mulFactor cutoff*(U*(V+W))*ppBound U V W)+mulFactor cutoff*(mulFactor cutoff*(V*W)*(5*U+(V+W)))
def hhBound (U V W : ℤ) : ℤ := mulFactor cutoff*(U*U)+mulFactor cutoff*(V*V)+mulFactor cutoff*(W*W)
def ggBound (U V W : ℤ) : ℤ :=
  mulFactor cutoff*(mulFactor cutoff*(ppBound U V W*ppBound U V W)*ppBound U V W)+
    mulFactor cutoff*(16*U*(mulFactor cutoff*(V*W)))
def FBound (U V W : ℤ) : ℤ :=
  mulFactor cutoff*(mulFactor cutoff*(4*ppBound U V W*ttBound U V W)*ttBound U V W)+
    mulFactor cutoff*(mulFactor cutoff*(ggBound U V W*hhBound U V W)*hhBound U V W)

section Bounds

variable {x y z : PowerSeries ℤ} {U V W : ℤ}

theorem coeffBound_pp (hx : CoeffBound cutoff x U) (hy : CoeffBound cutoff y V)
    (hz : CoeffBound cutoff z W) : CoeffBound cutoff (pp x y z) (ppBound U V W) := by
  unfold pp ppBound
  exact coeffBound_sub hx (coeffBound_add hy hz)

theorem coeffBound_tt (hx : CoeffBound cutoff x U) (hy : CoeffBound cutoff y V)
    (hz : CoeffBound cutoff z W) : CoeffBound cutoff (tt x y z) (ttBound U V W) := by
  have h5 : CoeffBound cutoff (5*x) (5*U) := by
    simpa only [Nat.cast_ofNat] using coeffBound_natMul 5 hx
  have hp := coeffBound_pp hx hy hz
  unfold tt ttBound
  exact coeffBound_add
    (coeffBound_mul (coeffBound_mul hx (coeffBound_add hy hz)) hp)
    (coeffBound_mul (coeffBound_mul hy hz) (coeffBound_add h5 (coeffBound_add hy hz)))

theorem coeffBound_hh (hx : CoeffBound cutoff x U) (hy : CoeffBound cutoff y V)
    (hz : CoeffBound cutoff z W) : CoeffBound cutoff (hh x y z) (hhBound U V W) := by
  unfold hh hhBound
  exact coeffBound_add (coeffBound_add (coeffBound_mul hx hx) (coeffBound_mul hy hy))
    (coeffBound_mul hz hz)

theorem coeffBound_gg (hx : CoeffBound cutoff x U) (hy : CoeffBound cutoff y V)
    (hz : CoeffBound cutoff z W) : CoeffBound cutoff (gg x y z) (ggBound U V W) := by
  have h16 : CoeffBound cutoff (16*x) (16*U) := by
    simpa only [Nat.cast_ofNat] using coeffBound_natMul 16 hx
  have hp := coeffBound_pp hx hy hz
  unfold gg ggBound
  exact coeffBound_sub (coeffBound_mul (coeffBound_mul hp hp) hp)
    (coeffBound_mul h16 (coeffBound_mul hy hz))

theorem coeffBound_F (hx : CoeffBound cutoff x U) (hy : CoeffBound cutoff y V)
    (hz : CoeffBound cutoff z W) : CoeffBound cutoff (F x y z) (FBound U V W) := by
  have hp := coeffBound_pp hx hy hz
  have ht := coeffBound_tt hx hy hz
  have hh' := coeffBound_hh hx hy hz
  have hg := coeffBound_gg hx hy hz
  have h4 : CoeffBound cutoff (4*pp x y z) (4*ppBound U V W) := by
    simpa only [Nat.cast_ofNat] using coeffBound_natMul 4 hp
  unfold F FBound
  exact coeffBound_sub (coeffBound_mul (coeffBound_mul h4 ht) ht)
    (coeffBound_mul (coeffBound_mul hg hh') hh')

end Bounds

theorem coeffBound_uvw :
    CoeffBound cutoff (F (uPS ℤ) (vPS ℤ) (wPS ℤ))
      (FBound (rowBound 0 3 0) (2*rowBound 1 0 2) (rowBound 2 0 1)) := by
  have hv : CoeffBound cutoff (vPS ℤ) (2*rowBound 1 0 2) := by
    simpa only [vPS,Nat.cast_ofNat] using coeffBound_natMul 2 (coeffBound_row 1 0 2 5)
  exact coeffBound_F (coeffBound_row 0 3 0 0) hv (coeffBound_row 2 0 1 0)

/-! ## Residues -/

/-- Bits per coefficient: the coefficient bound of `F u v w` is below `2^digitBits`. -/
def digitBits : ℕ := 850

theorem FBound_lt :
    FBound (rowBound 0 3 0) (2*rowBound 1 0 2) (rowBound 2 0 1) < 2^digitBits := by
  decide +kernel

theorem one_le_cutoff : 1 ≤ cutoff := by
  unfold cutoff
  omega

theorem residueHom_epD (d : ℕ) (hd : d ≠ 0) :
    residueHom cutoff digitBits (epD ℤ d hd) =
      ((etaRes cutoff digitBits d (count d) : ℕ) : ZMod (residueModulus cutoff digitBits)) :=
  residueHom_eta cutoff digitBits d hd one_le_cutoff

/-- Residue of `rowPS ℤ a b c s`. -/
def rowRes (a b c s : ℕ) : ℕ :=
  (2^(digitBits*s)*etaRes cutoff digitBits 1 (count 1)^a*
    etaRes cutoff digitBits 39 (count 39)^a*
    etaRes cutoff digitBits 2 (count 2)^b*etaRes cutoff digitBits 78 (count 78)^b*
    etaRes cutoff digitBits 4 (count 4)^c*etaRes cutoff digitBits 156 (count 156)^c)%
    residueModulus cutoff digitBits

theorem rowRes_cast (a b c s : ℕ) :
    ((rowRes a b c s : ℕ) : ZMod (residueModulus cutoff digitBits)) =
      residueHom cutoff digitBits (rowPS ℤ a b c s) := by
  unfold rowRes rowPS
  rw [ZMod.natCast_mod]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow,
    residueHom_X cutoff digitBits one_le_cutoff,digitBase_pow,residueHom_epD]

theorem map_F {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y z : R) :
    f (F x y z) = F (f x) (f y) (f z) := by
  simp only [F,pp,tt,gg,hh,map_sub,map_add,map_mul,map_ofNat]

theorem intCast_F {R : Type*} [CommRing R] (x y z : ℤ) :
    ((F x y z : ℤ) : R) = F (x:R) (y:R) (z:R) := by
  simp only [F,pp,tt,gg,hh,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat]

/-- The integer `F` of the three row residues is divisible by the modulus. -/
theorem F_rowRes_emod :
    F (rowRes 0 3 0 0 : ℤ) (2*(rowRes 1 0 2 5 : ℤ)) (rowRes 2 0 1 0 : ℤ) %
      (residueModulus cutoff digitBits : ℤ) = 0 := by
  decide +kernel

theorem residueHom_F : residueHom cutoff digitBits (F (uPS ℤ) (vPS ℤ) (wPS ℤ)) = 0 := by
  have hu : residueHom cutoff digitBits (uPS ℤ) =
      (((rowRes 0 3 0 0 : ℕ) : ℤ) : ZMod (residueModulus cutoff digitBits)) := by
    show residueHom cutoff digitBits (rowPS ℤ 0 3 0 0) = _
    rw [Int.cast_natCast,rowRes_cast]
  have hv : residueHom cutoff digitBits (vPS ℤ) =
      ((2*((rowRes 1 0 2 5 : ℕ) : ℤ) : ℤ) : ZMod (residueModulus cutoff digitBits)) := by
    rw [vPS,map_mul,map_ofNat,← rowRes_cast]
    simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  have hw : residueHom cutoff digitBits (wPS ℤ) =
      (((rowRes 2 0 1 0 : ℕ) : ℤ) : ZMod (residueModulus cutoff digitBits)) := by
    show residueHom cutoff digitBits (rowPS ℤ 2 0 1 0) = _
    rw [Int.cast_natCast,rowRes_cast]
  rw [map_F,hu,hv,hw,← intCast_F]
  exact intCast_eq_zero_of_emod F_rowRes_emod

theorem coeff_F_int (n : ℕ) (hn : n ≤ cutoff) :
    (F (uPS ℤ) (vPS ℤ) (wPS ℤ)).coeff n=0 :=
  coeff_eq_zero_of_residue cutoff digitBits coeffBound_uvw FBound_lt residueHom_F n hn

theorem coeff_F_complex (n : ℕ) (hn : n ≤ cutoff) :
    (F (uPS ℂ) (vPS ℂ) (wPS ℂ)).coeff n=0 := by
  have he : PowerSeries.map (Int.castRingHom ℂ) (F (uPS ℤ) (vPS ℤ) (wPS ℤ)) =
      F (uPS ℂ) (vPS ℂ) (wPS ℂ) := by
    simp [F,pp,tt,hh,gg,uPS,vPS,wPS,row_map,map_ofNat]
  rw [← he,PowerSeries.coeff_map,coeff_F_int n hn]
  exact map_zero _

theorem constantCoeff_uPS (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (uPS R) = 1 := by
  simp [uPS,rowPS,epD,ep,RNotesQseries.PartIV.Ch19.constantCoeff_qPochInfPS]

theorem uPS_ne_zero : uPS ℂ ≠ 0 := by
  intro hz
  have h := constantCoeff_uPS ℂ
  rw [hz,map_zero] at h
  exact zero_ne_one h

end
end RNotes.PartI.Chapter17.Degree39Certificate


