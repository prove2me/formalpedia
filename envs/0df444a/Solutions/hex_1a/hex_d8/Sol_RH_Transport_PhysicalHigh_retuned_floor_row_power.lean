-- Prove2me | solution 1 for RH.Transport.PhysicalHigh.retuned_floor_row_power
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T08:45:14.48133+00:00
-- url     : https://prove2.me/submissions/c2190dba-6756-476e-bbe7-53ee68c4040e

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace RH.Transport.Geometry
def ell (p : ℝ) : ℝ := 1 / 6 + p

end RH.Transport.Geometry

namespace RH.Transport.TunedCandidate
def lxAt (e b : ℝ) : ℝ := (1 - e - b) / 2
def lyAt (e b : ℝ) : ℝ := (1 - e + b) / 2
def hAt (e b : ℝ) : ℝ := (1 + 3 * e + b) / 2
def widthAt (e : ℝ) : ℝ := 1 - e
def boundaryAt (e : ℝ) : ℝ := 11 / 12 - e / 4
def signalAt (e b s : ℝ) : ℝ := s + lxAt e b / 2 - 1 + hAt e b / 6
def lowExponentAt (e b : ℝ) : ℝ := lxAt e b / 2 + b / 12

theorem signalAt_eq (e b s : ℝ) : signalAt e b s = s - 2 / 3 - b / 6 := by
  dsimp [signalAt, lxAt, hAt]
  ring

def p : ℝ := 214651003 / 1250000000000
def b : ℝ := 192821 / 1562500
def ell : ℝ := Geometry.ell p
def lx : ℝ := lxAt ell b
def ly : ℝ := lyAt ell b
def h : ℝ := hAt ell b
def width : ℝ := widthAt ell
def B : ℝ := boundaryAt ell
def signal (s : ℝ) : ℝ := signalAt ell b s
def lowExponent : ℝ := lowExponentAt ell b
def cushion : ℝ := 1 / 1000000000000
def zeta : ℝ := 1 / 8000000000000

theorem geometry_values :
    ell = 625643953009 / 3750000000000 ∧
    lx = 2661585646991 / 7500000000000 ∧
    ly = 3587126446991 / 7500000000000 ∧
    h = 2029900753009 / 2500000000000 := by
  norm_num [ell, Geometry.ell, lx, ly, h, lxAt, lyAt, hAt, p, b]

theorem boundary_value : B = 4374785348997 / 5000000000000 := by
  norm_num [B, boundaryAt, ell, Geometry.ell, p]

theorem signal_eq (s : ℝ) : signal s = s - 2 / 3 - b / 6 :=
  signalAt_eq ell b s

theorem signal_intercept_value (s : ℝ) :
    signal s = s - 2147607 / 3125000 := by
  rw [signal_eq]
  norm_num [b]
  ring

theorem buffered_upper_scale_lt_one : h + zeta < 1 := by
  rw [geometry_values.2.2.2]
  norm_num [zeta]
end RH.Transport.TunedCandidate

namespace RH.Transport.PhysicalHigh
def profileExponent (a e : ℝ) : ℝ :=
  TunedCandidate.lx * (4 / 25) + a + 16 * e - 33 / 50 -
    TunedCandidate.ly * (a + 6 * e)

/-- The actual floor-bin estimate has a fixed positive margin at tuned geometry. -/
theorem tuned_floor_saving (N : ℕ) (v e eps loss mesh nu saving : ℝ)
    (hv : v≤TunedCandidate.h+TunedCandidate.zeta) (he : 0≤e) (heps : 0≤eps)
    (hbudget : 26*e+eps*(N+8)+loss+mesh*TunedCandidate.ell+nu+saving≤1/200) :
    profileExponent (51/100) e+v*(67/100+12*e+eps*(N+8))+loss-
      (3/20)*TunedCandidate.ell+mesh*TunedCandidate.ell+nu≤
      TunedCandidate.signal TunedCandidate.B-saving := by
  have htop : profileExponent (51/100) 0+
      (TunedCandidate.h+TunedCandidate.zeta)*(67/100)-(3/20)*TunedCandidate.ell≤
      TunedCandidate.signal TunedCandidate.B-1/200 := by
    norm_num [profileExponent,TunedCandidate.signal,TunedCandidate.signalAt,
      TunedCandidate.B,TunedCandidate.boundaryAt,TunedCandidate.lx,TunedCandidate.lxAt,
      TunedCandidate.ly,TunedCandidate.lyAt,TunedCandidate.h,TunedCandidate.hAt,
      TunedCandidate.ell,Geometry.ell,TunedCandidate.p,TunedCandidate.b,TunedCandidate.zeta]
  have hv1 : v≤1 := hv.trans TunedCandidate.buffered_upper_scale_lt_one.le
  have hbase := mul_le_mul_of_nonneg_right hv (show (0:ℝ)≤67/100 by norm_num)
  have hly : (1/3:ℝ)≤TunedCandidate.ly := by
    rw [TunedCandidate.geometry_values.2.2.1]
    norm_num
  have hprof : profileExponent (51/100) e=
      profileExponent (51/100) 0+(16-6*TunedCandidate.ly)*e := by
    unfold profileExponent
    ring
  have hp := mul_le_mul_of_nonneg_right (show 16-6*TunedCandidate.ly≤(14:ℝ) by linarith) he
  have hve := mul_le_mul_of_nonneg_right hv1 he
  have hveps := mul_le_mul_of_nonneg_right hv1 (show 0≤eps*(N+8) by positivity)
  rw [hprof]
  nlinarith only [htop,hbase,hp,hve,hveps,hbudget]

private theorem candidate_decimal : TunedCandidate.B = (0.8749570697994 : ℝ) := by
  rw [TunedCandidate.boundary_value]
  norm_num

/-- Companion bound for the floor class, with the identical numerical boundary
    and signal intercept. -/
theorem checked_retuned_floor_row_power (N : ℕ) (v e eps loss mesh ν saving Z : ℝ)
    (hZ : 1 ≤ Z) (hv : v ≤ TunedCandidate.h + TunedCandidate.zeta)
    (he : 0 ≤ e) (heps : 0 ≤ eps)
    (hb : 26*e + eps*(N+8) + loss + mesh*TunedCandidate.ell + ν + saving ≤ 1/200) :
    Z ^ (profileExponent (51/100) e + v*(67/100+12*e+eps*(N+8)) + loss -
      (3/20)*TunedCandidate.ell + mesh*TunedCandidate.ell + ν) ≤
      Z ^ ((0.8749570697994 : ℝ) - 2147607/3125000 - saving) := by
  apply Real.rpow_le_rpow_of_exponent_le hZ
  have h := tuned_floor_saving N v e eps loss mesh ν saving hv he heps hb
  rw [TunedCandidate.signal_intercept_value, candidate_decimal] at h
  exact h

end RH.Transport.PhysicalHigh
end
open RH.Transport
open RH.Transport.PhysicalHigh
theorem solution (N : ℕ) (v e eps loss mesh ν saving Z : ℝ)
    (hZ : 1 ≤ Z)
    (hv : v ≤ 2029900753009 / 2500000000000 + 1 / 8000000000000)
    (he : 0 ≤ e) (heps : 0 ≤ eps)
    (hb : 26*e + eps*(N+8) + loss + mesh*(625643953009 / 3750000000000) + ν + saving ≤ 1/200) :
    Z ^ ((2661585646991 / 7500000000000) * (4/25) + (51/100) + 16*e - 33/50 -
      (3587126446991 / 7500000000000) * ((51/100) + 6*e) +
      v*(67/100+12*e+eps*(N+8)) + loss -
      (3/20)*(625643953009 / 3750000000000) + mesh*(625643953009 / 3750000000000) + ν) ≤
    Z ^ ((0.8749570697994 : ℝ) - 2147607/3125000 - saving) := by

  have scale : v ≤ TunedCandidate.h + TunedCandidate.zeta := by
    simpa only [TunedCandidate.geometry_values.2.2.2, TunedCandidate.zeta] using hv
  have budget : 26*e + eps*(N+8) + loss + mesh*TunedCandidate.ell + ν + saving ≤ 1/200 := by
    simpa only [TunedCandidate.geometry_values.1] using hb
  simpa only [profileExponent, TunedCandidate.geometry_values.1,
    TunedCandidate.geometry_values.2.1, TunedCandidate.geometry_values.2.2.1] using
    checked_retuned_floor_row_power N v e eps loss mesh ν saving Z hZ scale he heps budget
