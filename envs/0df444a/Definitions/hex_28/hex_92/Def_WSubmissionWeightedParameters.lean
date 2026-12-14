-- Prove2me | Definitions.hex_28.hex_92.Def_WSubmissionWeightedParameters
-- name    : WSubmissionWeightedParameters
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:04:53.782161+00:00
-- url     : https://prove2.me/theorems/2892b391-a98f-5f62-ae3c-5805d967f68e
-- title:
--   W module Submission.Weighted.Parameters
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_e1.hex_be.Def_WSubmissionOptimalityLogBounds
import Definitions.hex_25.hex_57.Def_WSubmissionOptimalityInterval

noncomputable section
namespace ThreeSumCertificate
open CacheOptimality.Interval
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private structure Enc (x : ℝ) where
  box : Box
  sound : box.Holds x

def point (q : ℚ) : Enc (q : ℝ) :=
  ⟨Box.point q, Box.point_holds q⟩

def plus {x y : ℝ} (a : Enc x) (b : Enc y) : Enc (x+y) :=
  ⟨a.box.add b.box, Box.add_holds a.sound b.sound⟩

def times (q : ℚ) {x : ℝ} (a : Enc x) : Enc ((q : ℝ)*x) :=
  ⟨a.box.smul q, Box.smul_holds q a.sound⟩

def checkLog (q : ℚ) (b : Box) : Bool :=
  match logBox 16 q with
  | some j => decide (b.lo ≤ j.lo ∧ j.hi ≤ b.hi)
  | none => false

theorem checkedLog {q : ℚ} {b : Box} (h : checkLog q b = true) :
    b.Holds (Real.log (q : ℝ)) := by
  unfold checkLog at h
  split at h
  next j he =>
    have hc := of_decide_eq_true h
    have hj := logBox_sound 16 q j he
    exact ⟨le_trans (by exact_mod_cast hc.1) hj.1, le_trans hj.2 (by exact_mod_cast hc.2)⟩
  next => contradiction

def ln {x : ℝ} (a : Enc x) (l u : ℚ)
    (hp : 0 < a.box.lo) (hl : checkLog a.box.lo ⟨l,u⟩ = true)
    (hu : checkLog a.box.hi ⟨l,u⟩ = true) : Enc (Real.log x) := by
  have h0 : (0:ℝ) < a.box.lo := by exact_mod_cast hp
  exact ⟨⟨l,u⟩, (checkedLog hl).1.trans (Real.log_le_log h0 a.sound.1),
    (Real.log_le_log (h0.trans_le a.sound.1) a.sound.2).trans (checkedLog hu).2⟩

def ex {x : ℝ} (a : Enc x) (l u : ℚ)
    (hp : 0 < l ∧ 0 < u)
    (hl : checkLog l ⟨-100,a.box.lo⟩ = true)
    (hu : checkLog u ⟨a.box.hi,100⟩ = true) : Enc (Real.exp x) := by
  refine ⟨⟨l,u⟩, (Real.log_le_iff_le_exp (by exact_mod_cast hp.1)).1 ?_,
    (Real.le_log_iff_exp_le (by exact_mod_cast hp.2)).1 ?_⟩
  · exact (checkedLog hl).2.trans a.sound.1
  · exact a.sound.2.trans (checkedLog hu).1

theorem enclosed_lt {x : ℝ} (a : Enc x) (q : ℚ) (h : a.box.hi < q) :
    x < (q : ℝ) := a.sound.2.trans_lt (by exact_mod_cast h)

theorem lt_enclosed {x : ℝ} (q : ℚ) (a : Enc x) (h : q < a.box.lo) :
    (q : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast h) a.sound.1

-- Ternary profile, two Gibbs multipliers (1 and r) and common cache cutoff.
def p1 : ℚ := 0.15865109445226839008
def p2 : ℚ := 0.02929299777809443393
def p0 : ℚ := 1-p1-p2
def a0 : ℚ := p0+p1/2+p2/3
def a1 : ℚ := p1/2+p2/3
def a2 : ℚ := p2/3
def r : ℚ := 1.51660989653389764565
def cost1 : ℚ := 1.705524319087108937388754
def cost2 : ℚ := 3.413539902549447179746664
def cut : ℚ := 0.347639623319145154132995
def meanCost : ℚ := p1*cost1+p2*cost2
def target : ℚ := 1.92027940818474230

def H : ℝ := -(p0:ℝ)*Real.log p0-(p1:ℝ)*Real.log p1-(p2:ℝ)*Real.log p2
def A : ℝ := -(a0:ℝ)*Real.log a0-(a1:ℝ)*Real.log a1-(a2:ℝ)*Real.log a2
def D : ℝ := (p1:ℝ)*Real.log 2+(p2:ℝ)*Real.log 3
def B : ℝ := Real.log (1+Real.exp (-(cost1:ℝ))+Real.exp (-(cost2:ℝ)))+cut
def Qtail : ℝ :=
  (p1:ℝ)*Real.log (1+Real.exp (-(r:ℝ)*cost1))+
  (p2:ℝ)*Real.log (1+Real.exp (-(r:ℝ)*(cost2-cost1))+Real.exp (-(r:ℝ)*cost2))+
  (r:ℝ)*(meanCost-cut)

def terms : List ℝ := [2*B/H,(2*H-D+2*Qtail)/H,2*A/H,(H+D)/H,(2*H-D)/H,1]

theorem admissible : 0 < p0 ∧ 0 < p1 ∧ 0 < p2 ∧ p0+p1+p2 = 1 ∧
    0 < cost1 ∧ cost1 < cost2 ∧ 0 < cut ∧ cut < meanCost ∧ 0 < r := by decide +kernel

def lnp0 :=
  ln (point p0) (-0.20818608925759394004634556705) (-0.20818608925759394004634556703)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def lnp1 :=
  ln (point p1) (-1.84104786244367720013098536022) (-1.8410478624436772001309853602)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def lnp2 :=
  ln (point p2) (-3.53040677520305009681668380874) (-3.53040677520305009681668380872)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def lna0 :=
  ln (point a0) (-0.10408822803855224296683189074) (-0.10408822803855224296683189072)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def lna1 :=
  ln (point a1) (-2.41810953323654975179232543081) (-2.41810953323654975179232543079)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def lna2 :=
  ln (point a2) (-4.62901906387115978821192904566) (-4.62901906387115978821192904564)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def ln2 :=
  ln (point 2) (0.69314718055994530941723212145) (0.69314718055994530941723212147)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def ln3 :=
  ln (point 3) (1.09861228866810969139524523692) (1.09861228866810969139524523694)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def bank1 :=
  ex (point (-cost1)) (0.1816771044249894508323397622) (0.18167710442498945083233976222)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def bank2 :=
  ex (point (-cost2)) (0.03292444452053595334310258002) (0.03292444452053595334310258004)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def bankLog :=
  ln (plus (plus (point 1) bank1) bank2) (0.19441607975265171676160559602) (0.19441607975265171676160559608)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def query1 :=
  ex (point (-r*cost1)) (0.07527440860485721226600626607) (0.07527440860485721226600626609)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def query2 :=
  ex (point (-r*cost2)) (0.00564486837684748294444765755) (0.00564486837684748294444765757)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def queryDiff :=
  ex (point (-r*(cost2-cost1))) (0.0749905377069045213975055463) (0.07499053770690452139750554632)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def queryLog1 :=
  ln (plus (point 1) query1) (0.07257589282383267189869609742) (0.07257589282383267189869609748)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


def queryLog2 :=
  ln (plus (plus (point 1) queryDiff) query2) (0.07754920709904879951609734925) (0.07754920709904879951609734931)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)



def renameEnc {x y : ℝ} (a : Enc x) (e : x = y) : Enc y :=
  ⟨a.box, e ▸ a.sound⟩
def hBox : Enc H :=
  renameEnc (plus (plus (times (-p0) lnp0) (times (-p1) lnp1)) (times (-p2) lnp2))
    (by unfold H; push_cast; ring)
def aBox : Enc A :=
  renameEnc (plus (plus (times (-a0) lna0) (times (-a1) lna1)) (times (-a2) lna2))
    (by unfold A; push_cast; ring)
def dBox : Enc D :=
  renameEnc (plus (times p1 ln2) (times p2 ln3)) (by unfold D; push_cast; rfl)
def bBox : Enc B :=
  renameEnc (plus bankLog (point cut)) (by unfold B; push_cast; rfl)
def qBox : Enc Qtail :=
  renameEnc (plus (plus (times p1 queryLog1) (times p2 queryLog2)) (point (r*(meanCost-cut))))
    (by unfold Qtail; push_cast; rfl)

theorem bounds_H : (5645591998345772936010752536 / 10000000000000000000000000000 : ℝ) ≤ H ∧ H ≤ (5645591998345772936010752546 / 10000000000000000000000000000 : ℝ) := by
  constructor
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (lt_enclosed (5645591998345772936010752536/10000000000000000000000000000) hBox (by decide +kernel)).le
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (enclosed_lt hBox (5645591998345772936010752546/10000000000000000000000000000) (by decide +kernel)).le
theorem bounds_A : (3544270376568845790176257665 / 10000000000000000000000000000 : ℝ) ≤ A ∧ A ≤ (3544270376568845790176257675 / 10000000000000000000000000000 : ℝ) := by
  constructor
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (lt_enclosed (3544270376568845790176257665/10000000000000000000000000000) aBox (by decide +kernel)).le
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (enclosed_lt aBox (3544270376568845790176257675/10000000000000000000000000000) (by decide +kernel)).le
theorem bounds_D : (1421502061432815934050163246 / 10000000000000000000000000000 : ℝ) ≤ D ∧ D ≤ (1421502061432815934050163256 / 10000000000000000000000000000 : ℝ) := by
  constructor
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (lt_enclosed (1421502061432815934050163246/10000000000000000000000000000) dBox (by decide +kernel)).le
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (enclosed_lt dBox (1421502061432815934050163256/10000000000000000000000000000) (by decide +kernel)).le
theorem bounds_B : (5420557030717968708946005956 / 10000000000000000000000000000 : ℝ) ≤ B ∧ B ≤ (5420557030717968708946005966 / 10000000000000000000000000000 : ℝ) := by
  constructor
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (lt_enclosed (5420557030717968708946005956/10000000000000000000000000000) bBox (by decide +kernel)).le
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (enclosed_lt bBox (5420557030717968708946005966/10000000000000000000000000000) (by decide +kernel)).le
theorem bounds_Qtail : (485716063088603739960333324 / 10000000000000000000000000000 : ℝ) ≤ Qtail ∧ Qtail ≤ (485716063088603739960333334 / 10000000000000000000000000000 : ℝ) := by
  constructor
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (lt_enclosed (485716063088603739960333324/10000000000000000000000000000) qBox (by decide +kernel)).le
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using (enclosed_lt qBox (485716063088603739960333334/10000000000000000000000000000) (by decide +kernel)).le
end ThreeSumCertificate

namespace WeightedCacheParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def pi0 : ℝ := (81205590776963717599 / 100000000000000000000 : ℝ)
def pi1 : ℝ := (495784670163338719 / 3125000000000000000 : ℝ)
def pi2 : ℝ := (2929299777809443393 / 100000000000000000000 : ℝ)
def alpha0 : ℝ := (135171868138270427351 / 150000000000000000000 : ℝ)
def alpha1 : ℝ := (5345392789129940381 / 60000000000000000000 : ℝ)
def alpha2 : ℝ := (2929299777809443393 / 300000000000000000000 : ℝ)
def cutSlope : ℝ := (347639623319145154132995 / 1 : ℝ)
def dropSlope : ℝ := (286706166247526810954753203283634707038373 / 12500000000000000000 : ℝ)
def deficit : ℝ := (286706166247526810954753203283634707038373 / 21319053988588861717359425000000000000000000 : ℝ)
def yRoot : ℝ := Real.exp (-1/1000000000000000000000000)
def zRoot : ℝ := Real.exp (-((ThreeSumCertificate.r : ℚ):ℝ)/1000000000000000000000000)
theorem root_ranges : 0<yRoot ∧ yRoot<1 ∧ 0<zRoot ∧ zRoot<1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_, Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩ <;> norm_num [ThreeSumCertificate.r]
def bankArg : ℝ := 1+yRoot^1705524319087108937388754+yRoot^3413539902549447179746664
def queryArg1 : ℝ := 1+zRoot^1705524319087108937388754
def queryArg2 : ℝ := 1+zRoot^1708015583462338242357910+zRoot^3413539902549447179746664
def Hn : ℝ := -pi0 * Real.log pi0 - pi1 * Real.log pi1 - pi2 * Real.log pi2
def An : ℝ := -alpha0 * Real.log alpha0 - alpha1 * Real.log alpha1 - alpha2 * Real.log alpha2
def Gn : ℝ := pi1 * Real.log 2 + pi2 * Real.log 3
def Bn : ℝ := Real.log bankArg - cutSlope * Real.log yRoot
def Qn : ℝ := pi1 * Real.log queryArg1 + pi2 * Real.log queryArg2 - dropSlope * Real.log zRoot
theorem Hn_eq : Hn = ThreeSumCertificate.H := by
  norm_num [Hn,ThreeSumCertificate.H,pi0,pi1,pi2,alpha0,alpha1,alpha2,ThreeSumCertificate.p0,ThreeSumCertificate.p1,ThreeSumCertificate.p2,ThreeSumCertificate.a0,ThreeSumCertificate.a1,ThreeSumCertificate.a2]
theorem Hn_bounds : (5645591998345772936010752536 / 10000000000000000000000000000 : ℝ) ≤ Hn ∧ Hn ≤ (5645591998345772936010752546 / 10000000000000000000000000000 : ℝ) := Hn_eq ▸ ThreeSumCertificate.bounds_H
theorem An_eq : An = ThreeSumCertificate.A := by
  norm_num [An,ThreeSumCertificate.A,pi0,pi1,pi2,alpha0,alpha1,alpha2,ThreeSumCertificate.p0,ThreeSumCertificate.p1,ThreeSumCertificate.p2,ThreeSumCertificate.a0,ThreeSumCertificate.a1,ThreeSumCertificate.a2]
theorem An_bounds : (3544270376568845790176257665 / 10000000000000000000000000000 : ℝ) ≤ An ∧ An ≤ (3544270376568845790176257675 / 10000000000000000000000000000 : ℝ) := An_eq ▸ ThreeSumCertificate.bounds_A
theorem Gn_eq : Gn = ThreeSumCertificate.D := by
  norm_num [Gn,ThreeSumCertificate.D,pi0,pi1,pi2,alpha0,alpha1,alpha2,ThreeSumCertificate.p0,ThreeSumCertificate.p1,ThreeSumCertificate.p2,ThreeSumCertificate.a0,ThreeSumCertificate.a1,ThreeSumCertificate.a2]
theorem Gn_bounds : (1421502061432815934050163246 / 10000000000000000000000000000 : ℝ) ≤ Gn ∧ Gn ≤ (1421502061432815934050163256 / 10000000000000000000000000000 : ℝ) := Gn_eq ▸ ThreeSumCertificate.bounds_D
theorem Bn_eq : Bn = ThreeSumCertificate.B := by
  unfold Bn ThreeSumCertificate.B
  simp only [bankArg,yRoot,Real.log_exp,← Real.exp_nat_mul]
  norm_num [pi0,pi1,pi2,alpha0,alpha1,alpha2,ThreeSumCertificate.p0,ThreeSumCertificate.p1,ThreeSumCertificate.p2,ThreeSumCertificate.a0,ThreeSumCertificate.a1,ThreeSumCertificate.a2, cutSlope, dropSlope, ThreeSumCertificate.r, ThreeSumCertificate.cut, ThreeSumCertificate.meanCost, ThreeSumCertificate.cost1, ThreeSumCertificate.cost2]
theorem Bn_bounds : (5420557030717968708946005956 / 10000000000000000000000000000 : ℝ) ≤ Bn ∧ Bn ≤ (5420557030717968708946005966 / 10000000000000000000000000000 : ℝ) := Bn_eq ▸ ThreeSumCertificate.bounds_B
theorem Qn_eq : Qn = ThreeSumCertificate.Qtail := by
  unfold Qn ThreeSumCertificate.Qtail
  simp only [queryArg1,queryArg2,zRoot,Real.log_exp,← Real.exp_nat_mul]
  norm_num [pi0,pi1,pi2,alpha0,alpha1,alpha2,ThreeSumCertificate.p0,ThreeSumCertificate.p1,ThreeSumCertificate.p2,ThreeSumCertificate.a0,ThreeSumCertificate.a1,ThreeSumCertificate.a2, cutSlope, dropSlope, ThreeSumCertificate.r, ThreeSumCertificate.cut, ThreeSumCertificate.meanCost, ThreeSumCertificate.cost1, ThreeSumCertificate.cost2]
theorem Qn_bounds : (485716063088603739960333324 / 10000000000000000000000000000 : ℝ) ≤ Qn ∧ Qn ≤ (485716063088603739960333334 / 10000000000000000000000000000 : ℝ) := Qn_eq ▸ ThreeSumCertificate.bounds_Qtail
theorem Hn_pos : 0 < Hn := by linarith [Hn_bounds.1]
def targetExponent : ℝ := (480069852046185572094674387977397279 / 250000000000000000000000000000000000 : ℝ)
theorem numerator_bounds :
    2 * Bn < targetExponent * Hn ∧
    2 * Hn - Gn + 2 * Qn < targetExponent * Hn ∧
    2 * An < targetExponent * Hn ∧
    Hn + Gn < targetExponent * Hn ∧
    2 * Hn - Gn < targetExponent * Hn := by
  obtain ⟨hH0, hH1⟩ := Hn_bounds
  obtain ⟨hA0, hA1⟩ := An_bounds
  obtain ⟨hG0, hG1⟩ := Gn_bounds
  obtain ⟨hB0, hB1⟩ := Bn_bounds
  obtain ⟨hQ0, hQ1⟩ := Qn_bounds
  norm_num [targetExponent] at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith


end WeightedCacheParameters


