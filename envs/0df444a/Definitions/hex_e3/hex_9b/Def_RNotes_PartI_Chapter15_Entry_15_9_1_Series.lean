-- Prove2me | Definitions.hex_e3.hex_9b.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Series
-- name    : RNotes_PartI_Chapter15_Entry_15_9_1_Series
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:45:40.89328+00:00
-- url     : https://prove2.me/theorems/e39b5e68-396f-58f4-bab1-cf8868c3779c
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_9_1_Series
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_9_1_Series` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 124 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_9_1_Series of the rnote repository at 10f18208.

import Definitions.hex_fb.hex_ba.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Modular
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Order

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Integer coefficient certificate for the weight-24 parity norm. -/
namespace RNotes.PartI.Chapter15.Entry1591Series

open RNotes.PartI.Chapter15.Entry1591Modular
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open UpperHalfPlane Filter Set
open scoped BigOperators Topology ModularForm MatrixGroups Manifold

noncomputable section

def cutoff : ℕ := 96
def count (d : ℕ) : ℕ := cutoff/d+1

def ep (R : Type*) [CommRing R] : PowerSeries R :=
  RNotesQseries.PartIV.Ch19.qPochInfPS R

def epD (R : Type*) [CommRing R] (d : ℕ) (hd : d ≠ 0) :
    PowerSeries R := PowerSeries.expand d hd (ep R)

def epN (R : Type*) [CommRing R] (d N : ℕ) : PowerSeries R :=
  ∏ k ∈ Finset.range N, (1-PowerSeries.X^(d*(k+1)))

def rowPS (R : Type*) [CommRing R] (i j s : ℕ) : PowerSeries R :=
  PowerSeries.X^s *
    (epD R 1 (by decide))^i *
    (epD R 5 (by decide))^j *
    (epD R 7 (by decide))^j *
    (epD R 35 (by decide))^i

def rowFinitePS (i j s : ℕ) : PowerSeries ℤ :=
  PowerSeries.X^s *
    (epN ℤ 1 (count 1))^i *
    (epN ℤ 5 (count 5))^j *
    (epN ℤ 7 (count 7))^j *
    (epN ℤ 35 (count 35))^i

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

private theorem epN_eq_expand (R : Type*) [CommRing R] (d N : ℕ) (hd : d ≠ 0) :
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

theorem row_agrees (i j s : ℕ) : Agrees (rowPS ℤ i j s) (rowFinitePS i j s) := by
  unfold rowPS rowFinitePS
  exact agrees_mul
    (agrees_mul
      (agrees_mul
        (agrees_mul (agrees_refl _) (agrees_pow (epD_agrees 1 (by decide)) _))
        (agrees_pow (epD_agrees 5 (by decide)) _))
      (agrees_pow (epD_agrees 7 (by decide)) _))
    (agrees_pow (epD_agrees 35 (by decide)) _)

def seed96 (m : ℕ) : List ℤ :=
  (List.range (cutoff+1)).map fun n => if n=m then 1 else 0

def step96 (a : List ℤ) (d : ℕ) : List ℤ :=
  List.zipWith (fun x y : ℤ => x-y) a (List.replicate d 0 ++ a)

def Rep (a : List ℤ) (p : PowerSeries ℤ) : Prop :=
  ∀ n ≤ cutoff, a[n]? = some (p.coeff n)

theorem seed96_rep (m : ℕ) : Rep (seed96 m) (PowerSeries.X^m) := by
  intro n hn
  simp only [seed96,List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hn),
    PowerSeries.coeff_X_pow,Option.map_some]

theorem step96_rep (a : List ℤ) (p : PowerSeries ℤ) (d : ℕ)
    (ha : Rep a p) : Rep (step96 a d) (p*(1-PowerSeries.X^d)) := by
  intro n hn
  rw [step96,List.getElem?_zipWith,ha n hn]
  by_cases hd : d ≤ n
  · have hs : (List.replicate d (0 : ℤ) ++ a)[n]? =
        some (p.coeff (n-d)) := by
      rw [List.getElem?_append_right (by
        simpa only [List.length_replicate] using hd),List.length_replicate]
      exact ha (n-d) ((Nat.sub_le n d).trans hn)
    rw [hs]
    simp [mul_sub,PowerSeries.coeff_mul_X_pow',hd]
  · have hlt := Nat.lt_of_not_ge hd
    have hs : (List.replicate d (0 : ℤ) ++ a)[n]? = some 0 := by
      rw [List.getElem?_append_left (by
        simpa only [List.length_replicate] using hlt)]
      exact List.getElem?_replicate_of_lt hlt
    rw [hs]
    simp [mul_sub,PowerSeries.coeff_mul_X_pow',hd]

def repeatStep (d : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | n+1,v => step96 (repeatStep d n v) d

theorem repeatStep_rep (d r : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (repeatStep d r v) (p*(1-PowerSeries.X^d)^r) := by
  induction r with
  | zero => simpa [repeatStep] using h
  | succ r ih =>
    simpa only [repeatStep,pow_succ,mul_assoc] using
      step96_rep _ _ d ih

def block96 (d r : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | N+1,v => repeatStep (d*(N+1)) r (block96 d r N v)

theorem block96_rep (d r N : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (block96 d r N v) (p*(epN ℤ d N)^r) := by
  induction N with
  | zero => simpa [block96,epN] using h
  | succ N ih =>
    simpa only [block96,epN,Finset.prod_range_succ,mul_pow,mul_assoc] using
      repeatStep_rep (d*(N+1)) r _ _ ih

def rowVec (i j s : ℕ) : List ℤ :=
  block96 35 i (count 35)
    (block96 7 j (count 7)
      (block96 5 j (count 5)
        (block96 1 i (count 1) (seed96 s))))

theorem rowVec_rep (i j s : ℕ) : Rep (rowVec i j s) (rowFinitePS i j s) := by
  unfold rowVec rowFinitePS
  exact block96_rep _ _ _ _ _
    (block96_rep _ _ _ _ _
      (block96_rep _ _ _ _ _
        (block96_rep _ _ _ _ _ (seed96_rep _))))

private theorem rowPS_map (i j s : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (rowPS ℤ i j s) = rowPS ℂ i j s := by
  simp [rowPS,epD,ep,PowerSeries.map_expand,
    RNotesQseries.PartIV.Ch19.map_qPochInfPS]

def read (v : List ℤ) (n : ℕ) : ℤ := (v[n]?).getD 0
def RepC (v : List ℤ) (p : PowerSeries ℂ) : Prop :=
  ∀ n ≤ cutoff, (read v n : ℂ) = p.coeff n

theorem rowVec_repC (i j s : ℕ) : RepC (rowVec i j s) (rowPS ℂ i j s) := by
  intro n hn
  have h := rowVec_rep i j s n hn
  have h' : read (rowVec i j s) n = (rowFinitePS i j s).coeff n := by
    unfold read
    rw [h] <;> rfl
  rw [← rowPS_map,PowerSeries.coeff_map,row_agrees i j s n hn,h'] <;> rfl

def pack (f : ℕ → ℤ) : List ℤ := (List.range (cutoff+1)).map f

theorem read_pack (f : ℕ → ℤ) (n : ℕ) (hn : n ≤ cutoff) :
    read (pack f) n = f n := by
  simp only [read,pack,List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hn),Option.map_some,Option.getD_some]

def cv (v w : List ℤ) : List ℤ :=
  pack (fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, read v p.1*read w p.2)
def sv (c : ℤ) (v : List ℤ) : List ℤ := pack (fun n => c*read v n)
def av (v w : List ℤ) : List ℤ := pack (fun n => read v n+read w n)
def dv (v w : List ℤ) : List ℤ := pack (fun n => read v n-read w n)
def tv (v : List ℤ) : List ℤ := pack (fun n => (n:ℤ)*read v n)

def thetaPS (p : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => (n:ℂ)*p.coeff n)

theorem theta_coeff (p : PowerSeries ℂ) (n : ℕ) :
    (thetaPS p).coeff n = (n:ℂ)*p.coeff n := by simp [thetaPS]

theorem cv_rep {v w : List ℤ} {p q : PowerSeries ℂ}
    (hv : RepC v p) (hw : RepC w q) : RepC (cv v w) (p*q) := by
  intro n hn
  rw [cv,read_pack _ _ hn,PowerSeries.coeff_mul]
  push_cast
  apply Finset.sum_congr rfl
  intro a ha
  have h : a.1+a.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  rw [hv a.1 (by omega),hw a.2 (by omega)]

theorem sv_rep (c : ℤ) {v : List ℤ} {p : PowerSeries ℂ}
    (hv : RepC v p) : RepC (sv c v) (PowerSeries.C (c:ℂ)*p) := by
  intro n hn
  rw [sv,read_pack _ _ hn,PowerSeries.coeff_C_mul,Int.cast_mul,hv n hn]

theorem av_rep {v w : List ℤ} {p q : PowerSeries ℂ}
    (hv : RepC v p) (hw : RepC w q) : RepC (av v w) (p+q) := by
  intro n hn
  rw [av,read_pack _ _ hn,Int.cast_add,map_add,hv n hn,hw n hn]

theorem dv_rep {v w : List ℤ} {p q : PowerSeries ℂ}
    (hv : RepC v p) (hw : RepC w q) : RepC (dv v w) (p-q) := by
  intro n hn
  rw [dv,read_pack _ _ hn,Int.cast_sub,map_sub,hv n hn,hw n hn]

theorem tv_rep {v : List ℤ} {p : PowerSeries ℂ}
    (hv : RepC v p) : RepC (tv v) (thetaPS p) := by
  intro n hn
  rw [tv,read_pack _ _ hn,theta_coeff,Int.cast_mul,Int.cast_natCast,hv n hn]

def up : PowerSeries ℂ := rowPS ℂ 2 0 3
def vp : PowerSeries ℂ := rowPS ℂ 0 2 1
def hp : PowerSeries ℂ := rowPS ℂ 1 1 2
def wp : PowerSeries ℂ := vp*thetaPS up-up*thetaPS vp

def evenp : PowerSeries ℂ :=
  up*vp^5-6*up^2*vp^4-9*up^3*vp^3-6*up^4*vp^2+up^5*vp
def oddp : PowerSeries ℂ :=
  -4*up*vp^4-4*up^2*vp^3+4*up^3*vp^2+4*up^4*vp
def ePS : PowerSeries ℂ := wp^2-4*evenp
def oPS : PowerSeries ℂ := 4*oddp
def residualPS : PowerSeries ℂ := ePS^2-up*vp*oPS^2

theorem hp_sq : hp^2=up*vp := by
  unfold hp up vp rowPS
  ring

theorem rhs_split :
    evenp+hp*oddp =
      rowPS ℂ 2 10 8-4*rowPS ℂ 3 9 9-6*rowPS ℂ 4 8 10-
      4*rowPS ℂ 5 7 11-9*rowPS ℂ 6 6 12+4*rowPS ℂ 7 5 13-
      6*rowPS ℂ 8 4 14+4*rowPS ℂ 9 3 15+rowPS ℂ 10 2 16 := by
  unfold evenp oddp hp up vp rowPS
  ring

/-! Compute the original signed residual through 96, not merely its norm.
Each table equality below is a small independent kernel computation. -/
def uv : List ℤ := [0,0,0,1,-2,-1,2,1,2,-2,0,-2,-2,1,0,0,2,3,-2,2,0,0,-2,-2,0,0,-2,-1,0,2,2,-2,2,1,2,0,2,-2,-4,6,2,-6,-2,-8,4,0,4,5,-4,0,0,-2,-6,6,-2,1,-2,4,6,2,0,4,0,0,-6,-4,2,-2,-2,-8,0,-4,2,2,0,1,4,-1,6,2,-2,4,4,4,0,0,-4,-5,0,-8,-2,4,4,-2,-6,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem uv_eq : rowVec 2 0 3 = uv := by
  decide +kernel

private theorem uv_rep : RepC uv (up) := by
  rw [← uv_eq]
  exact rowVec_repC 2 0 3

def vv : List ℤ := [0,1,0,0,0,0,-2,0,-2,0,0,-1,0,4,0,-1,2,0,2,0,2,1,2,-4,0,1,2,-4,-2,1,-2,-2,-2,-4,-2,-1,2,4,4,-1,-2,-6,2,-2,2,2,-4,4,8,1,0,5,-4,6,2,2,2,-2,-6,-2,2,4,0,-2,-2,-1,-2,-2,-4,2,0,4,-2,0,0,0,-8,-2,-6,-3,-2,-3,-4,8,-2,-3,4,8,0,-4,2,1,8,-2,6,-2,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv_eq : rowVec 0 2 1 = vv := by
  decide +kernel

private theorem vv_rep : RepC vv (vp) := by
  rw [← vv_eq]
  exact rowVec_repC 0 2 1

def hv : List ℤ := [0,0,1,-1,-1,0,0,0,1,1,1,1,-2,1,-1,-1,-3,-1,1,2,-1,1,0,-2,4,0,2,1,1,-3,0,0,1,-1,-2,0,1,0,-4,-3,1,-2,0,2,2,1,0,3,0,0,1,3,0,2,-4,1,-1,2,2,0,-2,-6,0,-1,1,1,-4,-4,0,2,-1,0,-3,4,6,-1,8,-1,-4,-1,-3,0,2,0,2,-1,4,1,-4,2,1,-1,-4,0,-4,2,4]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hv_eq : rowVec 1 1 2 = hv := by
  decide +kernel

private theorem hv_rep : RepC hv (hp) := by
  rw [← hv_eq]
  exact rowVec_repC 1 1 2

def duv : List ℤ := [0,0,0,3,-8,-5,12,7,16,-18,0,-22,-24,13,0,0,32,51,-36,38,0,0,-44,-46,0,0,-52,-27,0,58,60,-62,64,33,68,0,72,-74,-152,234,80,-246,-84,-344,176,0,184,235,-192,0,0,-102,-312,318,-108,55,-112,228,348,118,0,244,0,0,-384,-260,132,-134,-136,-552,0,-284,144,146,0,75,304,-77,468,158,-160,324,328,332,0,0,-344,-435,0,-712,-180,364,368,-186,-564,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem duv_eq : tv uv = duv := by
  decide +kernel

private theorem duv_rep : RepC duv (thetaPS up) := by
  rw [← duv_eq]
  exact tv_rep uv_rep

def dvv : List ℤ := [0,1,0,0,0,0,-12,0,-16,0,0,-11,0,52,0,-15,32,0,36,0,40,21,44,-92,0,25,52,-108,-56,29,-60,-62,-64,-132,-68,-35,72,148,152,-39,-80,-246,84,-86,88,90,-184,188,384,49,0,255,-208,318,108,110,112,-114,-348,-118,120,244,0,-126,-128,-65,-132,-134,-272,138,0,284,-144,0,0,0,-608,-154,-468,-237,-160,-243,-328,664,-168,-255,344,696,0,-356,180,91,736,-186,564,-190,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dvv_eq : tv vv = dvv := by
  decide +kernel

private theorem dvv_rep : RepC dvv (thetaPS vp) := by
  rw [← dvv_eq]
  exact tv_rep vv_rep

def w1v : List ℤ := [0,0,0,0,3,-8,-5,12,7,10,-2,4,-30,-28,-46,30,-15,68,69,28,121,22,-113,-128,-78,-308,169,-168,35,182,217,-114,279,236,157,48,-349,368,-296,-248,-595,76,-327,118,-824,502,432,-300,30,1156,-2,78,632,-42,469,-240,-649,72,937,-734,1278,-1482,-508,-2094,-71,-1156,1117,-1724,330,-1328,572,3296,-177,832,-232,4170,1210,1920,-1093,2434,-4589,-1688,494,4364,1610,-5704,-3236,-1668,-3544,-4326,-5439,-2126,3700,-586,3073,11272,434]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w1v_eq : cv vv duv = w1v := by
  decide +kernel

private theorem w1v_rep : RepC w1v (vp*thetaPS up) := by
  rw [← w1v_eq]
  exact cv_rep vv_rep duv_rep

def w2v : List ℤ := [0,0,0,0,1,-2,-1,2,1,-10,22,-4,6,2,-66,30,31,-68,-51,162,59,62,-129,-10,-18,-242,65,60,217,-66,-187,-258,585,-104,13,92,-191,372,-8,92,-805,-240,-51,312,120,1568,28,-1486,-894,-1254,1102,330,-8,678,1421,1120,257,-528,-647,-800,-2358,1604,-980,-804,1159,-1834,-259,1054,2254,224,1248,-740,969,-1416,-2136,-870,766,3008,235,-1170,-2371,1040,654,2940,2254,-3476,-1064,624,-1912,1122,849,-3516,-2964,1702,781,4878,-6002]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w2v_eq : cv uv dvv = w2v := by
  decide +kernel

private theorem w2v_rep : RepC w2v (up*thetaPS vp) := by
  rw [← w2v_eq]
  exact cv_rep uv_rep dvv_rep

def wv : List ℤ := [0,0,0,0,2,-6,-4,10,6,20,-24,8,-36,-30,20,0,-46,136,120,-134,62,-40,16,-118,-60,-66,104,-228,-182,248,404,144,-306,340,144,-44,-158,-4,-288,-340,210,316,-276,-194,-944,-1066,404,1186,924,2410,-1104,-252,640,-720,-952,-1360,-906,600,1584,66,3636,-3086,472,-1290,-1230,678,1376,-2778,-1924,-1552,-676,4036,-1146,2248,1904,5040,444,-1088,-1328,3604,-2218,-2728,-160,1424,-644,-2228,-2172,-2292,-1632,-5448,-6288,1390,6664,-2288,2292,6394,6436]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wv_eq : dv w1v w2v = wv := by
  decide +kernel

private theorem wv_rep : RepC wv (wp) := by
  rw [← wv_eq]
  exact dv_rep w1v_rep w2v_rep

def wsv : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 4, -24, 20, 88, -80, -72, -284, 280, 388, 8, 1000, -1584, -480, -688, 48, -2320, 2920, 4840, 5916, -4376, -4240, 5040, -25840, 7192, 3500, -8904, 6320, 44640, -34288, 12280, 36236, -11144, 14980, -67368, -26360, -8112, 31200, -168680, 24772, 174792, 145528, -131824, 63860, 262848, -128416, -266480, -124208, 245480, -96508, -134144, -4664, 49064, 147360, -429496, -686176, 510088, 647348, -76320, 1205296, 677464, -1174448,
    619656, -520000, -198144, -1138508, -946240, -925048, -541480, -787472, 2384184, 2266896, -519008, 2145700, -1504808, 4529744, 298488, -2890224, -6187000, -872468, -2427752, 3577616, 5759112, 1199100, -2011304, -3931136, -29208, -5111412, 7744440, 3389256]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wsv_eq : cv wv wv = wsv := by
  decide +kernel

private theorem wsv_rep : RepC wsv (wp^2) := by
  rw [← wsv_eq]
  simpa only [pow_two] using cv_rep wv_rep wv_rep

def rv0 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -1, 2, 1, -8, 18, 0, -2, -2, -4, -60, 45, -88, -7, 178, 77, -60, 385, -62, -402, -10, -885, -392, 279, -332, 141, 3564, -231, 1100, 1367, -984, -3355, -1524, -6998, -8, 2035, -4896, 6121, 9150, 5397, -1116, 9075, -3892, 9673, -21322, -3160, -5780, -132, -25510, -4501, 6252, 21708, -880, -13302, 69796, -7840, -4800, -43504, 43018, -35024, 43600, -85536, 93634, 59959, -22078, -96385, 10680, -5559, -192000, -57742,
    -66810, 186238, -42532, 159012, -54678, 407032, 27262, -23632, 9630, 226154, -153280, -236050, -146604, -301152, 21598, -477826, -89862, -20625]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rv0_eq : rowVec 2 10 8 = rv0 := by
  decide +kernel

private theorem rv0_rep : RepC rv0 (rowPS ℂ 2 10 8) := by
  rw [← rv0_eq]
  exact rowVec_repC 2 10 8

def rv1 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 0, 5, 0, -9, 20, -9, -18, 0, -9, -18, 81, -45, 27, 220, -153, -189, 102, -243, -423, 355, -243, 927, 912, -216, 216, 1137, -2733, -1998, -705, -1638, 1026, 243, 3384, 6207, 4682, -4698, 3324, -4950, -3105, -12597, -5457, 4392, 2322, -8744, 10056, 19602, -1748, 15732, -15672, 26914, 1089, -17946, -45036, 31233, -43311, -19824, -9351, 28692, 60536, -5184, 12843, -9328, 59862, -106983, -3059, -80568, 157050,
    -49925, 68184, 54741, 79872, -43113, -119646, -128628, -110403, 127881, -270396, 73692, -80643, 322471, -125388, 157821, 119357, 360387, 87558, 49986]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rv1_eq : rowVec 3 9 9 = rv1 := by
  decide +kernel

private theorem rv1_rep : RepC rv1 (rowPS ℂ 3 9 9) := by
  rw [← rv1_eq]
  exact rowVec_repC 3 9 9

def rv2 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -4, 2, 8, -5, -12, 22, -16, -23, 24, 2, 24, 62, -92, -16, 160, -338, -108, 242, 32, 31, 508, -32, 592, -410, -1764, -102, -192, -973, 236, 2734, 2384, 3108, -2756, 1424, -1420, -6898, -6860, -1362, 1604, 6575, 2588, 2978, 22172, -7771, -4688, -3948, 1496, -15602, -3376, -25102, 16880, 5692, -21516, 15506, 12460, 43213, -936, 23806, -10224, 39211, -107876, -13492, -65612, 15885, 38100, -7910, 37600, 89535, 62400,
    -133030, 32880, -164768, 111916, -136464, 90260, 52935, 239028, -23088, -109612, -45171, 101860, 30848, -400008, 172956, -222676, 135114]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rv2_eq : rowVec 4 8 10 = rv2 := by
  decide +kernel

private theorem rv2_rep : RepC rv2 (rowPS ℂ 4 8 10) := by
  rw [← rv2_eq]
  exact rowVec_repC 4 8 10

def rv3 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -5, 5, 10, -15, -13, 30, -17, -20, 50, -5, 25, -19, -150, 34, 185, -300, 125, 405, 28, -65, -253, -225, -20, -900, -881, 1989, 945, 1271, 90, 306, 125, -3553, -6313, 1100, 1326, -1670, 7638, 3785, 10676, 1572, -9360, -10485, 1675, -18286, -3150, 2868, 6620, 21065, -7564, 12103, 10562, 11000, -19731, 10467, -37285, 36141, -33346, -49354, -275, -11486, 15862, 26385, 63552, 38622, 128536, -139250, -2390, -90226,
    9425, -97257, -56639, 60830, 157460, 54059, -62024, 111150, -182906, 111683, -325944, 110927, 121579, 174608, -216275, 57601, 30738]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rv3_eq : rowVec 5 7 11 = rv3 := by
  decide +kernel

private theorem rv3_rep : RepC rv3 (rowPS ℂ 5 7 11) := by
  rw [← rv3_eq]
  exact rowVec_repC 5 7 11

def rv4 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -6, 9, 10, -30, -6, 47, -18, -24, 56, -33, 6, -86, -102, 231, 186, -276, 102, 224, -252, -312, -654, 633, 432, -371, 732, 1932, -464, -984, -3168, -2174, 2214, -2559, 2020, 6909, 4674, -494, 792, -8928, -1542, -10077, -12912, 7321, 7860, 18984, 10786, 2829, -3018, 8283, -39516, 1842, -12752, -5208, 15708, -23363, 6318, 37113, 15828, -38493, 55200, -15118, 89004, -55050, -44986, -27966, -66000, -81153,
    -17418, 76206, 102470, 169356, -144606, 186609, -64110, -30885, -168950, -74454, -56460, 142021, 19290, -27474, 184044, -159582, 117240, -344916]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rv4_eq : rowVec 6 6 12 = rv4 := by
  decide +kernel

private theorem rv4_rep : RepC rv4 (rowPS ℂ 6 6 12) := by
  rw [← rv4_eq]
  exact rowVec_repC 6 6 12

def rv5 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -7, 14, 7, -49, 16, 70, -34, -49, 42, -37, 14, -89, 42, 394, -95, -406, -100, 140, -3, -141, -277, 1620, 196, -1187, 589, -785, -1338, -1395, -1205, 2634, 7008, -818, 2033, -1962, -5932, -3827, -9196, -591, 8087, 7624, 7242, 17137, -6390, 10616, -25745, -37062, -733, 1472, 9976, 18160, 16463, 11438, 35110, -59379, 27703, -8185, -7630, -19443, -40346, 16494, 25490, -49847, -56610, 104157, -35381, 182906,
    -7631, 28404, -5571, -89436, -185767, -70688, -2963, 18008, 156678, -144636, 304531, 451, 100857, -172081, -54293, 3910, 140286]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rv5_eq : rowVec 7 5 13 = rv5 := by
  decide +kernel

private theorem rv5_rep : RepC rv5 (rowPS ℂ 7 5 13) := by
  rw [← rv5_eq]
  exact rowVec_repC 7 5 13

def rv6 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -8, 20, 0, -70, 60, 88, -84, -93, 40, 54, 40, -90, 148, 302, -612, -335, 64, 570, 720, -519, -324, 1070, -1020, -1792, 924, -1222, 1924, 948, 1008, 4020, -136, -5286, -6392, -7450, 1520, 13430, -1320, 14652, 4768, -3458, -4896, -23028, -16344, 4555, -7108, -1156, 52840, 16486, 36804, -40176, -36092, -4110, -30508, -17038, 19632, 6594, 7288, 59178, -79800, 94727, -6700, 3096, 1028, -20394, -1368,
    12616, -98460, -152116, 78792, -58622, 228852, -53375, 151976, 142310, -41360, -195799, -11524, -37716, -146088, 85849, -221516, 239046]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rv6_eq : rowVec 8 4 14 = rv6 := by
  decide +kernel

private theorem rv6_rep : RepC rv6 (rowPS ℂ 8 4 14) := by
  rw [← rv6_eq]
  exact rowVec_repC 8 4 14

def rv7 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -9, 27, -12, -90, 132, 81, -183, -126, 104, 288, -54, -234, 153, -15, -805, 381, 621, 752, 594, -2376, -598, 444, -33, 784, 1002, -150, 2997, -1026, -2736, -243, -8049, 2808, -1904, 3231, 19842, 10447, -13839, -12231, -17002, -9714, 9018, -14641, 38520, 19905, 13347, 8277, -20202, -25637, -23481, -55740, -14218, 77073, -1503, 96104, -21522, -21918, 13636, -15183, -45621, -30316, 72, -1350, 32773,
    -157815, 159801, -3893, 46551, 60234, 45479, 19590, -41568, -129668, -159480, 168111, -206638, 93780, -41193, 72575, 82188, 121698, -23826]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rv7_eq : rowVec 9 3 15 = rv7 := by
  decide +kernel

private theorem rv7_rep : RepC rv7 (rowPS ℂ 9 3 15) := by
  rw [← rv7_eq]
  exact rowVec_repC 9 3 15

def rv8 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -10, 35, -30, -105, 236, 20, -332, -85, 280, 637, -550, -582, 320, -231, 38, 1240, 396, -650, -756, -3240, 1282, 2054, 3250, 2468, -6474, -518, 310, -2114, -1058, -275, 334, 15763, -864, -3700, 8370, -23554, -14090, -18613, 17774, 40301, 20540, 822, 6148, -40925, -30046, 2772, -71550, 48865, 31132, 57175, 30930, -7379, 3266, -21299, -79026, -73556, 53826, -59855, 100380, -53863, 85786, 110107,
    -42044, -38459, 27496, 33396, -146362, 55857, -257314, -33538, 18562, 287848, 209346, -37270, -75364, -91162, -75196, -218567, 494184, -134289]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rv8_eq : rowVec 10 2 16 = rv8 := by
  decide +kernel

private theorem rv8_rep : RepC rv8 (rowPS ℂ 10 2 16) := by
  rw [← rv8_eq]
  exact rowVec_repC 10 2 16

def rhsVec : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 1, -6, 5, 22, -20, -18, -71, 70, 97, 2, 250, -396, -120, -172, 12, -580, 730, 1210, 1479, -1094, -1060, 1260, -6460, 1798, 875, -2226, 1580, 11160, -8572, 3070, 9059, -2786, 3745, -16842, -6590, -2028, 7800, -42170, 6193, 43698, 36382, -32956, 15965, 65712, -32104, -66620, -31052, 61370, -24127, -33536, -1166, 12266, 36840, -107374, -171544, 127522, 161837, -19080, 301324, 169366, -293612, 154914, -130000, -49536,
    -284627, -236560, -231262, -135370, -196868, 596046, 566724, -129752, 536425, -376202, 1132436, 74622, -722556, -1546750, -218117, -606938, 894404, 1439778, 299775, -502826, -982784, -7302, -1277853, 1936110, 847314]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rhsVec_eq : av (av (av (av (av (av (av (av ((sv (1) rv0)) (sv (-4) rv1)) (sv (-6) rv2)) (sv (-4) rv3)) (sv (-9) rv4)) (sv (4) rv5)) (sv (-6) rv6)) (sv (4) rv7)) (sv (1) rv8) = rhsVec := by
  decide +kernel

private theorem rhsVec_rep : RepC rhsVec (evenp+hp*oddp) := by
  rw [← rhsVec_eq,rhs_split]
  have h := av_rep (av_rep (av_rep (av_rep (av_rep (av_rep (av_rep (av_rep ((sv_rep (1) rv0_rep)) (sv_rep (-4) rv1_rep)) (sv_rep (-6) rv2_rep)) (sv_rep (-4) rv3_rep)) (sv_rep (-9) rv4_rep)) (sv_rep (4) rv5_rep)) (sv_rep (-6) rv6_rep)) (sv_rep (4) rv7_rep)) (sv_rep (1) rv8_rep)
  convert h using 1 <;> try rfl
  norm_num [map_one,map_neg,map_ofNat] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem signed_certificate : dv wsv (sv 4 rhsVec) = List.replicate (cutoff+1) 0 := by
  decide +kernel

theorem signed_coeff_zero (n : ℕ) (hn : n ≤ cutoff) :
    (ePS-hp*oPS).coeff n=0 := by
  have hr := dv_rep wsv_rep (sv_rep 4 rhsVec_rep)
  rw [signed_certificate] at hr
  have he := hr n hn
  have hread : read (List.replicate (cutoff+1) 0) n = 0 := by
    unfold read
    rw [List.getElem?_replicate_of_lt (Nat.lt_succ_of_le hn)] <;> rfl
  rw [hread,Int.cast_zero] at he
  have hid : ePS-hp*oPS=wp^2-PowerSeries.C (4:ℂ)*(evenp+hp*oddp) := by
    unfold ePS oPS
    have hc : PowerSeries.C (4:ℂ) = (4:PowerSeries ℂ) := by simp only [map_ofNat]
    rw [hc]
    ring
  rw [hid]
  exact he.symm

theorem residual_coeff_zero (n : ℕ) (hn : n ≤ cutoff) :
    residualPS.coeff n=0 := by
  have he : residualPS=(ePS-hp*oPS)*(ePS+hp*oPS) := by
    unfold residualPS
    calc
      _ = ePS^2-hp^2*oPS^2 := by rw [hp_sq]
      _ = _ := by ring
  rw [he,PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro a ha
  have h : a.1+a.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  rw [signed_coeff_zero a.1 (by omega),zero_mul]

private theorem sign_coeff : (hp*oPS).coeff 9=(-16:ℂ) := by
  have hodd : hp*oPS =
      -16*rowPS ℂ 3 9 9-16*rowPS ℂ 5 7 11+
      16*rowPS ℂ 7 5 13+16*rowPS ℂ 9 3 15 := by
    unfold oPS oddp hp up vp rowPS
    ring
  have h1 := rv1_rep 9 (by decide)
  have h3 := rv3_rep 9 (by decide)
  have h5 := rv5_rep 9 (by decide)
  have h7 := rv7_rep 9 (by decide)
  norm_num [read,rv1,rv3,rv5,rv7] at h1 h3 h5 h7
  rw [hodd]
  have c16 : (16 : PowerSeries ℂ) = PowerSeries.C (16:ℂ) := by simp only [map_ofNat]
  rw [c16]
  simp only [map_add,map_sub,neg_mul,map_neg,PowerSeries.coeff_C_mul,
    ← h1,← h3,← h5,← h7]
  norm_num

theorem sign_nonzero : ePS+hp*oPS ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : PowerSeries ℂ => p.coeff 9) h
  have h2 := signed_coeff_zero 9 (by decide)
  simp only [map_add,map_zero,sign_coeff] at h1
  simp only [map_sub,sign_coeff] at h2
  have hc : (32:ℂ) = 0 := by
    linear_combination h2 - h1
  norm_num at hc

def Realizes (q : ℂ) (p : PowerSeries ℂ) (v : ℂ) : Prop :=
  HasSum (fun n : ℕ => p.coeff n*q^n) v

theorem realizes_X (q : ℂ) (s : ℕ) :
    Realizes q (PowerSeries.X^s) (q^s) := by
  unfold Realizes
  have h : HasSum (fun n : ℕ => if n=s then q^s else 0) (q^s) :=
    hasSum_ite_eq s (q^s)
  apply h.congr_fun
  intro n
  by_cases hns : n=s
  · subst n
    simp [PowerSeries.coeff_X_pow]
  · simp [PowerSeries.coeff_X_pow,hns]

theorem realizes_mul {q a b : ℂ} {p r : PowerSeries ℂ}
    (hp : Realizes q p a) (hr : Realizes q r b) :
    Realizes q (p*r) (a*b) :=
  hasSum_coeff_mul643 p r q a b hp hr

theorem realizes_pow {q a : ℂ} {p : PowerSeries ℂ}
    (hp : Realizes q p a) (s : ℕ) : Realizes q (p^s) (a^s) := by
  induction s with
  | zero => simpa using realizes_X q 0
  | succ s ih => simpa only [pow_succ] using realizes_mul ih hp

theorem realizes_epD (q : ℂ) (hq : ‖q‖ < 1)
    (d : ℕ) (hd : d ≠ 0) :
    Realizes q (epD ℂ d hd) (eulerDisk643 (q^d)) := by
  have hqd : ‖q^d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hd
  have h := hasSum_qPochInfPS_complex643 (q^d) hqd
  have hi : Function.Injective (fun n : ℕ => d*n) := by
    intro a b hab
    exact mul_left_cancel₀ hd hab
  let fn : ℕ → ℂ := fun n => (ep ℂ).coeff n*(q^d)^n
  have hf : HasSum fn (eulerDisk643 (q^d)) := h
  have he : HasSum (Function.extend (fun n : ℕ => d*n) fn 0)
      (eulerDisk643 (q^d)) := (hasSum_extend_zero hi).2 hf
  unfold Realizes
  refine he.congr_fun ?_
  intro n
  rw [epD,PowerSeries.coeff_expand]
  by_cases hn : d ∣ n
  · obtain ⟨k,rfl⟩ := hn
    rw [if_pos (dvd_mul_right d k), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
      hi.extend_apply]
    simp [fn,pow_mul]
  · rw [if_neg hn,zero_mul]
    have hnr : n ∉ Set.range (fun k : ℕ => d*k) := by
      rintro ⟨k,rfl⟩
      exact hn (dvd_mul_right d k)
    rw [Function.extend_apply' _ _ _ hnr] <;> rfl

def qnome (τ : ℍ) : ℂ := Function.Periodic.qParam 1 (τ : ℂ)

theorem qnome_lt (τ : ℍ) : ‖qnome τ‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one (by norm_num) τ.im_pos

theorem eta_pow_q (d r : ℕ) (τ : ℍ) :
    ModularForm.eta ((d : ℂ)*(τ : ℂ))^r =
      Complex.exp ((Real.pi : ℂ)*Complex.I*(τ : ℂ)/12 * ((d*r : ℕ) : ℂ)) *
        eulerDisk643 ((qnome τ)^d)^r := by
  rw [RNotes.PartIII.Chapter06.EtaSTTransform.eta_eq_etaProduct,
    RNotes.PartIII.Chapter06.EtaProductPhase.etaProduct,mul_pow,
    ← Complex.exp_nat_mul]
  have hq : RNotes.PartIII.Chapter06.EtaProductPhase.q ((d : ℂ)*(τ : ℂ)) =
      (qnome τ)^d := by
    unfold RNotes.PartIII.Chapter06.EtaProductPhase.q qnome Function.Periodic.qParam
    simp only [Complex.ofReal_one,div_one]
    rw [← Complex.exp_nat_mul]
    congr 1 <;> ring
  rw [hq]
  change Complex.exp ((r : ℂ)*((Real.pi : ℂ)*Complex.I*((d : ℂ)*(τ : ℂ))/12)) *
      eulerDisk643 ((qnome τ)^d)^r = _
  have he : (r : ℂ)*((Real.pi : ℂ)*Complex.I*((d : ℂ)*(τ : ℂ))/12) =
      (Real.pi : ℂ)*Complex.I*(τ : ℂ)/12*((d*r : ℕ) : ℂ) := by
    push_cast <;> ring
  rw [he] <;> rfl


end
end RNotes.PartI.Chapter15.Entry1591Series


