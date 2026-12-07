-- Prove2me | Definitions.hex_31.hex_61.Def_RNotes_PartI_Chapter17_Degree17Multiplier
-- name    : RNotes_PartI_Chapter17_Degree17Multiplier
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T14:38:52.86746+00:00
-- url     : https://prove2.me/theorems/31613efd-1795-5a45-8aff-88edab2562cf
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Degree17Multiplier
-- statement:
--   Support module `RNotes.PartI.Chapter17.Degree17Multiplier` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 95 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Degree17Multiplier of the rnote repository at 1c2af71d.

import Definitions.hex_e3.hex_9b.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Series
import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_fa.hex_be.Def_RNotes_PartI_Chapter05_ThetaConstants

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Seven holomorphic eta products for the degree-seventeen multiplier.
All have weight 12, level 68 and trivial character. The common X^25
factor in their q-expansions reduces the coefficient cutoff to 83. -/
namespace RNotes.PartI.Chapter17.Degree17Multiplier

open RNotes RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open RNotes.PartI.Chapter15.Entry1591Series
  (ep epD epN Realizes realizes_X realizes_mul realizes_pow realizes_epD eta_pow_q qnome qnome_lt)
open RNotes.PartI.Chapter17 (f)
open RNotes.PartI.Chapter02 (qPochR qPochR_pos)
open RNotes.PartI.Chapter05.ThetaConstants (realQPoch)
open UpperHalfPlane Filter Set
open scoped BigOperators Topology ModularForm MatrixGroups Manifold

noncomputable section

private def aa : Fin 7 → ℕ := ![4,2,0,3,2,1,2]
private def bb : Fin 7 → ℕ := ![2,2,8,2,5,5,6]
private def cc : Fin 7 → ℕ := ![2,4,0,3,1,2,2]
private def dd : Fin 7 → ℕ := ![4,6,8,5,6,7,6]
private def ee : Fin 7 → ℕ := ![6,6,0,6,3,3,2]
private def ff : Fin 7 → ℕ := ![6,4,8,5,7,6,6]
private def ss : Fin 7 → ℕ := ![4,0,4,2,4,2,0]
private def cutoff : ℕ := 83
private def count (d : ℕ) : ℕ := cutoff/d+1

private def rowPS (R : Type*) [CommRing R] (i : Fin 7) (s : ℕ) : PowerSeries R :=
  PowerSeries.X^s *
    (epD R 1 (by decide))^(aa i) *
    (epD R 2 (by decide))^(bb i) *
    (epD R 4 (by decide))^(cc i) *
    (epD R 17 (by decide))^(dd i) *
    (epD R 34 (by decide))^(ee i) *
    (epD R 68 (by decide))^(ff i)

private def rowFinitePS (i : Fin 7) : PowerSeries ℤ :=
  PowerSeries.X^(ss i) *
    (epN ℤ 1 (count 1))^(aa i) *
    (epN ℤ 2 (count 2))^(bb i) *
    (epN ℤ 4 (count 4))^(cc i) *
    (epN ℤ 17 (count 17))^(dd i) *
    (epN ℤ 34 (count 34))^(ee i) *
    (epN ℤ 68 (count 68))^(ff i)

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

private theorem row_agrees (i : Fin 7) : Agrees (rowPS ℤ i (ss i)) (rowFinitePS i) := by
  unfold rowPS rowFinitePS
  exact agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_refl _) (agrees_pow (epD_agrees 1 (by decide)) _)) (agrees_pow (epD_agrees 2 (by decide)) _)) (agrees_pow (epD_agrees 4 (by decide)) _)) (agrees_pow (epD_agrees 17 (by decide)) _)) (agrees_pow (epD_agrees 34 (by decide)) _)) (agrees_pow (epD_agrees 68 (by decide)) _)

def seed (m : ℕ) : List ℤ :=
  (List.range (cutoff+1)).map fun n => if n=m then 1 else 0

def step (a : List ℤ) (d : ℕ) : List ℤ :=
  List.zipWith (fun x y : ℤ => x-y) a (List.replicate d 0 ++ a)

def Rep (a : List ℤ) (p : PowerSeries ℤ) : Prop :=
  ∀ n ≤ cutoff, a[n]? = some (p.coeff n)

theorem seed_rep (m : ℕ) : Rep (seed m) (PowerSeries.X^m) := by
  intro n hn
  simp only [seed,List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hn),
    PowerSeries.coeff_X_pow,Option.map_some]

theorem step_rep (a : List ℤ) (p : PowerSeries ℤ) (d : ℕ)
    (ha : Rep a p) : Rep (step a d) (p*(1-PowerSeries.X^d)) := by
  intro n hn
  rw [step,List.getElem?_zipWith,ha n hn]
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
  | n+1,v => step (repeatStep d n v) d

theorem repeatStep_rep (d r : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (repeatStep d r v) (p*(1-PowerSeries.X^d)^r) := by
  induction r with
  | zero => simpa [repeatStep] using h
  | succ r ih =>
    simpa only [repeatStep,pow_succ,mul_assoc] using
      step_rep _ _ d ih

def block (d r : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | N+1,v => repeatStep (d*(N+1)) r (block d r N v)

theorem block_rep (d r N : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (block d r N v) (p*(epN ℤ d N)^r) := by
  induction N with
  | zero => simpa [block,epN] using h
  | succ N ih =>
    simpa only [block,epN,Finset.prod_range_succ,mul_pow,mul_assoc] using
      repeatStep_rep (d*(N+1)) r _ _ ih

private def rowVec (i : Fin 7) : List ℤ :=
  block 68 (ff i) (count 68) (block 34 (ee i) (count 34) (block 17 (dd i) (count 17) (block 4 (cc i) (count 4) (block 2 (bb i) (count 2) (block 1 (aa i) (count 1) (seed (ss i)))))))

private theorem rowVec_rep (i : Fin 7) : Rep (rowVec i) (rowPS ℤ i (ss i)) := by
  have h : Rep (rowVec i) (rowFinitePS i) := by
    unfold rowVec rowFinitePS
    exact block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (seed_rep _))))))
  intro n hn
  rw [h n hn,row_agrees i n hn]

private theorem row_map (i : Fin 7) (s : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (rowPS ℤ i s) = rowPS ℂ i s := by
  simp [rowPS,epD,ep,PowerSeries.map_expand,
    RNotesQseries.PartIV.Ch19.map_qPochInfPS]

def av (v w : List ℤ) : List ℤ := List.zipWith (·+·) v w
def dv (v w : List ℤ) : List ℤ := List.zipWith (·-·) v w
def sv (c : ℕ) (v : List ℤ) : List ℤ := v.map fun a => (c:ℤ)*a

theorem av_rep {v w : List ℤ} {p q : PowerSeries ℤ}
    (hv : Rep v p) (hw : Rep w q) : Rep (av v w) (p+q) := by
  intro n hn
  rw [av,List.getElem?_zipWith,hv n hn,hw n hn,map_add] <;> rfl

theorem dv_rep {v w : List ℤ} {p q : PowerSeries ℤ}
    (hv : Rep v p) (hw : Rep w q) : Rep (dv v w) (p-q) := by
  intro n hn
  rw [dv,List.getElem?_zipWith,hv n hn,hw n hn,map_sub] <;> rfl

theorem sv_rep (c : ℕ) {v : List ℤ} {p : PowerSeries ℤ}
    (hv : Rep v p) : Rep (sv c v) ((c:PowerSeries ℤ)*p) := by
  intro n hn
  have he : PowerSeries.C (c:ℤ) = (c:PowerSeries ℤ) := by simp only [map_natCast]
  rw [sv,List.getElem?_map,hv n hn,← he,PowerSeries.coeff_C_mul] <;> rfl

private def residual (R : Type*) [CommRing R] : PowerSeries R :=
  rowPS R 0 (ss 0)+rowPS R 1 (ss 1)+rowPS R 2 (ss 2)-2*rowPS R 3 (ss 3)-2*rowPS R 4 (ss 4)-2*rowPS R 5 (ss 5)-rowPS R 6 (ss 6)

private def vv0 : List ℤ :=
  [0,0,0,0,1,-4,0,16,-12,-8,0,-32,58,36,0,-48,-136,72,0,96,131,-128,16,-32,-44,-184,32,128,110,-40,-144,176,-8,784,-288,-544,-583,-632,492,-80,1152,96,976,-64,-970,176,-1000,-16,-1200,536,-416,640,1574,584,-92,608,1364,-4352,-528,640,640,708,-856,32,-56,1352,1088,-5408,-1202,5388,3180,5056,-4370,-1816,-3584,-1344,-8158,-2016,8376,304,7508,504,7328,-4832]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv0_eq : rowVec 0 = vv0 := by
  decide +kernel

private def vv1 : List ℤ :=
  [1,-2,-3,6,-2,8,11,-34,-6,-6,8,58,5,6,-66,-6,27,-56,33,-40,-7,28,83,-12,88,192,-32,-172,-489,-126,-129,558,313,-180,300,-214,566,-330,3,-610,-531,486,-971,400,569,1326,256,314,-1226,-1446,537,94,662,-1408,1779,-1132,-270,1568,-1345,538,-640,684,198,1836,2181,-2034,-1451,-6,-3754,-76,-3310,-1776,3939,6680,4090,-2898,6599,-1512,-3519,-9226,-5927,-9774,11845,16476]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv1_eq : rowVec 1 = vv1 := by
  decide +kernel

private def vv2 : List ℤ :=
  [0,0,0,0,1,0,-8,0,20,0,0,0,-70,0,64,0,56,0,0,0,-125,-8,-160,64,308,-160,0,0,110,560,0,-512,-520,-448,0,0,57,1000,580,1280,-160,-2464,400,0,182,-880,-1912,0,400,4160,1120,0,1190,-456,-2948,-4480,-2316,0,6160,0,0,-1456,2200,4096,-1400,7040,-10400,0,-1330,-9520,2140,3584,12942,-7072,624,0,-2206,0,4920,0,-4780,11200,-22592,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv2_eq : rowVec 2 = vv2 := by
  decide +kernel

private def vv3 : List ℤ :=
  [0,0,1,-3,-2,11,-4,2,1,-44,18,28,33,32,-74,-20,-80,37,99,-60,59,25,33,-51,13,-63,0,42,-217,-209,-215,678,346,455,-102,-716,-34,-578,260,-704,456,223,25,1056,-447,769,142,276,-1818,-913,-239,-232,818,1019,1696,-1909,1473,-1245,-1335,1768,0,-347,-1180,1908,1478,-1864,-2251,-3283,-748,5663,-8,1939,922,4249,868,-1394,-3767,-11088,3981,-3340,-5158,-6121,18113,9194]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv3_eq : rowVec 3 = vv3 := by
  decide +kernel

private def vv4 : List ℤ :=
  [0,0,0,0,1,-2,-6,12,10,-16,4,-32,-24,78,28,20,-48,-80,24,-96,85,36,-48,268,-10,-140,-128,-24,168,24,-316,-380,-72,448,928,16,333,-332,-614,-60,-1668,-12,384,1408,240,-468,1128,-524,1728,-24,-1208,-2688,-786,-48,-1294,2612,2126,2984,-2140,960,-2560,-734,2392,-4664,3336,-2296,1328,-1424,-2302,1910,924,7084,-2410,-5524,3436,9256,-5856,-4032,-1380,-5108,864,192,-5056,-7616]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv4_eq : rowVec 4 = vv4 := by
  decide +kernel

private def vv5 : List ℤ :=
  [0,0,1,-1,-6,5,8,-2,17,-24,-46,24,5,44,42,-28,0,-65,31,-52,-113,127,1,31,33,-49,128,310,83,-347,-547,-414,174,145,566,16,270,894,-620,-88,-764,45,-63,-448,-375,-1813,2154,2012,1226,-123,-711,-1372,-1458,357,-1808,1177,125,2597,-2183,-404,2560,-1949,5432,-3460,-166,-252,-1163,-121,-1744,5241,-3732,-3023,-1482,-561,524,9958,2101,-6048,6173,3452,-5094,-14379,-3615,750]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv5_eq : rowVec 5 = vv5 := by
  decide +kernel

private def vv6 : List ℤ :=
  [1,-2,-7,14,14,-24,7,-42,-54,154,56,-14,-35,-266,6,2,203,232,-275,472,-63,-484,-33,-476,280,352,0,-700,-337,1458,1883,454,-1111,-1940,-2772,610,-1098,70,3023,2294,4413,-2394,-287,-3696,945,3646,-9504,-3230,-4298,5370,5557,9318,6278,-3936,1551,-8764,-8670,-11456,15603,-3470,0,5996,-11746,18396,-8571,15182,-6591,4242,3302,-29836,7642,-5136,18451,1464,-8526,-39882,11279,38808,-7771,1070,15577,42546,-22303,6988]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem vv6_eq : rowVec 6 = vv6 := by
  decide +kernel

private def residualVec : List ℤ :=
  dv (dv (dv (dv (av (av (rowVec 0) (rowVec 1)) (rowVec 2)) (sv 2 (rowVec 3))) (sv 2 (rowVec 4))) (sv 2 (rowVec 5))) (rowVec 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_zero : residualVec = List.replicate (cutoff+1) 0 := by
  unfold residualVec
  rw [vv0_eq,vv1_eq,vv2_eq,vv3_eq,vv4_eq,vv5_eq,vv6_eq]
  decide +kernel

private theorem coeff_int (n : ℕ) (hn : n ≤ cutoff) :
    (residual ℤ).coeff n = 0 := by
  have h : Rep residualVec (residual ℤ) := by
    simpa only [residualVec,residual,Nat.cast_ofNat] using
      dv_rep (dv_rep (dv_rep (dv_rep (av_rep (av_rep (rowVec_rep 0) (rowVec_rep 1)) (rowVec_rep 2)) (sv_rep 2 (rowVec_rep 3))) (sv_rep 2 (rowVec_rep 4))) (sv_rep 2 (rowVec_rep 5))) (rowVec_rep 6)
  rw [finite_zero] at h
  have he := h n hn
  rw [List.getElem?_replicate_of_lt (Nat.lt_succ_of_le hn)] at he
  exact (Option.some.inj he).symm

private theorem coeff_complex (n : ℕ) (hn : n ≤ cutoff) :
    (residual ℂ).coeff n = 0 := by
  have he : PowerSeries.map (Int.castRingHom ℂ) (residual ℤ) = residual ℂ := by
    simp [residual,row_map,map_ofNat]
  rw [← he,PowerSeries.coeff_map,coeff_int n hn]
  exact map_zero _

private abbrev MF (k : ℤ) := ModularForm (Gamma0Real 68) k

private def er (i : Fin 7) (d : ℕ) : ℤ :=
  if d=1 then (aa i:ℤ) else
  if d=2 then (bb i:ℤ) else
  if d=4 then (cc i:ℤ) else
  if d=17 then (dd i:ℤ) else
  if d=34 then (ee i:ℤ) else
  if d=68 then (ff i:ℤ) else
  0

private theorem divs68 : (68:ℕ).divisors={1,2,4,17,34,68} := by
  first
  | decide +kernel
  | ext d
    by_cases hd : d ≤ 68
    · interval_cases d <;> norm_num [Nat.mem_divisors]
    · have hn : d ∉ (68:ℕ).divisors := fun h => hd (Nat.divisor_le h)
      simp only [hn,Finset.mem_insert,Finset.mem_singleton,false_iff]
      omega

private theorem criterion (i : Fin 7) : EtaQuotientCriterion 68 (er i) 12 := by
  refine ⟨by decide,by decide,?_,⟨6,by norm_num⟩,?_,?_,?_,?_⟩
  · rw [etaQuotientWeight_eq_iff,divs68]
    fin_cases i <;> decide +kernel
  · rw [etaInfinityNumerator,divs68]
    fin_cases i <;> decide +kernel
  · rw [etaZeroNumerator,divs68]
    fin_cases i <;> decide +kernel
  · refine ⟨(2:ℚ)^12*17^(if i=6 then (7:ℕ) else 8),?_⟩
    fin_cases i <;> norm_num [etaCharacterArgument,divs68,er,aa,bb,cc,dd,ee,ff,
      Finset.prod_insert,_root_.zpow_natCast] <;> decide +kernel
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold er
    split_ifs <;> positivity

private def form (i : Fin 7) : MF 12 :=
  (etaQuotientModularCriterion 68 (er i) 12 (criterion i)).choose

private theorem form_eq (i : Fin 7) (τ : ℍ) :
    form i τ = etaQuotient 68 (er i) (τ:ℂ) :=
  (etaQuotientModularCriterion 68 (er i) 12 (criterion i)).choose_spec τ

private theorem form_eta (i : Fin 7) (τ : ℍ) :
    form i τ =
      ModularForm.eta (τ:ℂ)^(aa i) *
      ModularForm.eta (2*(τ:ℂ))^(bb i) *
      ModularForm.eta (4*(τ:ℂ))^(cc i) *
      ModularForm.eta (17*(τ:ℂ))^(dd i) *
      ModularForm.eta (34*(τ:ℂ))^(ee i) *
      ModularForm.eta (68*(τ:ℂ))^(ff i) := by
  rw [form_eq,etaQuotient,divs68]
  norm_num [er,Finset.prod_insert,_root_.zpow_natCast] <;> ring

private def rowDisk (i : Fin 7) (s : ℕ) (q : ℂ) : ℂ :=
  q^s *
    eulerDisk643 (q^1)^(aa i) *
    eulerDisk643 (q^2)^(bb i) *
    eulerDisk643 (q^4)^(cc i) *
    eulerDisk643 (q^17)^(dd i) *
    eulerDisk643 (q^34)^(ee i) *
    eulerDisk643 (q^68)^(ff i)

private theorem realizes_row (i : Fin 7) (s : ℕ) (q : ℂ) (hq : ‖q‖<1) :
    Realizes q (rowPS ℂ i s) (rowDisk i s q) := by
  unfold rowPS rowDisk
  exact realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_X q s) (realizes_pow (realizes_epD q hq 1 (by decide)) (aa i))) (realizes_pow (realizes_epD q hq 2 (by decide)) (bb i))) (realizes_pow (realizes_epD q hq 4 (by decide)) (cc i))) (realizes_pow (realizes_epD q hq 17 (by decide)) (dd i))) (realizes_pow (realizes_epD q hq 34 (by decide)) (ee i))) (realizes_pow (realizes_epD q hq 68 (by decide)) (ff i))

private theorem row_exponent (i : Fin 7) :
    aa i+2*bb i+4*cc i+17*dd i+34*ee i+68*ff i=24*(25+ss i) := by
  fin_cases i <;> decide

private theorem form_apply (i : Fin 7) (τ : ℍ) :
    form i τ = rowDisk i (25+ss i) (qnome τ) := by
  have h1 := eta_pow_q 1 (aa i) τ
  have h2 := eta_pow_q 2 (bb i) τ
  have h4 := eta_pow_q 4 (cc i) τ
  have h17 := eta_pow_q 17 (dd i) τ
  have h34 := eta_pow_q 34 (ee i) τ
  have h68 := eta_pow_q 68 (ff i) τ
  simp only [Nat.cast_one,one_mul,pow_one] at h1
  simp only [Nat.cast_ofNat] at h2 h4 h17 h34 h68
  rw [form_eta,h1,h2,h4,h17,h34,h68]
  let z : ℂ := (Real.pi:ℂ)*Complex.I*(τ:ℂ)/12
  have he :
      Complex.exp (z*(aa i:ℂ)) *
        Complex.exp (z*((2*bb i:ℕ):ℂ)) *
        Complex.exp (z*((4*cc i:ℕ):ℂ)) *
        Complex.exp (z*((17*dd i:ℕ):ℂ)) *
        Complex.exp (z*((34*ee i:ℕ):ℂ)) *
        Complex.exp (z*((68*ff i:ℕ):ℂ)) =
        qnome τ^(25+ss i) := by
    rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,
      ← Complex.exp_add,← Complex.exp_add]
    unfold qnome Function.Periodic.qParam
    simp only [Complex.ofReal_one,div_one]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hc : (aa i:ℂ)+2*(bb i:ℂ)+4*(cc i:ℂ)+17*(dd i:ℂ)+
        34*(ee i:ℂ)+68*(ff i:ℂ)=24*((25+ss i:ℕ):ℂ) := by
      exact_mod_cast row_exponent i
    dsimp [z]
    push_cast at hc ⊢
    linear_combination ((Real.pi:ℂ)*Complex.I*(τ:ℂ)/12)*hc
  unfold rowDisk
  rw [← he]
  simp only [pow_one]
  dsimp [z]
  push_cast
  ring

private def qexp {k : ℤ} (f : MF k) : PowerSeries ℂ :=
  UpperHalfPlane.qExpansion 1 (f:ℍ → ℂ)

private theorem qexp_row (i : Fin 7) :
    qexp (form i) = PowerSeries.X^25*rowPS ℂ i (ss i) := by
  have he : rowPS ℂ i (25+ss i) =
      PowerSeries.X^25*rowPS ℂ i (ss i) := by
    unfold rowPS
    rw [pow_add]
    ring
  apply PowerSeries.ext
  intro n
  exact (ModularFormClass.qExpansion_coeff_unique
    (F := MF 12) (f := form i) (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 68)
    (fun τ => by
      have h := realizes_row i (25+ss i) (qnome τ) (qnome_lt τ)
      rw [he,← form_apply] at h
      simpa only [Realizes,qnome,smul_eq_mul] using h) n).symm

private def sc {k : ℤ} (n : ℕ) (f : MF k) : MF k := (n:ℂ) • f

private theorem qexp_add {k : ℤ} (f g : MF k) :
    qexp (f+g)=qexp f+qexp g :=
  ModularForm.qExpansion_add (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 68) f g

private theorem qexp_sub {k : ℤ} (f g : MF k) :
    qexp (f-g)=qexp f-qexp g :=
  ModularForm.qExpansion_sub (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 68) f g

private theorem qexp_mul {k l : ℤ} (f : MF k) (g : MF l) :
    qexp (f.mul g)=qexp f*qexp g :=
  ModularForm.qExpansion_mul (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 68) f g

private theorem qexp_sc {k : ℤ} (n : ℕ) (f : MF k) :
    qexp (sc n f)=(n:PowerSeries ℂ)*qexp f := by
  have hcoe : (↑(sc n f) : ℍ → ℂ) = (n:ℂ) • (f:ℍ → ℂ) := by
    funext τ
    rfl
  unfold qexp
  rw [hcoe,ModularForm.qExpansion_smul (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 68) (n:ℂ) f,
    PowerSeries.smul_eq_C_mul,map_natCast]

private def mainForm : MF 12 :=
  form 0+form 1+form 2-sc 2 (form 3)-sc 2 (form 4)-sc 2 (form 5)-form 6

private theorem qexp_main : qexp mainForm = PowerSeries.X^25*residual ℂ := by
  simp only [mainForm,residual,qexp_add,qexp_sub,qexp_sc,qexp_row,Nat.cast_ofNat]
  ring

private theorem sturm_bound : SturmBound 68 12=108 := by
  have hp : (68:ℕ).primeFactors={2,17} := by
    have h2 : ((2:ℕ)^2).primeFactors=(2:ℕ).primeFactors := by
      first | (apply Nat.primeFactors_pow <;> decide) | decide +kernel
    rw [show (68:ℕ)=2^2*17 by decide,
      Nat.primeFactors_mul (by decide : (2:ℕ)^2 ≠ 0) (by decide : (17:ℕ) ≠ 0),
      h2,Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 17)] <;> decide
  norm_num [SturmBound,Gamma0_index,gamma0Rad,hp,Finset.prod_insert]

private theorem main_zero : mainForm=0 := by
  refine sturm_theorem 68 12 (by decide) mainForm ?_
  intro n hn
  rw [sturm_bound] at hn
  change (qexp mainForm).coeff n=0
  rw [qexp_main,mul_comm (PowerSeries.X^25),PowerSeries.coeff_mul_X_pow']
  split_ifs with h
  · exact coeff_complex _ (by unfold cutoff; omega)
  · rfl

private theorem series_zero : residual ℂ=0 := by
  have h : qexp mainForm=0 := by
    rw [main_zero]
    exact UpperHalfPlane.qExpansion_zero 1
  rw [qexp_main] at h
  exact (mul_eq_zero.mp h).resolve_left
    (pow_ne_zero 25 (PowerSeries.X_ne_zero (R := ℂ)))

private theorem radd {q a b : ℂ} {p r : PowerSeries ℂ}
    (hp : Realizes q p a) (hr : Realizes q r b) : Realizes q (p+r) (a+b) := by
  unfold Realizes at *
  apply (hp.add hr).congr_fun
  intro n
  simp only [map_add,add_mul]

private theorem rsub {q a b : ℂ} {p r : PowerSeries ℂ}
    (hp : Realizes q p a) (hr : Realizes q r b) : Realizes q (p-r) (a-b) := by
  unfold Realizes at *
  apply (hp.sub hr).congr_fun
  intro n
  simp only [map_sub,sub_mul]

private theorem rscale (m : ℕ) {q a : ℂ} {p : PowerSeries ℂ}
    (hp : Realizes q p a) : Realizes q ((m:PowerSeries ℂ)*p) ((m:ℂ)*a) := by
  have h : Realizes q (PowerSeries.C (m:ℂ)*p) ((m:ℂ)*a) := by
    unfold Realizes at *
    apply (hp.mul_left (m:ℂ)).congr_fun
    intro n
    rw [PowerSeries.coeff_C_mul,mul_assoc]
  simpa only [map_natCast] using h

private theorem disk_zero (q : ℂ) (hq : ‖q‖<1) :
    rowDisk 0 (ss 0) q+rowDisk 1 (ss 1) q+rowDisk 2 (ss 2) q-2*rowDisk 3 (ss 3) q-2*rowDisk 4 (ss 4) q-2*rowDisk 5 (ss 5) q-rowDisk 6 (ss 6) q=0 := by
  have h : Realizes q (residual ℂ)
      (rowDisk 0 (ss 0) q+rowDisk 1 (ss 1) q+rowDisk 2 (ss 2) q-2*rowDisk 3 (ss 3) q-2*rowDisk 4 (ss 4) q-2*rowDisk 5 (ss 5) q-rowDisk 6 (ss 6) q) := by
    simpa only [residual,Nat.cast_ofNat] using
      rsub (rsub (rsub (rsub (radd (radd (realizes_row 0 (ss 0) q hq) (realizes_row 1 (ss 1) q hq)) (realizes_row 2 (ss 2) q hq)) (rscale 2 (realizes_row 3 (ss 3) q hq))) (rscale 2 (realizes_row 4 (ss 4) q hq))) (rscale 2 (realizes_row 5 (ss 5) q hq))) (realizes_row 6 (ss 6) q hq)
  rw [series_zero] at h
  have hz : HasSum (fun _ : ℕ => (0:ℂ))
      (rowDisk 0 (ss 0) q+rowDisk 1 (ss 1) q+rowDisk 2 (ss 2) q-2*rowDisk 3 (ss 3) q-2*rowDisk 4 (ss 4) q-2*rowDisk 5 (ss 5) q-rowDisk 6 (ss 6) q) := by
    simpa only [Realizes,map_zero,zero_mul] using h
  exact hz.unique hasSum_zero

private lemma abs17 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : |q| < 1 := by
  simpa only [abs_of_pos h0] using h1

private lemma realP17 (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q = qPochR a q := by
  simpa only [realQPoch, Complex.ofReal_re] using
    (congrArg Complex.re
      (RNotes.PartI.Chapter02.Euler251Products.poch_cast a q hq)).symm

private lemma f_eq17 (q : ℝ) (hq : |q| < 1) :
    f q = qPochR q q := realP17 q q hq

private lemma f_pos17 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < f q := by
  rw [f_eq17 q (abs17 q h0 h1)]
  exact qPochR_pos q q (abs17 q h0 h1) (abs17 q h0 h1)

private theorem euler_real {x : ℝ} (hx : |x|<1) :
    eulerDisk643 (x:ℂ)=(f x:ℂ) := by
  rw [f_eq17 x hx,RNotes.PartI.Chapter02.Euler251Products.poch_cast x x hx]
  unfold eulerDisk643 qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private def rowReal (i : Fin 7) (q : ℝ) : ℝ :=
  q^(ss i) *
    f (q^1)^(aa i) *
    f (q^2)^(bb i) *
    f (q^4)^(cc i) *
    f (q^17)^(dd i) *
    f (q^34)^(ee i) *
    f (q^68)^(ff i)

private theorem rowDisk_real (i : Fin 7) (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    rowDisk i (ss i) (q:ℂ) = (rowReal i q:ℂ) := by
  have hd (d : ℕ) (hd : d≠0) :
      eulerDisk643 ((q:ℂ)^d)=(f (q^d):ℂ) := by
    simpa only [Complex.ofReal_pow] using
      euler_real (RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 d hd)
  unfold rowDisk rowReal
  rw [hd 1 (by decide),hd 2 (by decide),hd 4 (by decide),hd 17 (by decide),hd 34 (by decide),hd 68 (by decide)]
  push_cast <;> ring

private theorem real_zero (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    rowReal 0 q+rowReal 1 q+rowReal 2 q-2*rowReal 3 q-2*rowReal 4 q-2*rowReal 5 q-rowReal 6 q=0 := by
  have hq : ‖(q:ℂ)‖<1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have h := disk_zero (q:ℂ) hq
  rw [rowDisk_real 0 q h0 h1,
    rowDisk_real 1 q h0 h1,
    rowDisk_real 2 q h0 h1,
    rowDisk_real 3 q h0 h1,
    rowDisk_real 4 q h0 h1,
    rowDisk_real 5 q h0 h1,
    rowDisk_real 6 q h0 h1] at h
  exact_mod_cast h

def numU (q : ℝ) : ℝ := q^2*f q^2*f (q^4)*f (q^68)*f (q^34)^3
def numV (q : ℝ) : ℝ := f q*f (q^17)*f (q^4)^2*f (q^34)^3
def numW (q : ℝ) : ℝ := q^2*f (q^17)^2*f (q^68)^2*f (q^2)^3
def denom (q : ℝ) : ℝ := f q*f (q^4)*f (q^17)*f (q^68)*f (q^2)^2*f (q^34)

/-- The homogeneous polynomial of the four denominator-cleared variables. -/
theorem degree17_cleared (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    numU q^2+numV q^2+numW q^2-
      2*numU q*numV q-2*numU q*numW q-2*numV q*numW q-denom q^2=0 := by
  have h := real_zero q h0 h1
  change q^4 * f (q^1)^4 * f (q^2)^2 * f (q^4)^2 *
      f (q^17)^4 * f (q^34)^6 * f (q^68)^6 +
    q^0 * f (q^1)^2 * f (q^2)^2 * f (q^4)^4 *
      f (q^17)^6 * f (q^34)^6 * f (q^68)^4 +
    q^4 * f (q^1)^0 * f (q^2)^8 * f (q^4)^0 *
      f (q^17)^8 * f (q^34)^0 * f (q^68)^8 -
    2 * (q^2 * f (q^1)^3 * f (q^2)^2 * f (q^4)^3 *
      f (q^17)^5 * f (q^34)^6 * f (q^68)^5) -
    2 * (q^4 * f (q^1)^2 * f (q^2)^5 * f (q^4)^1 *
      f (q^17)^6 * f (q^34)^3 * f (q^68)^7) -
    2 * (q^2 * f (q^1)^1 * f (q^2)^5 * f (q^4)^2 *
      f (q^17)^7 * f (q^34)^3 * f (q^68)^6) -
    (q^0 * f (q^1)^2 * f (q^2)^6 * f (q^4)^2 *
      f (q^17)^6 * f (q^34)^2 * f (q^68)^6) = 0 at h
  simp only [pow_zero, pow_one, mul_one, one_mul] at h
  let j := f (q^2)^2*f (q^17)^4*f (q^68)^4
  have hp (n : ℕ) (hn : n≠0) : 0<f (q^n) :=
    f_pos17 _ (pow_pos h0 _) (pow_lt_one₀ h0.le h1 hn)
  have hj : j≠0 := mul_ne_zero (mul_ne_zero
    (pow_ne_zero 2 (hp 2 (by decide)).ne')
    (pow_ne_zero 4 (hp 17 (by decide)).ne')) (pow_ne_zero 4 (hp 68 (by decide)).ne')
  have hh : j*(numU q^2+numV q^2+numW q^2-
      2*numU q*numV q-2*numU q*numW q-2*numV q*numW q-denom q^2)=0 := by
    dsimp only [j,numU,numV,numW,denom]
    linear_combination h
  exact (mul_eq_zero.mp hh).resolve_left hj

end
end RNotes.PartI.Chapter17.Degree17Multiplier


