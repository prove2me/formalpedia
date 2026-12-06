-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_25_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T22:00:50.520397+00:00
-- url     : https://prove2.me/submissions/ff4dac65-a1d3-478c-948a-d6528a8621fc

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_e3.hex_9b.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Series

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_25_a`

Title: Degree-13 elliptic modular identity, component a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.25, p. 391.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

namespace Entry17325aAux

open RNotes RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open RNotes.PartI.Chapter15.Entry1591Series
  (ep epD epN Realizes realizes_X realizes_mul realizes_pow realizes_epD eta_pow_q qnome qnome_lt)
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable
  qPochR_self_even_odd qPochR_neg_mul_self)
open RNotes.PartI.Chapter17 (f nome K)
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge
open UpperHalfPlane Filter Set
open scoped BigOperators Topology ModularForm MatrixGroups Manifold

noncomputable section

/-! Level 52, weight 16. The rows use divisors 1,2,4,13,26,52.
The coefficient calculation follows the Degree39Certificate implementation,
with the local cutoff reduced to the present Sturm bound. -/

private def aa : Fin 5 → ℕ := ![2,4,2,0,2]
private def bb : Fin 5 → ℕ := ![4,0,0,6,2]
private def cc : Fin 5 → ℕ := ![2,2,4,0,2]
private def dd : Fin 5 → ℕ := ![6,4,6,8,6]
private def ee : Fin 5 → ℕ := ![12,16,16,10,14]
private def ff : Fin 5 → ℕ := ![6,6,4,8,6]
private def ss : Fin 5 → ℕ := ![30,33,30,33,32]

private def cutoff : ℕ := 112
private def count (d : ℕ) : ℕ := cutoff/d+1

private def rowPS (R : Type*) [CommRing R] (i : Fin 5) : PowerSeries R :=
  PowerSeries.X^(ss i) *
    (epD R 1 (by decide))^(aa i) *
    (epD R 2 (by decide))^(bb i) *
    (epD R 4 (by decide))^(cc i) *
    (epD R 13 (by decide))^(dd i) *
    (epD R 26 (by decide))^(ee i) *
    (epD R 52 (by decide))^(ff i)

private def rowFinitePS (i : Fin 5) : PowerSeries ℤ :=
  PowerSeries.X^(ss i) *
    (epN ℤ 1 (count 1))^(aa i) *
    (epN ℤ 2 (count 2))^(bb i) *
    (epN ℤ 4 (count 4))^(cc i) *
    (epN ℤ 13 (count 13))^(dd i) *
    (epN ℤ 26 (count 26))^(ee i) *
    (epN ℤ 52 (count 52))^(ff i)

private def Agrees {R : Type*} [CommRing R] (p q : PowerSeries R) : Prop :=
  ∀ n ≤ cutoff, p.coeff n = q.coeff n

private theorem agrees_refl {R : Type*} [CommRing R] (p : PowerSeries R) : Agrees p p :=
  fun _ _ => rfl

private theorem agrees_mul {R : Type*} [CommRing R] {p p' q q' : PowerSeries R}
    (hp : Agrees p p') (hq : Agrees q q') : Agrees (p*q) (p'*q') := by
  intro n hn
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t.1+t.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  rw [hp _ (by omega),hq _ (by omega)]

private theorem agrees_pow {R : Type*} [CommRing R] {p q : PowerSeries R}
    (hp : Agrees p q) (a : ℕ) : Agrees (p^a) (q^a) := by
  induction a with
  | zero => simpa only [pow_zero] using agrees_refl (1 : PowerSeries R)
  | succ a ih => simpa only [pow_succ] using agrees_mul ih hp

private theorem epN_eq_expand (R : Type*) [CommRing R] (d N : ℕ) (hd : d ≠ 0) :
    epN R d N = PowerSeries.expand d hd
      (∏ k ∈ Finset.range N, (1-PowerSeries.X^(k+1))) := by
  simp [epN,map_prod,map_sub,map_pow,PowerSeries.expand_X,← pow_mul]

private theorem epD_agrees (d : ℕ) (hd : d ≠ 0) :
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

private theorem row_agrees (i : Fin 5) : Agrees (rowPS ℤ i) (rowFinitePS i) := by
  unfold rowPS rowFinitePS
  exact (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_mul (agrees_refl _) (agrees_pow (epD_agrees 1 (by decide)) _)) (agrees_pow (epD_agrees 2 (by decide)) _)) (agrees_pow (epD_agrees 4 (by decide)) _)) (agrees_pow (epD_agrees 13 (by decide)) _)) (agrees_pow (epD_agrees 26 (by decide)) _)) (agrees_pow (epD_agrees 52 (by decide)) _))

private def seed (m : ℕ) : List ℤ :=
  (List.range (cutoff+1)).map fun n => if n=m then 1 else 0

private def step (a : List ℤ) (d : ℕ) : List ℤ :=
  List.zipWith (fun x y : ℤ => x-y) a (List.replicate d 0 ++ a)

private def Rep (a : List ℤ) (p : PowerSeries ℤ) : Prop :=
  ∀ n ≤ cutoff, a[n]? = some (p.coeff n)

private theorem seed_rep (m : ℕ) : Rep (seed m) (PowerSeries.X^m) := by
  intro n hn
  simp only [seed,List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hn),
    PowerSeries.coeff_X_pow,Option.map_some]

private theorem step_rep (a : List ℤ) (p : PowerSeries ℤ) (d : ℕ)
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

private def repeatStep (d : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | n+1,v => step (repeatStep d n v) d

private theorem repeatStep_rep (d r : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (repeatStep d r v) (p*(1-PowerSeries.X^d)^r) := by
  induction r with
  | zero => simpa [repeatStep] using h
  | succ r ih =>
    simpa only [repeatStep,pow_succ,mul_assoc] using
      step_rep _ _ d ih

private def block (d r : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | N+1,v => repeatStep (d*(N+1)) r (block d r N v)

private theorem block_rep (d r N : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (block d r N v) (p*(epN ℤ d N)^r) := by
  induction N with
  | zero => simpa [block,epN] using h
  | succ N ih =>
    simpa only [block,epN,Finset.prod_range_succ,mul_pow,mul_assoc] using
      repeatStep_rep (d*(N+1)) r _ _ ih

private def rowVec (i : Fin 5) : List ℤ :=
  (block 52 (ff i) (count 52) (block 26 (ee i) (count 26) (block 13 (dd i) (count 13) (block 4 (cc i) (count 4) (block 2 (bb i) (count 2) (block 1 (aa i) (count 1) (seed (ss i))))))))

private theorem rowVec_rep (i : Fin 5) : Rep (rowVec i) (rowPS ℤ i) := by
  have h : Rep (rowVec i) (rowFinitePS i) := by
    unfold rowVec rowFinitePS
    exact (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (block_rep _ _ _ _ _ (seed_rep _)))))))
  intro n hn
  rw [h n hn,row_agrees i n hn]

private theorem row_map (i : Fin 5) :
    PowerSeries.map (Int.castRingHom ℂ) (rowPS ℤ i) = rowPS ℂ i := by
  simp [rowPS,epD,ep,PowerSeries.map_expand,
    RNotesQseries.PartIV.Ch19.map_qPochInfPS]

private def av (v w : List ℤ) : List ℤ := List.zipWith (·+·) v w
private def dv (v w : List ℤ) : List ℤ := List.zipWith (·-·) v w
private def sv (c : ℕ) (v : List ℤ) : List ℤ := v.map fun a => (c:ℤ)*a

private theorem av_rep {v w : List ℤ} {p q : PowerSeries ℤ}
    (hv : Rep v p) (hw : Rep w q) : Rep (av v w) (p+q) := by
  intro n hn
  rw [av,List.getElem?_zipWith,hv n hn,hw n hn,map_add] <;> rfl

private theorem dv_rep {v w : List ℤ} {p q : PowerSeries ℤ}
    (hv : Rep v p) (hw : Rep w q) : Rep (dv v w) (p-q) := by
  intro n hn
  rw [dv,List.getElem?_zipWith,hv n hn,hw n hn,map_sub] <;> rfl

private theorem sv_rep (c : ℕ) {v : List ℤ} {p : PowerSeries ℤ}
    (hv : Rep v p) : Rep (sv c v) ((c:PowerSeries ℤ)*p) := by
  intro n hn
  have he : PowerSeries.C (c:ℤ) = (c:PowerSeries ℤ) := by simp only [map_natCast]
  rw [sv,List.getElem?_map,hv n hn,← he,PowerSeries.coeff_C_mul] <;> rfl

private def residual (R : Type*) [CommRing R] : PowerSeries R :=
  rowPS R 1 + rowPS R 2 - rowPS R 3 - 4 * rowPS R 4 - rowPS R 0

private def vv0 : List ℤ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-2,-5,10,5,-6,10,-40,-20,50,19,52,-30,-56,-13,-44,37,-80,11,80,309,154,-400,-64,-497,186,380,-154,399,-552,695,296,-725,-194,-389,200,-444,1044,-346,144,1620,-190,354,-1850,-900,-500,-3937,-32,6400,1560,4211,-300,-6894,156,-3896,5228,-6887,-2964,10845,8478,3254,-14700,5726,-20012,6344,10244,-23367,8706,-5104,39292,10770,-8640,15230,-12186,-35200,-22308,5055,-23944,42946,25360,3353,-20708,2111]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem vv0_eq : rowVec 0 = vv0 := by
  decide +kernel

private def vv1 : List ℤ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-4,2,8,-7,4,-14,-8,18,12,32,-40,-21,-12,2,24,-16,44,-46,112,18,-100,-62,-144,145,12,84,120,-108,-124,116,8,-56,164,-300,-168,-318,704,550,-64,-219,-356,180,-1000,902,-1792,-236,2352,1270,2236,-3100,-528,-1439,-1140,1212,888,-549,-1092,4116,-1808,1331,620,-104,-4320,-5521,3192,3676,2312,-662,9568,-7282,9856,654,-23356,-10976,-12144,27283,6948,8742,3120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem vv1_eq : rowVec 1 = vv1 := by
  decide +kernel

private def vv2 : List ℤ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-2,-1,2,-3,10,2,-8,-4,-14,7,4,18,-8,-1,20,-11,32,-81,-16,13,10,112,-48,-17,-70,44,62,-57,-56,-77,56,27,270,63,-56,-28,-92,-370,-48,20,-334,442,-290,1276,220,-645,-112,-1792,824,535,1668,-990,-772,1544,28,1593,-3412,-1175,-2986,-442,4116,-746,468,3288,3236,-539,1626,-5200,-724,-6422,-16,8894,-122,9856,-6228,-6281,-18120,7242,5792,-15479,6684,-9037]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem vv2_eq : rowVec 2 = vv2 := by
  decide +kernel

private def vv3 : List ℤ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-6,0,9,0,10,0,-30,0,0,0,11,-8,42,48,0,-72,-70,-80,18,240,-54,0,49,-88,100,-336,-60,0,68,560,40,-144,-300,432,-110,-392,110,-640,501,-480,180,896,-778,1280,180,-2400,-410,880,292,880,657,2712,1276,-1440,-2437,-4976,-2940,1440,7411,-5360,-1016,5504,-2673,7048,-9396,2368,2010,-2888,16230,-7040,-4626,3592,14320,-9472,-14157,-1672,-20354,96]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem vv3_eq : rowVec 3 = vv3 := by
  decide +kernel

private def vv4 : List ℤ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-2,-3,6,0,4,5,-22,-5,0,15,20,-7,8,-13,18,-29,-28,-45,-30,176,4,35,-66,-120,78,-89,120,-79,-72,157,128,-25,-88,181,-284,-156,-100,-126,74,166,210,575,180,349,400,-2816,-288,269,912,1815,-1080,1008,-1824,1157,-128,-2423,-2394,47,6468,-2430,3600,731,-1524,3251,-2482,-988,-6736,-4312,1488,1530,-2862,15488,5340,-9571,-4868,-9594,5468,-2553,14122,-2031]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem vv4_eq : rowVec 4 = vv4 := by
  decide +kernel

private def residualVec : List ℤ :=
  dv (dv (dv (av (rowVec 1) (rowVec 2)) (rowVec 3))
    (sv 4 (rowVec 4))) (rowVec 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem finite_zero :
    residualVec = List.replicate (cutoff+1) 0 := by
  unfold residualVec
  rw [vv1_eq,vv2_eq,vv3_eq,vv4_eq,vv0_eq]
  decide +kernel

private theorem coeff_int (n : ℕ) (hn : n ≤ cutoff) :
    (residual ℤ).coeff n = 0 := by
  have h : Rep residualVec (residual ℤ) := by
    simpa only [residualVec,residual,Nat.cast_ofNat] using
      dv_rep (dv_rep (dv_rep (av_rep (rowVec_rep 1) (rowVec_rep 2))
        (rowVec_rep 3)) (sv_rep 4 (rowVec_rep 4))) (rowVec_rep 0)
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

private abbrev MF := ModularForm (Gamma0Real 52) 16

private def er (i : Fin 5) (d : ℕ) : ℤ :=
  if d=1 then (aa i:ℤ) else
  if d=2 then (bb i:ℤ) else
  if d=4 then (cc i:ℤ) else
  if d=13 then (dd i:ℤ) else
  if d=26 then (ee i:ℤ) else
  if d=52 then (ff i:ℤ) else 0

private theorem divs52 : (52:ℕ).divisors = {1,2,4,13,26,52} := by
  first
  | decide +kernel
  | ext d
    by_cases hd : d ≤ 52
    · interval_cases d <;> norm_num [Nat.mem_divisors]
    · have hn : d ∉ (52:ℕ).divisors := fun h => hd (Nat.divisor_le h)
      simp only [hn,Finset.mem_insert,Finset.mem_singleton,false_iff]
      omega

private theorem criterion (i : Fin 5) : EtaQuotientCriterion 52 (er i) 16 := by
  refine ⟨by decide,by decide,?_,⟨8,by norm_num⟩,?_,?_,?_,?_⟩
  · rw [etaQuotientWeight_eq_iff,divs52]
    fin_cases i <;> decide +kernel
  · rw [etaInfinityNumerator,divs52]
    fin_cases i <;> decide +kernel
  · rw [etaZeroNumerator,divs52]
    fin_cases i <;> decide +kernel
  · refine ⟨(2:ℚ)^(bb i/2)*4^(cc i/2)*13^(dd i/2)*26^(ee i/2)*52^(ff i/2),?_⟩
    fin_cases i <;> norm_num [etaCharacterArgument,divs52,er,aa,bb,cc,dd,ee,ff,
      Finset.prod_insert,_root_.zpow_natCast] <;> decide +kernel
  · intro c hc
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro d hd
    unfold er
    split_ifs <;> positivity

private def form (i : Fin 5) : MF :=
  (etaQuotientModularCriterion 52 (er i) 16 (criterion i)).choose

private theorem form_eq (i : Fin 5) (τ : ℍ) :
    form i τ = etaQuotient 52 (er i) (τ:ℂ) :=
  (etaQuotientModularCriterion 52 (er i) 16 (criterion i)).choose_spec τ

private theorem form_eta (i : Fin 5) (τ : ℍ) :
    form i τ =
      ModularForm.eta (τ:ℂ)^(aa i) *
      ModularForm.eta (2*(τ:ℂ))^(bb i) *
      ModularForm.eta (4*(τ:ℂ))^(cc i) *
      ModularForm.eta (13*(τ:ℂ))^(dd i) *
      ModularForm.eta (26*(τ:ℂ))^(ee i) *
      ModularForm.eta (52*(τ:ℂ))^(ff i) := by
  rw [form_eq,etaQuotient,divs52]
  norm_num [er,Finset.prod_insert,_root_.zpow_natCast] <;> ring

private def rowDisk (i : Fin 5) (q : ℂ) : ℂ :=
  q^(ss i) *
    eulerDisk643 (q^1)^(aa i) *
    eulerDisk643 (q^2)^(bb i) *
    eulerDisk643 (q^4)^(cc i) *
    eulerDisk643 (q^13)^(dd i) *
    eulerDisk643 (q^26)^(ee i) *
    eulerDisk643 (q^52)^(ff i)

private theorem realizes_row (i : Fin 5) (q : ℂ) (hq : ‖q‖<1) :
    Realizes q (rowPS ℂ i) (rowDisk i q) := by
  unfold rowPS rowDisk
  exact (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_mul (realizes_X q (ss i)) (realizes_pow (realizes_epD q hq 1 (by decide)) (aa i))) (realizes_pow (realizes_epD q hq 2 (by decide)) (bb i))) (realizes_pow (realizes_epD q hq 4 (by decide)) (cc i))) (realizes_pow (realizes_epD q hq 13 (by decide)) (dd i))) (realizes_pow (realizes_epD q hq 26 (by decide)) (ee i))) (realizes_pow (realizes_epD q hq 52 (by decide)) (ff i)))

private theorem row_exponent (i : Fin 5) :
    aa i+2*bb i+4*cc i+13*dd i+26*ee i+52*ff i=24*ss i := by
  fin_cases i <;> decide

private theorem form_apply (i : Fin 5) (τ : ℍ) :
    form i τ = rowDisk i (qnome τ) := by
  have h1 := eta_pow_q 1 (aa i) τ
  have h2 := eta_pow_q 2 (bb i) τ
  have h4 := eta_pow_q 4 (cc i) τ
  have h13 := eta_pow_q 13 (dd i) τ
  have h26 := eta_pow_q 26 (ee i) τ
  have h52 := eta_pow_q 52 (ff i) τ
  simp only [Nat.cast_one,one_mul,pow_one] at h1
  simp only [Nat.cast_ofNat] at h2 h4 h13 h26 h52
  rw [form_eta,h1,h2,h4,h13,h26,h52]
  let z : ℂ := (Real.pi:ℂ)*Complex.I*(τ:ℂ)/12
  have he :
      Complex.exp (z*(aa i:ℂ)) *
      Complex.exp (z*((2*bb i:ℕ):ℂ)) *
      Complex.exp (z*((4*cc i:ℕ):ℂ)) *
      Complex.exp (z*((13*dd i:ℕ):ℂ)) *
      Complex.exp (z*((26*ee i:ℕ):ℂ)) *
      Complex.exp (z*((52*ff i:ℕ):ℂ)) =
        qnome τ^(ss i) := by
    rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,
      ← Complex.exp_add,← Complex.exp_add]
    unfold qnome Function.Periodic.qParam
    simp only [Complex.ofReal_one,div_one]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hc : (aa i:ℂ)+2*(bb i:ℂ)+4*(cc i:ℂ)+13*(dd i:ℂ)+
        26*(ee i:ℂ)+52*(ff i:ℂ)=24*(ss i:ℂ) := by exact_mod_cast row_exponent i
    dsimp [z]
    push_cast at hc ⊢
    linear_combination ((Real.pi:ℂ)*Complex.I*(τ:ℂ)/12)*hc
  unfold rowDisk
  rw [← he]
  simp only [pow_one]
  dsimp [z]
  push_cast
  ring

private def qexp (f : MF) : PowerSeries ℂ :=
  UpperHalfPlane.qExpansion 1 (f:ℍ → ℂ)

private theorem qexp_row (i : Fin 5) :
    qexp (form i) = rowPS ℂ i := by
  apply PowerSeries.ext
  intro n
  exact (ModularFormClass.qExpansion_coeff_unique
    (F := MF) (f := form i) (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 52)
    (fun τ => by
      have h := realizes_row i (qnome τ) (qnome_lt τ)
      rw [← form_apply] at h
      simpa only [Realizes,qnome,smul_eq_mul] using h) n).symm

private def sc (n : ℕ) (f : MF) : MF := (n:ℂ) • f

private theorem qexp_add (f g : MF) :
    qexp (f+g)=qexp f+qexp g :=
  ModularForm.qExpansion_add (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 52) f g

private theorem qexp_sub (f g : MF) :
    qexp (f-g)=qexp f-qexp g :=
  ModularForm.qExpansion_sub (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 52) f g

private theorem qexp_sc (n : ℕ) (f : MF) :
    qexp (sc n f)=(n:PowerSeries ℂ)*qexp f := by
  have hcoe : (↑(sc n f) : ℍ → ℂ) = (n:ℂ) • (f:ℍ → ℂ) := by
    funext τ
    rfl
  unfold qexp
  rw [hcoe,ModularForm.qExpansion_smul (by norm_num : (0:ℝ)<1)
    (gamma0_one_mem_strictPeriods 52) (n:ℂ) f,
    PowerSeries.smul_eq_C_mul,map_natCast]

private def mainForm : MF :=
  form 1 + form 2 - form 3 - sc 4 (form 4) - form 0

private theorem qexp_main : qexp mainForm = residual ℂ := by
  simp only [mainForm,residual,qexp_add,qexp_sub,qexp_sc,qexp_row,Nat.cast_ofNat]

private theorem sturm_bound : SturmBound 52 16 = 112 := by
  have hp : (52:ℕ).primeFactors = {2,13} := by
    rw [show (52:ℕ)=2^2*13 by decide,
      Nat.primeFactors_mul (by norm_num : (2:ℕ)^2 ≠ 0) (by decide : (13:ℕ) ≠ 0),
      Nat.primeFactors_pow 2 (by decide : (2:ℕ) ≠ 0),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 2),
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 13)] <;> decide
  norm_num [SturmBound,Gamma0_index,gamma0Rad,hp,Finset.prod_insert]

private theorem main_zero : mainForm = 0 := by
  refine sturm_theorem 52 16 (by decide) mainForm ?_
  intro n hn
  rw [sturm_bound] at hn
  change (qexp mainForm).coeff n=0
  rw [qexp_main]
  exact coeff_complex n hn

private theorem series_zero : residual ℂ = 0 := by
  have h : qexp mainForm=0 := by
    rw [main_zero]
    exact UpperHalfPlane.qExpansion_zero 1
  rw [qexp_main] at h
  exact h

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
    rowDisk 1 q + rowDisk 2 q - rowDisk 3 q -
      4*rowDisk 4 q - rowDisk 0 q=0 := by
  have hs : Realizes q (residual ℂ)
      (rowDisk 1 q + rowDisk 2 q - rowDisk 3 q -
        4*rowDisk 4 q - rowDisk 0 q) := by
    simpa only [residual,Nat.cast_ofNat] using
      rsub (rsub (rsub (radd (realizes_row 1 q hq) (realizes_row 2 q hq))
        (realizes_row 3 q hq)) (rscale 4 (realizes_row 4 q hq)))
        (realizes_row 0 q hq)
  rw [series_zero] at hs
  have hz : HasSum (fun _ : ℕ => (0:ℂ))
      (rowDisk 1 q + rowDisk 2 q - rowDisk 3 q -
        4*rowDisk 4 q - rowDisk 0 q) := by
    simpa only [Realizes,map_zero,zero_mul] using hs
  exact hz.unique hasSum_zero

private lemma abs_lt13 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : |q| < 1 := by
  simpa only [abs_of_pos h0] using h1

private lemma realP13 (a q : ℝ) (hq : |q| < 1) :
    realQPoch a q = qPochR a q := by
  simpa only [realQPoch, Complex.ofReal_re] using
    (congrArg Complex.re
      (RNotes.PartI.Chapter02.Euler251Products.poch_cast a q hq)).symm

private lemma f_eq13 (q : ℝ) (hq : |q| < 1) :
    f q = qPochR q q := realP13 q q hq

private lemma f_pos13 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < f q := by
  rw [f_eq13 q (abs_lt13 q h0 h1)]
  exact qPochR_pos q q (abs_lt13 q h0 h1) (abs_lt13 q h0 h1)

private theorem euler_real {x : ℝ} (hx : |x|<1) :
    eulerDisk643 (x:ℂ)=(f x:ℂ) := by
  rw [f_eq13 x hx,RNotes.PartI.Chapter02.Euler251Products.poch_cast x x hx]
  unfold eulerDisk643 qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private def realRow (i : Fin 5) (q : ℝ) : ℝ :=
  q^(ss i) *
    f q^(aa i) *
    f (q^2)^(bb i) *
    f (q^4)^(cc i) *
    f (q^13)^(dd i) *
    f (q^26)^(ee i) *
    f (q^52)^(ff i)

private theorem rowDisk_real (i : Fin 5) (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    rowDisk i (q:ℂ) = (realRow i q : ℂ) := by
  have hd (d : ℕ) (hd : d≠0) :
      eulerDisk643 ((q:ℂ)^d)=(f (q^d):ℂ) := by
    simpa only [Complex.ofReal_pow] using
      euler_real (RNotes.PartI.Chapter02.Euler251Products.pow_abs_lt q h0 h1 d hd)
  unfold rowDisk realRow
  rw [hd 1 (by decide),hd 2 (by decide),hd 4 (by decide),hd 13 (by decide),
    hd 26 (by decide),hd 52 (by decide)]
  simp only [pow_one]
  push_cast <;> ring

private theorem product_zero (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    realRow 1 q + realRow 2 q - realRow 3 q -
      4*realRow 4 q - realRow 0 q = 0 := by
  have hq : ‖(q:ℂ)‖<1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have he := disk_zero (q:ℂ) hq
  rw [rowDisk_real 1 q h0 h1,rowDisk_real 2 q h0 h1,
    rowDisk_real 3 q h0 h1,rowDisk_real 4 q h0 h1,rowDisk_real 0 q h0 h1] at he
  exact_mod_cast he

private lemma oddEuler13 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    qPochR q (q^2) = f q / f (q^2) := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  apply (eq_div_iff (f_pos13 _ h20 h21).ne').2
  rw [f_eq13 q (abs_lt13 q h0 h1), f_eq13 (q^2) (abs_lt13 _ h20 h21)]
  exact (qPochR_self_even_odd q (abs_lt13 q h0 h1)).symm

private lemma thetaEuler13 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaTwo q = 2 * q^((1:ℝ)/4) * f (q^4)^2 / f (q^2) ∧
    thetaThree q = f (q^2)^5 / (f q^2 * f (q^4)^2) ∧
    thetaFour q = f q^2 / f (q^2) := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h40 : 0 < q^4 := pow_pos h0 4
  have h41 : q^4 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h2 := abs_lt13 (q^2) h20 h21
  have h4 := abs_lt13 (q^4) h40 h41
  have hf1 := f_pos13 q h0 h1
  have hf2 := f_pos13 (q^2) h20 h21
  have hf4 := f_pos13 (q^4) h40 h41
  have hpow : (q^2)^2 = q^4 := by ring
  have hW : qPochR (-(q^2)) (q^2) = f (q^4) / f (q^2) := by
    apply (eq_div_iff hf2.ne').2
    rw [f_eq13 (q^2) h2, f_eq13 (q^4) h4, ← hpow]
    exact qPochR_neg_mul_self (q^2) h2
  have hUV : qPochR (-q) (q^2) * qPochR q (q^2) =
      qPochR (q^2) ((q^2)^2) := by
    unfold qPochR
    rw [← (qPochR_multipliable (-q) (q^2) h2).tprod_mul
        (qPochR_multipliable q (q^2) h2)]
    apply tprod_congr
    intro n
    rw [show ((q^2)^2)^n = ((q^2)^n)^2 by
      rw [← pow_mul (q^2) 2 n, ← pow_mul (q^2) n 2, Nat.mul_comm 2 n]]
    ring
  have hU : qPochR (-q) (q^2) = f (q^2)^2 / (f q * f (q^4)) := by
    rw [oddEuler13 q h0 h1, oddEuler13 (q^2) h20 h21, hpow] at hUV
    apply (eq_div_iff (mul_ne_zero hf1.ne' hf4.ne')).2
    calc
      _ = (qPochR (-q) (q^2) * (f q / f (q^2))) *
          (f (q^2) * f (q^4)) := by field_simp [hf2.ne'] <;> ring
      _ = _ := by rw [hUV]; field_simp [hf4.ne'] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaTwo_product q h0 h1, realP13 (q^2) (q^2) h2,
      realP13 (-(q^2)) (q^2) h2, ← f_eq13 (q^2) h2, hW]
    field_simp [hf2.ne'] <;> ring
  · rw [thetaThree_product q h0 h1, realP13 (q^2) (q^2) h2,
      realP13 (-q) (q^2) h2, ← f_eq13 (q^2) h2, hU]
    field_simp [hf1.ne', hf4.ne'] <;> ring
  · rw [thetaFour_product q h0 h1, realP13 (q^2) (q^2) h2,
      realP13 q (q^2) h2, ← f_eq13 (q^2) h2, oddEuler13 q h0 h1]
    field_simp [hf2.ne'] <;> ring

/-- Positive cube-root variable for the product of the three theta ratios.
The eta identity is divided only by a strictly positive common factor. -/
theorem theta_multiplier (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    let x := thetaTwo (q^13) / thetaTwo q
    let y := thetaFour (q^13) / thetaFour q
    let z := thetaThree (q^13) / thetaThree q
    ∃ t : ℝ, 0 < t ∧ x*y*z=t^3 ∧
      z*(x+y)-x*y-4*t^2=1 := by
  let x := thetaTwo (q^13) / thetaTwo q
  let y := thetaFour (q^13) / thetaFour q
  let z := thetaThree (q^13) / thetaThree q
  let g := q^((1:ℝ)/4)
  have hg : 0 < g := Real.rpow_pos_of_pos h0 _
  have hg13 : (q^13)^((1:ℝ)/4) = q^3*g := by
    calc
      _ = q^(((13:ℕ):ℝ)*((1:ℝ)/4)) :=
        (Real.rpow_natCast_mul h0.le 13 (1/4)).symm
      _ = q^((3:ℝ)+1/4) := by
        congr 1 <;> norm_num
      _ = _ := by
        rw [Real.rpow_add h0]
        have h3 : q^(3:ℝ)=q^(3:ℕ) := by
          simpa only [Nat.cast_ofNat] using Real.rpow_natCast q 3
        rw [h3] <;> rfl
  let A := f q
  let B := f (q^2)
  let c4 := f (q^4)
  let D := f (q^13)
  let E := f (q^26)
  let F := f (q^52)
  have hFpos (n : ℕ) (hn : n ≠ 0) : 0 < f (q^n) :=
    f_pos13 _ (pow_pos h0 _) (pow_lt_one₀ h0.le h1 hn)
  have hA : 0 < A := f_pos13 q h0 h1
  have hB : 0 < B := hFpos 2 (by decide)
  have hC : 0 < c4 := hFpos 4 (by decide)
  have hD : 0 < D := hFpos 13 (by decide)
  have hE : 0 < E := hFpos 26 (by decide)
  have hF : 0 < F := hFpos 52 (by decide)
  obtain ⟨ht2,ht3,ht4⟩ := thetaEuler13 q h0 h1
  obtain ⟨ht2',ht3',ht4'⟩ := thetaEuler13 (q^13) (pow_pos h0 13)
    (pow_lt_one₀ h0.le h1 (by decide))
  simp only [show (q^13)^2=q^26 by ring,show (q^13)^4=q^52 by ring]
    at ht2' ht3' ht4'
  have hx : x = q^3*F^2*B/(E*c4^2) := by
    change thetaTwo (q^13)/thetaTwo q = _
    rw [ht2',ht2,hg13]
    change (2*(q^3*g)*F^2/E)/(2*g*c4^2/B) = _
    field_simp [hg.ne',hB.ne',hC.ne',hE.ne'] <;> ring
  have hy : y = D^2*B/(E*A^2) := by
    change thetaFour (q^13)/thetaFour q = _
    rw [ht4',ht4]
    change (D^2/E)/(A^2/B) = _
    field_simp [hA.ne',hB.ne',hE.ne'] <;> ring
  have hz : z = E^5*A^2*c4^2/(D^2*F^2*B^5) := by
    change thetaThree (q^13)/thetaThree q = _
    rw [ht3',ht3]
    change (E^5/(D^2*F^2))/(B^5/(A^2*c4^2)) = _
    field_simp [hA.ne',hB.ne',hC.ne',hD.ne',hF.ne'] <;> ring
  let t := q*E/B
  have ht : 0 < t := div_pos (mul_pos h0 hE) hB
  have he := product_zero q h0 h1
  change
    q^33*A^4*B^0*c4^2*D^4*E^16*F^6 +
      q^30*A^2*B^0*c4^4*D^6*E^16*F^4 -
      q^33*A^0*B^6*c4^0*D^8*E^10*F^8 -
      4*(q^32*A^2*B^2*c4^2*D^6*E^14*F^6) -
      q^30*A^2*B^4*c4^2*D^6*E^12*F^6=0 at he
  -- Preserve the last monomial as a parenthesized summand: subtraction
  -- is left-associative, whereas multiplication binds more tightly.
  simp only [pow_zero,mul_one,one_mul] at he
  let M := q^30*A^2*B^4*c4^2*D^6*E^12*F^6
  have hM : 0 < M := by dsimp only [M]; positivity
  change ∃ t : ℝ, 0 < t ∧ x*y*z=t^3 ∧ z*(x+y)-x*y-4*t^2=1
  refine ⟨t,ht,?_,?_⟩
  · rw [hx,hy,hz]
    dsimp only [t]
    field_simp [hA.ne',hB.ne',hC.ne',hD.ne',hE.ne',hF.ne'] <;> ring
  · have hrow1 : M*(z*x) = q^33*A^4*c4^2*D^4*E^16*F^6 := by
      rw [hx,hz]
      dsimp only [M]
      field_simp [hA.ne',hB.ne',hC.ne',hD.ne',hE.ne',hF.ne'] <;> ring
    have hrow2 : M*(z*y) = q^30*A^2*c4^4*D^6*E^16*F^4 := by
      rw [hy,hz]
      dsimp only [M]
      field_simp [hA.ne',hB.ne',hC.ne',hD.ne',hE.ne',hF.ne'] <;> ring
    have hrow3 : M*(x*y) = q^33*B^6*D^8*E^10*F^8 := by
      rw [hx,hy]
      dsimp only [M]
      field_simp [hA.ne',hB.ne',hC.ne',hD.ne',hE.ne',hF.ne'] <;> ring
    have hrow4 : M*t^2 = q^32*A^2*B^2*c4^2*D^6*E^14*F^6 := by
      dsimp only [M,t]
      field_simp [hB.ne'] <;> ring
    apply mul_left_cancel₀ hM.ne'
    calc
      M*(z*(x+y)-x*y-4*t^2) =
          M*(z*x)+M*(z*y)-M*(x*y)-4*(M*t^2) := by ring
      _ = M*1 := by
        rw [hrow1,hrow2,hrow3,hrow4]
        dsimp only [M]
        linear_combination he

theorem uniform (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
      a = (thetaTwo (nome a)/thetaThree (nome a))^4 ∧
      1-a = (thetaFour (nome a)/thetaThree (nome a))^4 ∧
      ch17K a = Real.pi/2 * thetaThree (nome a)^2 := by
  have hK (x : ℝ) (hx : 0 ≤ x) :
      completeEllipticK (Real.sqrt x) = ch17K x := by
    unfold completeEllipticK ch17K
    rw [Real.sq_sqrt hx]
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) =
      Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha0.le]
  have hnome : ellipticNome (Real.sqrt a) = nome a := by
    unfold ellipticNome ratioNome nome
    rw [hc,hK a ha0.le,hK (1-a) (sub_nonneg.mpr ha1.le)]
    <;> change Real.exp (-Real.pi*(ch17K (1-a)/ch17K a)) =
      Real.exp (-Real.pi*ch17K (1-a)/ch17K a)
    <;> congr 1 <;> ring
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hnome] at h
  obtain ⟨hq0,hq1,hka,hca,hkaK⟩ := h
  refine ⟨hq0,hq1,?_,?_,?_⟩
  · calc
      a = (Real.sqrt a)^2 := (Real.sq_sqrt ha0.le).symm
      _ = _ := by rw [hka]; unfold thetaModulus; ring
  · calc
      1-a = (Real.sqrt (1-a))^2 :=
        (Real.sq_sqrt (sub_nonneg.mpr ha1.le)).symm
      _ = _ := by rw [← hc,hca]; unfold thetaComplement; ring
  · exact (hK a ha0.le).symm.trans hkaK

theorem fourth_root (x : ℝ) (hx : 0 ≤ x) :
    Real.rpow (x^4) (1/4 : ℝ)=x := by
  have h := (Real.rpow_natCast_mul hx 4 ((1:ℝ)/4)).symm
  rw [show ((4:ℕ):ℝ)*((1:ℝ)/4)=1 by norm_num,Real.rpow_one] at h
  exact h

theorem sixth_root (x : ℝ) (hx : 0 ≤ x) :
    Real.rpow (x^6) (1/6 : ℝ)=x := by
  have h := (Real.rpow_natCast_mul hx 6 ((1:ℝ)/6)).symm
  rw [show ((6:ℕ):ℝ)*((1:ℝ)/6)=1 by norm_num,Real.rpow_one] at h
  exact h

end

end Entry17325aAux

open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter17 (nome K)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter17 (nome K)
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 13 a b) :
    let m : ℝ := ch17K a / ch17K b;
    m = ((((Real.rpow (b / a) (1 / 4 : ℝ)) + (Real.rpow ((1 - b) / (1 - a)) (1 / 4 : ℝ))) - (Real.rpow ((b * (1 - b)) / (a * (1 - a))) (1 / 4 : ℝ))) - (4 * (Real.rpow ((b * (1 - b)) / (a * (1 - a))) (1 / 6 : ℝ)))) := by
  have hratio : (13 : ℝ) * (K (1-a)/K a) = K (1-b)/K b := by
    change ((13:ℕ):ℝ)*K (1-a)/K a = K (1-b)/K b at hdegree
    simpa only [Nat.cast_ofNat,mul_div_assoc] using hdegree
  have hn : nome b = nome a^13 := by
    unfold nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat,mul_div_assoc]
    rw [← hratio]
    ring
  let q := nome a
  obtain ⟨hq0,hq1,haa,hac,hKa⟩ := Entry17325aAux.uniform a ha0 ha1
  obtain ⟨_,_,hbb,hbc,hKb⟩ := Entry17325aAux.uniform b hb0 hb1
  rw [hn] at hbb hbc hKb
  change 0 < q at hq0
  change q < 1 at hq1
  change a = (thetaTwo q/thetaThree q)^4 at haa
  change 1-a = (thetaFour q/thetaThree q)^4 at hac
  change b = (thetaTwo (q^13)/thetaThree (q^13))^4 at hbb
  change 1-b = (thetaFour (q^13)/thetaThree (q^13))^4 at hbc
  change ch17K a = Real.pi/2*thetaThree q^2 at hKa
  change ch17K b = Real.pi/2*thetaThree (q^13)^2 at hKb
  obtain ⟨hq2,hq3,hq4⟩ := theta_constants_pos q hq0 hq1
  obtain ⟨hr2,hr3,hr4⟩ := theta_constants_pos (q^13) (pow_pos hq0 13)
    (pow_lt_one₀ hq0.le hq1 (by decide))
  let x := thetaTwo (q^13)/thetaTwo q
  let y := thetaFour (q^13)/thetaFour q
  let z := thetaThree (q^13)/thetaThree q
  have hx0 : 0 < x := div_pos hr2 hq2
  have hy0 : 0 < y := div_pos hr4 hq4
  have hz0 : 0 < z := div_pos hr3 hq3
  obtain ⟨t,ht0,hxyz,hpoly⟩ := Entry17325aAux.theta_multiplier q hq0 hq1
  change x*y*z=t^3 at hxyz
  change z*(x+y)-x*y-4*t^2=1 at hpoly
  have hrat1 : b/a=(x/z)^4 := by
    rw [haa,hbb]
    dsimp only [x,z]
    field_simp [hq2.ne',hq3.ne',hr2.ne',hr3.ne'] <;> ring
  have hrat2 : (1-b)/(1-a)=(y/z)^4 := by
    rw [hac,hbc]
    dsimp only [y,z]
    field_simp [hq4.ne',hq3.ne',hr4.ne',hr3.ne'] <;> ring
  have hrat3 : (b*(1-b))/(a*(1-a))=((x/z)*(y/z))^4 := by
    calc
      _ = (b/a)*((1-b)/(1-a)) := by
        field_simp [ha0.ne',(sub_pos.mpr ha1).ne'] <;> ring
      _ = (x/z)^4*(y/z)^4 := by rw [hrat1,hrat2]
      _ = ((x/z)*(y/z))^4 := (mul_pow (x/z) (y/z) 4).symm
  have htRatio : (x/z)*(y/z)=(t/z)^3 := by
    calc
      _ = (x*y*z)/z^3 := by field_simp [hz0.ne'] <;> ring
      _ = t^3/z^3 := congrArg (fun s : ℝ => s/z^3) hxyz
      _ = (t/z)^3 := (div_pow t z 3).symm
  have hrat6 : (b*(1-b))/(a*(1-a))=((t/z)^2)^6 := by
    rw [hrat3,htRatio]
    ring
  have hroot6 : Real.rpow ((b*(1-b))/(a*(1-a))) (1/6:ℝ) = (t/z)^2 := by
    calc
      _ = Real.rpow (((t/z)^2)^6) (1/6:ℝ) :=
        congrArg (fun s : ℝ => Real.rpow s (1/6:ℝ)) hrat6
      _ = _ := Entry17325aAux.sixth_root ((t/z)^2) (sq_nonneg _)
  have hroot1 : Real.rpow (b/a) (1/4:ℝ) = x/z := by
    calc
      _ = Real.rpow ((x/z)^4) (1/4:ℝ) :=
        congrArg (fun s : ℝ => Real.rpow s (1/4:ℝ)) hrat1
      _ = _ := Entry17325aAux.fourth_root (x/z) (div_pos hx0 hz0).le
  have hroot2 : Real.rpow ((1-b)/(1-a)) (1/4:ℝ) = y/z := by
    calc
      _ = Real.rpow ((y/z)^4) (1/4:ℝ) :=
        congrArg (fun s : ℝ => Real.rpow s (1/4:ℝ)) hrat2
      _ = _ := Entry17325aAux.fourth_root (y/z) (div_pos hy0 hz0).le
  have hroot3 : Real.rpow ((b*(1-b))/(a*(1-a))) (1/4:ℝ) = (x/z)*(y/z) := by
    calc
      _ = Real.rpow (((x/z)*(y/z))^4) (1/4:ℝ) :=
        congrArg (fun s : ℝ => Real.rpow s (1/4:ℝ)) hrat3
      _ = _ := Entry17325aAux.fourth_root ((x/z)*(y/z))
        (mul_pos (div_pos hx0 hz0) (div_pos hy0 hz0)).le
  have hm : ch17K a/ch17K b=1/z^2 := by
    rw [hKa,hKb]
    dsimp only [z]
    field_simp [hq3.ne',hr3.ne',Real.pi_ne_zero] <;> ring
  dsimp only
  rw [hm,hroot1,hroot2,hroot3,hroot6]
  apply mul_right_cancel₀ (pow_ne_zero 2 hz0.ne')
  calc
    (1/z^2)*z^2=1 := by field_simp [hz0.ne']
    _ = z*(x+y)-x*y-4*t^2 := hpoly.symm
    _ = _ := by field_simp [hz0.ne'] <;> ring