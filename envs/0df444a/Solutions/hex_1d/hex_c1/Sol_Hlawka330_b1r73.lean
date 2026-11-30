-- Prove2me | solution 1 for Hlawka330.b1r73
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:16:12.283136+00:00
-- url     : https://prove2.me/submissions/969d97b7-400e-4f29-aee0-84af1a1eb9c9

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative543d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222244962440, 10222244962443), (10445922936550, 10445922936553), (10671021239370, 10671021239373),
  (10897527488425, 10897527488428), (11125429590283, 11125429590286), (11354715729700, 11354715729703), (11585374359325, 11585374359328),
  (11817394189931, 11817394189934), (12050764181122, 12050764181125), (12285473532511, 12285473532514), (12521511675318, 12521511675321),
  (12758868264371, 12758868264374), (12997533170488, 12997533170491), (13237496473212, 13237496473215), (13478748453884, 13478748453887),
  (13721279589025, 13721279589028), (13965080544023, 13965080544026), (14210142167091, 14210142167094), (14456455483498, 14456455483501),
  (14704011690045, 14704011690048), (14952802149778, 14952802149781), (15202818386925, 15202818386928), (15454052082043, 15454052082046),
  (15706495067368, 15706495067371), (15960139322350, 15960139322353), (16214976969378, 16214976969381), (16471000269661, 16471000269664),
  (16728201619284, 16728201619287), (16986573545413, 16986573545416), (17246108702644, 17246108702647), (17506799869500, 17506799869503),
  (17768639945048, 17768639945051), (18031621945654, 18031621945657), (18295739001853, 18295739001856), (18560984355331, 18560984355334),
  (18827351356022, 18827351356025), (19094833459307, 19094833459310), (19363424223311, 19363424223314), (19633117306296, 19633117306299),
  (19903906464148, 19903906464151), (20175785547943, 20175785547946), (20448748501608, 20448748501611), (20722789359648, 20722789359651),
  (20997902244961, 20997902244964), (21274081366714, 21274081366717), (21551321018302, 21551321018305), (21829615575364, 21829615575367),
  (22108959493863, 22108959493866), (22389347308236, 22389347308239), (22670773629593, 22670773629596), (22953233143981, 22953233143984),
  (23236720610692, 23236720610695), (23521230860637, 23521230860640), (23806758794756, 23806758794759), (24093299382487, 24093299382490),
  (24380847660275, 24380847660278), (24669398730127, 24669398730130), (24958947758213, 24958947758216), (25249489973501, 25249489973504),
  (25541020666442, 25541020666445), (25833535187682, 25833535187685), (26127028946822, 26127028946825), (26421497411201, 26421497411204),
  (26716936104727, 26716936104730)
]

def supportGridRelative543d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative543d160n64[i.val]!⟩

theorem supportGridValidRelative543d160n64 : supportGridRelative543d160n64.Valid (543/383:ℚ) (543/383:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (271/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1135287911039/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1560233783101/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6135287911039/5000000000000 : ℝ) ^ (271/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6135287911039/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(271/80:ℚ)) ⟨6135287911039, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13830809605179/10000000000000 : ℝ) ^ (271/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13830809605179/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(271/80:ℚ)) ⟨13830809605179, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (271/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(139656613/113481250:ℚ),(4904442861/2269625000:ℚ),(720403/1000000:ℚ),(1135287911039/5000000000000:ℚ),(1560233783101/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0730_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0730_0_valid : cap_relativeHlawka330Band1Box0730_0.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0730_0) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0730_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(205997/100000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0730_1_valid : cap_relativeHlawka330Band1Box0730_1.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0730_1) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0730_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(205997/100000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0730_2_valid : cap_relativeHlawka330Band1Box0730_2.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0730_2) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0730_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(20587/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0730_3_valid : cap_relativeHlawka330Band1Box0730_3.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0730_3) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0730_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(1074099/100000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0730_4_valid : cap_relativeHlawka330Band1Box0730_4.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0730_4) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0730_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0730_5_valid : cap_relativeHlawka330Band1Box0730_5.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0730_5) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0730_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(20587/10000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0730_6_valid : cap_relativeHlawka330Band1Box0730_6.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0730_6) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0730_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(311143441597/312500000000:ℚ),(242791/12500000:ℚ),(242791/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0730_7_valid : cap_relativeHlawka330Band1Box0730_7.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0730_7) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0730_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(1074099/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0730_8_valid : cap_relativeHlawka330Band1Box0730_8.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0730_8) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0730 : ChartReplay 64 79 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative543d160n64 (by decide) (543/383:ℚ) 40905726906962716217667021275218856384387074464942955625174595406396713735328075551177461375192062073880308320992922369890291771052902191635214871530275569054393876033932739764381238859379645084648173466237768029168658426332774397890582837298510102801865594075354204720398235877584521450625274721830131083814993620523746528265701027577887347666865818288218090195545135217427360517499682589537418428753156667327830035962627447867730559009034274223793910757242869996754414004133344214410200234566317798354029996610805911848596855493595042214673308508857748798813768731977205337591539104977655675839539439252779740505603283642727404006248479192854284483164864490731874697039141753049695024737585563303140788882535990794484078488830893863748629144542878528571011003313938986971617675162860438955525149341372425333525181226462336648365333869102163307395699121524995318412013458843809617450498509124251921238812656060449018192497926333210456937199363846823997015317240938356080231643410307411124626563760076546555457026741582037425231799955305225055714995690217581014547777154033070480340844747057510947942828751865381502092242315194666565417385795786201586712481374384840648483884625895034555073726999740369231330988304092515159241410730141501813258382373832327544311866948435129683977964146064920911302429483136300687949854888961593703626734266533115195191459186048196389453594270189653133257642406312519004485010789635441588680949925104194726992079924988779205788484994926831738699098284194525643012124047550258242263236873181569902562958755880920461116164182229487909312343981903670342003602352647909218662904848519258296936512120037964330195326316967964966164693298918496282362454429011992729946348435178016374663379849533715335019650277367430391538472497463672530268609979930713954573874264281507149535018118148054063384476355664991985796663471962988372979040711297627084863060673339732694375510028121174875189231387408954726527444089837572454008850413066194421625494236541296529424860074100271950997375681066769792345221062866016400139686727466 j.val
  caps := ![cap_relativeHlawka330Band1Box0730_0,cap_relativeHlawka330Band1Box0730_1,cap_relativeHlawka330Band1Box0730_2,cap_relativeHlawka330Band1Box0730_3,cap_relativeHlawka330Band1Box0730_4,cap_relativeHlawka330Band1Box0730_5,cap_relativeHlawka330Band1Box0730_6,cap_relativeHlawka330Band1Box0730_7,cap_relativeHlawka330Band1Box0730_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0730_0 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3805796327093390547678298676830401588428570429228994604175079371488975512429605385758629974062016967248097333409231693013780424059271711265264086629974812594536520578135707115607800033839862961212284624997865478748771878478050825437709172584792320 (-497432719950314929763369/113481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_1 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3803052725670505633225567158564590004108306540032089728499964462045376211358006283844637297374380716252694464154625883809733906736829041106103988264675364174279261675902724288886388510955951130562776982374120902423267596673375914581373892043784448 (-497074129492818745246631/113481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_2 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3788789400000742243830587868662742692004240458658762260352801725723767442782302525004137989079168153068755502577319926103972574766821322844139501424434383849775102424958005628014716721710613169359171418762161035436640125321521021175609179382628482 (-9904197172576693056375433/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_3 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3805531794458311255151778289976407929375559963697463518909810976405360443286784731748914999798589024139652402657766404241098401504769663600256922801174500723077742153240741471882278662427894226272390486030314743719187199152540661817021947302428933 (-9947963067310292982702873/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_4 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3804944957094354897146783052615078618035144638096983507257353324703889581441211827085757315677319969379371024965988864107251111505738394810219824444215894938920273259071783173711790839561953926798856554625274639490565302389230171018384572963143937 (-795714332605798158213/181570000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_5 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3804048343575515386751991230226227946783371814741510905013864086882737692556115662384332133176577111918233838924568574113626214137122809920265146748943825557712656581822323541531521219682316621864752245390213470323864210486810235239232067870703873 (-1988817020413641272076213/453925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_6 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3805448808934939752927658425443483320989571764012265573462308972501664890716054914940661581959456586240679117390397580460971908888346098391815577413855054241424759841317442786454961082006369521721816071491335671613161004952603057439528225856000128 (-9947746150858751952727007/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_7 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3805611810631506115444860865921952516659036247370476667134358185099123698786179271928651764534331968944606569891240026428791594477925988792326686923003609870270239196728573809354011100322860299564152743695637749525301620854426481759682455903453441 (-9948172212706982627650019/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_8 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3804972488700822362574383607229732853884878905764827781137643355297481294292007139947677887879419820988948824427190607826196431960244014578941259912819196978377988737036113352036955969662931119498346938128073544491608448247303077332041389689884800 (-9946501197920730692785149/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_9 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3805788044169212321694823434189330116671720554311018127741644800985014816113290054990158341699139407834905178244284632295227002092801426665159750096631221981707136161225417634232935062595248289956584357693907724963649229502112308281570218960765058 (-9948632961869472887422993/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_10 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3805893690522883524969110495280180090459357360141457039417183883184135623830109461451148712348232648932412128426944390508267198260764403321134684596746055532413943834548750527207280997170241222454036277513307154813385464833829027543359916777193729 (-1989781820316019368966213/453925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_11 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3804726293105433304559172242144450579138194202013213365955163401550405825672613148165774405919157009781920512165159585339624703344287604516646877151179460161674364575142340716171861295252865955725359892380634440899842273156194887060201286610800768 (-4972928707339277435935493/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_12 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3805023436498597949606885572111700071643132545220809244776034941759656035266674901638526923916127133439093437190848229261604892537690667171742423566143241788832102330669940115067625051526660150311890722112255693429990535875276905553651465010856193 (-2486658545268543067704447/567406250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_13 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3804302535578837782070138802156598765862849496197947047459761534728821012225110840437437364683146641178302095506291948708805579613667643704584429294047672270063915741376401553008286629410312901418414415700042887352169009625939574473374155374010496 (-9944749746717941590545209/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0730_14 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 3806154576587569406022949951681512308488139685678248109152054194507618655015494621186248858828459068744677080554672751821201540212514104329811880944959886492977432933759242446121582385058767714546094618345811788363110906674861343423029456445673602 (-4974795529585974953229243/1134812500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0730 : ChartTree 79 9 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band1Box0730_0)
          (.leaf leaf_relativeHlawka330Band1Box0730_1))
        (.leaf leaf_relativeHlawka330Band1Box0730_2))
      (.leaf leaf_relativeHlawka330Band1Box0730_3))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band1Box0730_4)
              (.leaf leaf_relativeHlawka330Band1Box0730_5))
            (.leaf leaf_relativeHlawka330Band1Box0730_6))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0730_7)
            (.leaf leaf_relativeHlawka330Band1Box0730_8)))
        (.leaf leaf_relativeHlawka330Band1Box0730_9))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0730_10)
            (.leaf leaf_relativeHlawka330Band1Box0730_11))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0730_12)
            (.leaf leaf_relativeHlawka330Band1Box0730_13)))
        (.leaf leaf_relativeHlawka330Band1Box0730_14)))

private def supportIndex_relativeHlawka330Band1Box0730 {n : ℕ} (start : ℕ) (h : start+n≤79)
    (j : Fin n) : Fin 79 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0730_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0730.support (supportIndex_relativeHlawka330Band1Box0730 0 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0730_through79 : ∀ j : Fin 15, ((model_relativeHlawka330Band1Box0730.support (supportIndex_relativeHlawka330Band1Box0730 64 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0730 : ∀ j, ((model_relativeHlawka330Band1Box0730.support j).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0730 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0730_through64 a
    rwa [hEq] at hValid
  by_cases ht79 : j.val<79
  · let a : Fin 15 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0730 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0730_through79 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0730_0_valid : leaf_relativeHlawka330Band1Box0730_0.Valid model_relativeHlawka330Band1Box0730 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0730_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_1_valid : leaf_relativeHlawka330Band1Box0730_1.Valid model_relativeHlawka330Band1Box0730 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0730_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_2_valid : leaf_relativeHlawka330Band1Box0730_2.Valid model_relativeHlawka330Band1Box0730 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0730_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_3_valid : leaf_relativeHlawka330Band1Box0730_3.Valid model_relativeHlawka330Band1Box0730 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0730_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_4_valid : leaf_relativeHlawka330Band1Box0730_4.Valid model_relativeHlawka330Band1Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0730_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_5_valid : leaf_relativeHlawka330Band1Box0730_5.Valid model_relativeHlawka330Band1Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0730_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_6_valid : leaf_relativeHlawka330Band1Box0730_6.Valid model_relativeHlawka330Band1Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0730_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_7_valid : leaf_relativeHlawka330Band1Box0730_7.Valid model_relativeHlawka330Band1Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0730_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_8_valid : leaf_relativeHlawka330Band1Box0730_8.Valid model_relativeHlawka330Band1Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0730_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_9_valid : leaf_relativeHlawka330Band1Box0730_9.Valid model_relativeHlawka330Band1Box0730 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0730_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_10_valid : leaf_relativeHlawka330Band1Box0730_10.Valid model_relativeHlawka330Band1Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0730_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_11_valid : leaf_relativeHlawka330Band1Box0730_11.Valid model_relativeHlawka330Band1Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0730_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_12_valid : leaf_relativeHlawka330Band1Box0730_12.Valid model_relativeHlawka330Band1Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0730_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_13_valid : leaf_relativeHlawka330Band1Box0730_13.Valid model_relativeHlawka330Band1Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0730_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0730_14_valid : leaf_relativeHlawka330Band1Box0730_14.Valid model_relativeHlawka330Band1Box0730 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0730) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0730_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0730 : tree_relativeHlawka330Band1Box0730.Valid model_relativeHlawka330Band1Box0730 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0730_0_valid,leaf_relativeHlawka330Band1Box0730_1_valid⟩,leaf_relativeHlawka330Band1Box0730_2_valid⟩,leaf_relativeHlawka330Band1Box0730_3_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0730_4_valid,leaf_relativeHlawka330Band1Box0730_5_valid⟩,leaf_relativeHlawka330Band1Box0730_6_valid⟩,⟨leaf_relativeHlawka330Band1Box0730_7_valid,leaf_relativeHlawka330Band1Box0730_8_valid⟩⟩,leaf_relativeHlawka330Band1Box0730_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0730_10_valid,leaf_relativeHlawka330Band1Box0730_11_valid⟩,⟨leaf_relativeHlawka330Band1Box0730_12_valid,leaf_relativeHlawka330Band1Box0730_13_valid⟩⟩,leaf_relativeHlawka330Band1Box0730_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0730 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(543/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0730.orders model_relativeHlawka330Band1Box0730.signs := by
    simpa only [model_relativeHlawka330Band1Box0730,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0730.orders model_relativeHlawka330Band1Box0730.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0730.orders model_relativeHlawka330Band1Box0730.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0730.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0730_0_valid
    · exact cap_relativeHlawka330Band1Box0730_1_valid
    · exact cap_relativeHlawka330Band1Box0730_2_valid
    · exact cap_relativeHlawka330Band1Box0730_3_valid
    · exact cap_relativeHlawka330Band1Box0730_4_valid
    · exact cap_relativeHlawka330Band1Box0730_5_valid
    · exact cap_relativeHlawka330Band1Box0730_6_valid
    · exact cap_relativeHlawka330Band1Box0730_7_valid
    · exact cap_relativeHlawka330Band1Box0730_8_valid
  have hExtra : model_relativeHlawka330Band1Box0730.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0730.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0730,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0730.signs i (model_relativeHlawka330Band1Box0730.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0730 p (271/80 : ℝ) (543/160:ℚ) (543/383:ℚ) supportGridRelative543d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative543d160n64,support_relativeHlawka330Band1Box0730,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0730 valid_relativeHlawka330Band1Box0730
private def model_relativeHlawka330Band1Box0731 : ChartReplay 64 105 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative543d160n64 (by decide) (543/383:ℚ) 1121342027457539323917277137508465093632123817581528832103802556066041650205516147312746288060802217358828204949336253442435725255813167732347142140883228562652338807082922142204281588517761288884257787659752106990191220799636830556521449861204955662950837482805359108262452507933083599411788785569730128766856414607613074046964750891348160471697427012946571464137276218135737297142610390490985271001178656182900353065562663147283267556379403131894329584437293390126066551630387816540564604787160960397345858099024066930841688141742035939388560359905341651402017192969643125369142347197283417430086976253363369002946088698461380511434910232613091148622393485537756832656692131210433878701972586059089351038284352877009879261218559127440470399046194477090186504963107953120285060875696106232251403835245209843259647374588148756742429453305436012604958721554844955559811830666518550967787318153017687611397145258936351247213919339819774426421078031194530405105998215174061685980160407501036309060092223109483224874136370235429678046938988811873428781335260995168188118229768511532187061446168458392435902771737359430513204255338143201806151432904676845824841487066964514883011326508161550400811448642087246387778354369487973446361778873494347394803869152076306553426046975879959554897566113781984548300221840187380504406308625552360510641393208284463765415218718666898273095916172957201027745089530447848923091924932783214215809579615402848683263541719801081733930556269967944195505608680703135201930464689668461302253492237288874162832750675670696890210485124878400993124078923110069242370635540152585287041045382788898740217363457916986378795913053564878922634897833526767086906551402896786095993060087411874776421447806982873281488324858683601355766768662339111161970565398425992280399365428926154994784010949898831643099242829465726111763286837175619823637412304973884096607720735012121553606585996180448148098207778081182075101771554287781224594610097218965132918304939216004848104728554660017251769653211623911276024164084697692137692379869599037099985421170250836638776557200546305013273356809526173423360079873485048940829532795998411117948182733572174834443930952691845799707275023018407156886740003445424853592676892288287989316800037675949750534135324842394378158126636093911890080897097662489568963899824434766164909256410576027583699139343080783959522645818714627964448103592659648512125672001450394746487931620205229998025769385869847129002723188614216262561149728659819415650916124531809241396671822939346731468759969776583163889992435006137895843378808103925796786169302685864415241544221348972599148598306084101027792177705689344080392406660312259128694908360774335779559059747958671138676488540997523270 j.val
  caps := ![cap_relativeHlawka330Band1Box0730_1,cap_relativeHlawka330Band1Box0730_0,cap_relativeHlawka330Band1Box0730_3,cap_relativeHlawka330Band1Box0730_4,cap_relativeHlawka330Band1Box0730_6,cap_relativeHlawka330Band1Box0730_7,cap_relativeHlawka330Band1Box0730_5,cap_relativeHlawka330Band1Box0730_2,cap_relativeHlawka330Band1Box0730_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0731_0 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3805885147129390999850651740419223160796286461075335795538606317027045995239008756306789474026712314349074060566156225080742223781120291096923824418453022203782484819211075360913275213389051217100438123329811087229107617080659474165907083879039232 (-4974443313088060683530049/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_1 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3805708705216233742859297613957230771165127155642047855439477292028116022468362351601259311991734387962580675074514767774156607552909745725796424882068516912231389486775828454376113788378516448635886677378601872691417113132271162363447232582959362 (-9948425584047435382275433/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_2 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3805863033284650629477948897057613574244346074787079557607194797674096474061612449124134352812320805193096508506719701532149634665194667254356829958946871352990957139051582361529724306401623930941447201485809888193505977930672710053655566945665280 (-2487207233598439311467643/567406250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_3 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3805712351786626232769683419589161082415646053375396903132316315151533319117841581549106531454419759442033174585826465255326635662154826156263440778574888276990879994892368961151543711296945764214374707325750472388736209834141980950419762484920578 (-4974217519159724847586713/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_4 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3792663933137147213783586904266635414704825047698223751481833772693084051392511498558591697956133684522516337236415634976064868312285769951211858550782686684234359589342326001965768936757531477684214796925265633618634181895825332846330692346323074 (-9914325471471718738902873/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_5 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3805787627418310107879538420922787596996982843442129861130038226516881127853397565863136511576539123432214187590802280420280151128996530200253222917960453998949528268866031288605021468359081476648244234842568038345887223877388564928487158645047553 (-621789495553122576839567/141851562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_6 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3805811251985070446697258917447577388504584639209331237933847591778694276606936065139356845701563439803227779721542398278093531054342545166870658717125382030587934630371002709089693579742137713549888412192864806034571826113381295001021831842676993 (-4974346788891151928367963/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_7 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3804764790470010471876131678016114823717849208977803912493971267272882114356642429191323138708079225669328948939753220116712445006530753470616346863840748817643275372888786524376184075429373235962950290304639193477745080516414699938480479153209600 (-1989191604975815001596459/453925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_8 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3804751011643310927209221342958686940941375606720045878487505650182433577551603264144543016570079073422879060416431224536713329624126007930220253187865513217521272432270494387041438180699670894226033148984480383361115049521506934611660916135870722 (-397836881121047217627/90785000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_9 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3804927323321812129327699568278632870351073954181661674677118264005124696723992629718731031339310095845446726195338157310058269861803532750099516733330558765518145574189942073672969528196232484028953444860303724998381500619739086661847737865912576 (-9946382884932167434612137/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_10 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3805012705162870106184609207101205386135102436954854339531564919465865292654694366592778943237368992058990262376495660557615326754780011023386172822199527352918680854686153444045835480258175419546380846662503955668156431180339548912425560094589186 (-9946606140287231188007709/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_11 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3802668950183575555229296643128762943956305611509375564603466937498376954031021032340108882290690246739703859720883243686500713929678777022010591538568642079688610251601762901114376944885667642510797412235070292749903831839822871400840324906766466 (-4970239620812403824685493/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_12 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3805811877111423981018144214692142657292115887629194854805909410717056798060118353019129134471183009997418408576820982101622129319387007965113814039325676693804465937355721774126584744570400791807523768989596194381431725928032373952580239251783942 (-9948695193617032955425433/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_13 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3803517194550846529996469949049964242809424687197691624328176429315743179934667868106502925732030720230201643976350681805218582785066940091325429473632659335253818355103580713795962232617922446458816098398293115835033536169865566401193954946892033 (-4971348355211784930192963/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_14 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3804905730415698811183157056230376528460858057476347863422850562923782783521726910150264007693857973223277542411693584875185730888932054213452055882930978258694245559595365702828084038253691746537975404446466823886429880156112613550138372143235329 (-9946326475151600866697649/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0731_15 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3802041792169846298701791500434681286590659143243602839508399089848039572157320293521757892477102784728523010316258600003337333939228000057021510513797966631249267886921838334255275158873696233754009389038369522310490592876006411278435229607182466 (-4969419926641625438004243/1134812500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0731 : ChartTree 105 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0731_0)
            (.leaf leaf_relativeHlawka330Band1Box0731_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0731_2)
            (.leaf leaf_relativeHlawka330Band1Box0731_3)))
        (.leaf leaf_relativeHlawka330Band1Box0731_4))
      (.split 0 true
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0731_5)
            (.leaf leaf_relativeHlawka330Band1Box0731_6))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0731_7)
              (.leaf leaf_relativeHlawka330Band1Box0731_8))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0731_9)
              (.leaf leaf_relativeHlawka330Band1Box0731_10))))
        (.leaf leaf_relativeHlawka330Band1Box0731_11)))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band1Box0731_12)
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0731_13)
          (.leaf leaf_relativeHlawka330Band1Box0731_14))
        (.leaf leaf_relativeHlawka330Band1Box0731_15)))

private def supportIndex_relativeHlawka330Band1Box0731 {n : ℕ} (start : ℕ) (h : start+n≤105)
    (j : Fin n) : Fin 105 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0731_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0731.support (supportIndex_relativeHlawka330Band1Box0731 0 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0731_through105 : ∀ j : Fin 41, ((model_relativeHlawka330Band1Box0731.support (supportIndex_relativeHlawka330Band1Box0731 64 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0731 : ∀ j, ((model_relativeHlawka330Band1Box0731.support j).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0731 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0731_through64 a
    rwa [hEq] at hValid
  by_cases ht105 : j.val<105
  · let a : Fin 41 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0731 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0731_through105 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0731_0_valid : leaf_relativeHlawka330Band1Box0731_0.Valid model_relativeHlawka330Band1Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0731_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_1_valid : leaf_relativeHlawka330Band1Box0731_1.Valid model_relativeHlawka330Band1Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0731_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_2_valid : leaf_relativeHlawka330Band1Box0731_2.Valid model_relativeHlawka330Band1Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0731_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_3_valid : leaf_relativeHlawka330Band1Box0731_3.Valid model_relativeHlawka330Band1Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0731_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_4_valid : leaf_relativeHlawka330Band1Box0731_4.Valid model_relativeHlawka330Band1Box0731 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0731_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_5_valid : leaf_relativeHlawka330Band1Box0731_5.Valid model_relativeHlawka330Band1Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0731_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_6_valid : leaf_relativeHlawka330Band1Box0731_6.Valid model_relativeHlawka330Band1Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0731_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_7_valid : leaf_relativeHlawka330Band1Box0731_7.Valid model_relativeHlawka330Band1Box0731 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0731_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_8_valid : leaf_relativeHlawka330Band1Box0731_8.Valid model_relativeHlawka330Band1Box0731 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0731_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_9_valid : leaf_relativeHlawka330Band1Box0731_9.Valid model_relativeHlawka330Band1Box0731 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0731_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_10_valid : leaf_relativeHlawka330Band1Box0731_10.Valid model_relativeHlawka330Band1Box0731 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0731_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_11_valid : leaf_relativeHlawka330Band1Box0731_11.Valid model_relativeHlawka330Band1Box0731 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0731_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_12_valid : leaf_relativeHlawka330Band1Box0731_12.Valid model_relativeHlawka330Band1Box0731 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0731_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_13_valid : leaf_relativeHlawka330Band1Box0731_13.Valid model_relativeHlawka330Band1Box0731 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band1Box0731_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_14_valid : leaf_relativeHlawka330Band1Box0731_14.Valid model_relativeHlawka330Band1Box0731 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0731_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0731_15_valid : leaf_relativeHlawka330Band1Box0731_15.Valid model_relativeHlawka330Band1Box0731 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0731) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0731_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0731 : tree_relativeHlawka330Band1Box0731.Valid model_relativeHlawka330Band1Box0731 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0731_0_valid,leaf_relativeHlawka330Band1Box0731_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0731_2_valid,leaf_relativeHlawka330Band1Box0731_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0731_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0731_5_valid,leaf_relativeHlawka330Band1Box0731_6_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0731_7_valid,leaf_relativeHlawka330Band1Box0731_8_valid⟩,⟨leaf_relativeHlawka330Band1Box0731_9_valid,leaf_relativeHlawka330Band1Box0731_10_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0731_11_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0731_12_valid,⟨⟨leaf_relativeHlawka330Band1Box0731_13_valid,leaf_relativeHlawka330Band1Box0731_14_valid⟩,leaf_relativeHlawka330Band1Box0731_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0731 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(543/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0731.orders model_relativeHlawka330Band1Box0731.signs := by
    simpa only [model_relativeHlawka330Band1Box0731,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0731.orders model_relativeHlawka330Band1Box0731.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0731.orders model_relativeHlawka330Band1Box0731.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0731.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0730_1_valid
    · exact cap_relativeHlawka330Band1Box0730_0_valid
    · exact cap_relativeHlawka330Band1Box0730_3_valid
    · exact cap_relativeHlawka330Band1Box0730_4_valid
    · exact cap_relativeHlawka330Band1Box0730_6_valid
    · exact cap_relativeHlawka330Band1Box0730_7_valid
    · exact cap_relativeHlawka330Band1Box0730_5_valid
    · exact cap_relativeHlawka330Band1Box0730_2_valid
    · exact cap_relativeHlawka330Band1Box0730_8_valid
  have hExtra : model_relativeHlawka330Band1Box0731.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0731.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0731,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0731.signs i (model_relativeHlawka330Band1Box0731.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0731 p (271/80 : ℝ) (543/160:ℚ) (543/383:ℚ) supportGridRelative543d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative543d160n64,support_relativeHlawka330Band1Box0731,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0731 valid_relativeHlawka330Band1Box0731
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (271/80 : ℝ)≤p) (hb : p≤(543/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0730 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0731 p ha hb X h he ht

#print axioms solution
