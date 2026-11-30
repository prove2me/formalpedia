-- Prove2me | solution 1 for Hlawka330.b1r70
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:06:40.990508+00:00
-- url     : https://prove2.me/submissions/8e35747e-2ce8-4867-a3f8-88817a892ec2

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
private def cap_relativeHlawka330Band1Box0700_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0700_0_valid : cap_relativeHlawka330Band1Box0700_0.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0700_0) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0700_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0700_1_valid : cap_relativeHlawka330Band1Box0700_1.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0700_1) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0700_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(205997/100000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0700_2_valid : cap_relativeHlawka330Band1Box0700_2.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0700_2) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0700_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(1074099/100000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0700_3_valid : cap_relativeHlawka330Band1Box0700_3.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0700_3) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0700_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(205997/100000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0700_4_valid : cap_relativeHlawka330Band1Box0700_4.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0700_4) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0700_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(20587/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0700_5_valid : cap_relativeHlawka330Band1Box0700_5.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0700_5) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0700_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(20587/10000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0700_6_valid : cap_relativeHlawka330Band1Box0700_6.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0700_6) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0700_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(311143441597/312500000000:ℚ),(242791/12500000:ℚ),(242791/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0700_7_valid : cap_relativeHlawka330Band1Box0700_7.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0700_7) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0700_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(1074099/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0700_8_valid : cap_relativeHlawka330Band1Box0700_8.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0700_8) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0700 : ChartReplay 64 64 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative543d160n64 (by decide) (543/383:ℚ) 2014824977657552698097751453938922286996762525895940282882559490794419733937188847793088427379517412123919265215725282228752730252052012266402788170612886898268288456877830216512490562350171975206937074363172898496823022681384650273953213062371341381906090712955845666284822622720168381372888632073814315384266891358235276285625190655129430653570065880242630206895580561959152487630925670805641886705955298754379265482061765119739074773210896322888641035109336014954470573142606628810019062656961891936579018096494124938847591298723031386973848838915123243640223275411039186708018108751326252432681227941305454238295853835996310259043566897069494118248181093967208071884170496346264780763775380131511286081323150927235354295202491250028263709586266973712433718688701352084949356891305282564929906811798724614556185124597145723501762065256515792628660258279965487737065089005611534267934860788419866634238156631764030491836017161174085894921101657223180220613154874602987005087042651705840530109118959917832076355293437323622873160719645644141434020479398180979671591191034686709377085496446393993075765371540182666772080375877138266829165904497084867332759586931475296914443928084072248172391654890938939256735733133498578879456626322251505858929134567718640029536776189836216591191839576133352267843837791430202667798466578387408573956877631584948047682001274042276901909797024979373451517105101593181442152038692579844772573461009822570452537358472925307645306330316827720473240211404069747722264482873570059228877704262291882062258255610023865920105946131104651355933453877453538880741850373750693001321760578616530745496803292568924533066287450391837379 j.val
  caps := ![cap_relativeHlawka330Band1Box0700_0,cap_relativeHlawka330Band1Box0700_1,cap_relativeHlawka330Band1Box0700_2,cap_relativeHlawka330Band1Box0700_3,cap_relativeHlawka330Band1Box0700_4,cap_relativeHlawka330Band1Box0700_5,cap_relativeHlawka330Band1Box0700_6,cap_relativeHlawka330Band1Box0700_7,cap_relativeHlawka330Band1Box0700_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0700_0 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3805421589891649568174780049020290945798828768877111932055990073100450905931220424976377745966557274506137996032428859555393968794273156632502269041828365923974006216948943392841401478318418731370606128761014278951345354827838528831744396551307520 (-124345935100464961504779/28370312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0700_1 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3803521049496690538663078011254749776321899207477263532667653107055646611246928238835918388402541742243288188359012750708108714783570381552122240031622587400377031849600144169121107861381357748051907347584986701972096454633043084631946573704380672 (-9942706878948225069712933/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0700_2 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3805952009602239935664569500703329552671145449041464897745022148645372827837487723055197766680257793539712366912307202834248672626777374603349666430414566673310670600718079478085204741329269261942261884389771135736096945702644672763255812190421250 (-310908172265265266189391/70925781250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0700_3 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3805173597057994664175077876553146395478393658365340793841656953537420364491371498328857919673787553973825585139957669199638136587737291857342509009551012728009722150008098662324195863858681145431920230841948714423707109494352523590972983243227394 (-9947026603903081234037933/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0700_4 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3806251158609120939910687504963296353358910465905540489719551570269232230990736110059560680960443681588302821626357455190495380177295268326816646670774978381312722877570958125741411314768824985312153179701341183661656702077077588414035162218414338 (-1243730430919408871647137/283703125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0700_5 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3806204977399786666210548474377230484055156222119514278546903975255777615800023602467053736774699976001456569852828424611788887434095867140766018292044267753691570291680552277691027749987027542926700253084234787154480967767196233474969859436654720 (-4974861422189562449930463/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0700_6 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3805831542544614149707933018058496265082119453101342440258217718974045003865371099544057596205182717426631189048205252347723327109671190823385499783954038525249432358031814428611029465475753639705324554963961433936950236187624723003969928414675204 (-9948746464658326142472579/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0700_7 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3804095748990623899549087705967251520332674902734529764633837764884248798234812111312159090037645431078469868960604378536447467386876732006879195152758761389079927819099805148853717796945931778052750599137644572426945116348021713241245699002847360 (-9944209119098892339968979/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0700_8 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3806027493609374467619837559971404926018150677147134400215134014454630434033870170389815405090238350234047891354272176165682634089844373628677734782962595659488701068600410432425222083116459774582462366370484427492880175421337973224119604285849857 (-310914340133603572558583/70925781250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0700_9 : ReplayLeaf 64 9 := (decodeReplayLeaf 16 3805228842599448634754525617573041569360733104506860819415132906784545834453620745702641227142923850953418229441805080736777395582837578159449776684304344092108362158477767855838808088397110809849565997955863367322279256790255667120512329947537538 (-9947171251691322525010493/2269625000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0700 : ChartTree 64 9 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band1Box0700_0)
      (.leaf leaf_relativeHlawka330Band1Box0700_1))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0700_2)
            (.leaf leaf_relativeHlawka330Band1Box0700_3))
          (.leaf leaf_relativeHlawka330Band1Box0700_4))
        (.leaf leaf_relativeHlawka330Band1Box0700_5))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0700_6)
            (.leaf leaf_relativeHlawka330Band1Box0700_7))
          (.leaf leaf_relativeHlawka330Band1Box0700_8))
        (.leaf leaf_relativeHlawka330Band1Box0700_9)))

private theorem support_relativeHlawka330Band1Box0700 : ∀ j, ((model_relativeHlawka330Band1Box0700.support j).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0700_0_valid : leaf_relativeHlawka330Band1Box0700_0.Valid model_relativeHlawka330Band1Box0700 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0700) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0700_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0700_1_valid : leaf_relativeHlawka330Band1Box0700_1.Valid model_relativeHlawka330Band1Box0700 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0700) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0700_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0700_2_valid : leaf_relativeHlawka330Band1Box0700_2.Valid model_relativeHlawka330Band1Box0700 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0700) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band1Box0700_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0700_3_valid : leaf_relativeHlawka330Band1Box0700_3.Valid model_relativeHlawka330Band1Box0700 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0700) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0700_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0700_4_valid : leaf_relativeHlawka330Band1Box0700_4.Valid model_relativeHlawka330Band1Box0700 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0700) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0700_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0700_5_valid : leaf_relativeHlawka330Band1Box0700_5.Valid model_relativeHlawka330Band1Box0700 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0700) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0700_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0700_6_valid : leaf_relativeHlawka330Band1Box0700_6.Valid model_relativeHlawka330Band1Box0700 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0700) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0700_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0700_7_valid : leaf_relativeHlawka330Band1Box0700_7.Valid model_relativeHlawka330Band1Box0700 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0700) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0700_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0700_8_valid : leaf_relativeHlawka330Band1Box0700_8.Valid model_relativeHlawka330Band1Box0700 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0700) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0700_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0700_9_valid : leaf_relativeHlawka330Band1Box0700_9.Valid model_relativeHlawka330Band1Box0700 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0700) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0700_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0700 : tree_relativeHlawka330Band1Box0700.Valid model_relativeHlawka330Band1Box0700 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0700_0_valid,leaf_relativeHlawka330Band1Box0700_1_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0700_2_valid,leaf_relativeHlawka330Band1Box0700_3_valid⟩,leaf_relativeHlawka330Band1Box0700_4_valid⟩,leaf_relativeHlawka330Band1Box0700_5_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0700_6_valid,leaf_relativeHlawka330Band1Box0700_7_valid⟩,leaf_relativeHlawka330Band1Box0700_8_valid⟩,leaf_relativeHlawka330Band1Box0700_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0700 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(543/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0700.orders model_relativeHlawka330Band1Box0700.signs := by
    simpa only [model_relativeHlawka330Band1Box0700,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0700.orders model_relativeHlawka330Band1Box0700.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0700.orders model_relativeHlawka330Band1Box0700.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0700.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0700_0_valid
    · exact cap_relativeHlawka330Band1Box0700_1_valid
    · exact cap_relativeHlawka330Band1Box0700_2_valid
    · exact cap_relativeHlawka330Band1Box0700_3_valid
    · exact cap_relativeHlawka330Band1Box0700_4_valid
    · exact cap_relativeHlawka330Band1Box0700_5_valid
    · exact cap_relativeHlawka330Band1Box0700_6_valid
    · exact cap_relativeHlawka330Band1Box0700_7_valid
    · exact cap_relativeHlawka330Band1Box0700_8_valid
  have hExtra : model_relativeHlawka330Band1Box0700.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0700.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0700,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0700.signs i (model_relativeHlawka330Band1Box0700.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0700 p (271/80 : ℝ) (543/160:ℚ) (543/383:ℚ) supportGridRelative543d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative543d160n64,support_relativeHlawka330Band1Box0700,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0700 valid_relativeHlawka330Band1Box0700
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (271/80 : ℝ)≤p) (hb : p≤(543/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0700 p ha hb X h he ht

#print axioms solution
