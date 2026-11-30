-- Prove2me | solution 1 for Hlawka320.b1r56p46
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:41:15.071287+00:00
-- url     : https://prove2.me/submissions/d60962a7-e594-4352-94d5-b36861961b9d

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

def gridExponentsRelative263d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225320702592, 10225320702595), (10452161957323, 10452161957326), (10680510753026, 10680510753029),
  (10910354383062, 10910354383065), (11141680433807, 11141680433810), (11374476773726, 11374476773729), (11608731543014, 11608731543017),
  (11844433143758, 11844433143761), (12081570230582, 12081570230585), (12320131701754, 12320131701757), (12560106690722, 12560106690725),
  (12801484558055, 12801484558058), (13044254883758, 13044254883761), (13288407459948, 13288407459951), (13533932283864, 13533932283867),
  (13780819551194, 13780819551197), (14029059649698, 14029059649701), (14278643153115, 14278643153118), (14529560815335, 14529560815338),
  (14781803564819, 14781803564822), (15035362499259, 15035362499262), (15290228880461, 15290228880464), (15546394129446, 15546394129449),
  (15803849821742, 15803849821745), (16062587682873, 16062587682876), (16322599584034, 16322599584037), (16583877537926, 16583877537929),
  (16846413694764, 16846413694767), (17110200338438, 17110200338441), (17375229882816, 17375229882819), (17641494868198, 17641494868201),
  (17908987957891, 17908987957894), (18177701934919, 18177701934922), (18447629698855, 18447629698858), (18718764262764, 18718764262767),
  (18991098750260, 18991098750263), (19264626392662, 19264626392665), (19539340526261, 19539340526264), (19815234589673, 19815234589676),
  (20092302121286, 20092302121289), (20370536756800, 20370536756803), (20649932226844, 20649932226847), (20930482354677, 20930482354680),
  (21212181053964, 21212181053967), (21495022326626, 21495022326629), (21779000260762, 21779000260765), (22064109028636, 22064109028639),
  (22350342884729, 22350342884732), (22637696163856, 22637696163859), (22926163279337, 22926163279340), (23215738721234, 23215738721237),
  (23506417054631, 23506417054634), (23798192917979, 23798192917982), (24091061021483, 24091061021486), (24385016145539, 24385016145542),
  (24680053139223, 24680053139226), (24976166918820, 24976166918823), (25273352466397, 25273352466400), (25571604828420, 25571604828423),
  (25870919114407, 25870919114410), (26171290495627, 26171290495630), (26472714203828, 26472714203831), (26775185530006, 26775185530009),
  (27078699823207, 27078699823210)
]

def supportGridRelative263d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative263d80n64[i.val]!⟩

theorem supportGridValidRelative263d80n64 : supportGridRelative263d80n64.Valid (263/183:ℚ) (263/183:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (131/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2357128302609/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1628625513187/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12357128302609/10000000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12357128302609/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(131/40:ℚ)) ⟨12357128302609, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3496438453949/2500000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3496438453949/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(131/40:ℚ)) ⟨3496438453949, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (131/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(202642597/170300000:ℚ),(191270949/85150000:ℚ),(71317/100000:ℚ),(2357128302609/10000000000000:ℚ),(1628625513187/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560460_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560460_0_valid : cap_relativeHlawka320Band1BoxCap560460_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560460_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560460_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560460_1_valid : cap_relativeHlawka320Band1BoxCap560460_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560460_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560460_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(2328131/100000000:ℚ),(648841/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560460_2_valid : cap_relativeHlawka320Band1BoxCap560460_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560460_2) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560460_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(2328131/100000000:ℚ),(53801/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560460_3_valid : cap_relativeHlawka320Band1BoxCap560460_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560460_3) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560460_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4974284350339/5000000000000:ℚ),(58159/2500000:ℚ),(58159/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560460_4_valid : cap_relativeHlawka320Band1BoxCap560460_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560460_4) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560460 : ChartReplay 64 78 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative263d80n64 (by decide) (263/183:ℚ) 547138012216498521018621524688167932408071197256737130969795347901947146451231890219196622410094923826984216641010434514926029827624541059618402196592348202234555610945653085901144900097692595838969123863112305156015281966119617817364998456947559030361939496077288422042246647203841967939648427455584660877513834994077787810831662042936308469620120718471199646531461788031371352447357087708672287351785073560230481692017182529091854377344534868932131889518075935785748168828382028849460373781452747381939953834148734734160063949135337030551620821882456995917828197030971629021250311500008657628119762749931681164080314546234616281427300635602890257621237010098334826832137812234911298383721907932512403524150807488575164627463765927908058859319245970802770691785158762095272231764924737861393816057412011823356041158200542883404377681431208173621262666064148872114196629053345294682368868242306777465387520866409734468670692710453566268423021776870266623904757369895315461999141522610399637260063632619223873685064255351197200445714966082001516765067445571626176372471613164295798279419762536568575516615138340497679189245270725500197957540463205308950805362390888615499815827374092292490328056023464884092679315835804925021974116325287431222667388898891729071239922021558364484039672255085200896029430470208135405399394866117167540846000381923051587503107166642732248716039170167622943430356883984464399996058278361544158470536196683243153059188227702987394716352076528078008924315475074287382702528891115062767308682084267658636363055258544299800608546849504681954959752369975330966857444702541687682319005356738811017329357652115876997952992921148083086392439959840147778401521907088762098094428055207588401886077493815224950518560925522576272205732122996134412502050285083079980173546574408664571567940947054868465852977595629690594681106888957861545982269033196863042279188005342267842943057156352122889806940233117561639747825938975482945678901125365324514062002867575194114831800883902211808639875781873321642947 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560460_0,cap_relativeHlawka320Band1BoxCap560460_1,cap_relativeHlawka320Band1BoxCap560460_2,cap_relativeHlawka320Band1BoxCap560460_3,cap_relativeHlawka320Band1BoxCap560460_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560460_0 : ReplayLeaf 78 5 := (decodeReplayLeaf 16 3582740304602380960415635040326297695430560273839121656943306161593974856928414075109704232481015069870648769893671409665479267831668223285865125244096131804768294860504613379957298797750865948240051901189843186710446919749647026176058476628504832 (-3513700092438634541829561/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560460_1 : ReplayLeaf 78 5 := (decodeReplayLeaf 16 3593544597785087422607043058119115006840322895616208652624202255774061837042179378344626778052648723157266661510872222826769670585512068407963887082332583851081064929967122994426877912131865300647119811793023497724080547908800824380129551818912000 (-3524296142969274745689129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560460_2 : ReplayLeaf 78 5 := (decodeReplayLeaf 16 3592203050584441077430658904614826917871329052271161121413233707794532632603254902114315911033841717059147216723018766293598247157245342879539967528582834100156972001764891601769390343126763746327972393680781590991818693707357718712352110964191361 (-880745122418044638683079/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560460_3 : ReplayLeaf 78 5 := (decodeReplayLeaf 16 3593337238164383579179346121100796479675564374708485336894251602303724115125577280018986925108644138093407818358955775748343434357033364047747013514976408384954603952093240913128248179472107309125197947324079167861468887201833309992420658863894786 (-3524092921721290309885071/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560460_4 : ReplayLeaf 78 5 := (decodeReplayLeaf 16 3593252767965923904214272033234134858873926569227099604608724544578549481850209014498785051410428957558581246230481067930144409022869319545002156879223848006870606576662792784747554413820253875731904926049822778210479370409305159804276115937882241 (-3524009980815776451173973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560460_5 : ReplayLeaf 78 5 := (decodeReplayLeaf 16 3592091986469043334306836258479048877486688815296441286516125454226166422589134484724825304200631959811989832851231591584590348411034358427891343575674429013444866274518532980179014924940945803543284821645905263126086312005441372281293666121380097 (-3522871555005089028143187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560460_6 : ReplayLeaf 78 5 := (decodeReplayLeaf 16 3593847158939979440134469779429119929538747038159872555872357020731019376063908352608464173328373054697178232952234589448691995020033145526431287051737877099202900523287382792401768130027174432740832873584057880882075366564548462087631599406117121 (-704918578187611524073983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560460_7 : ReplayLeaf 78 5 := (decodeReplayLeaf 16 3593574708037761127767374135560467562316299753252526764497978272775303331394796504154041054879629451455861693409770860470388924719904686891273534453467465227291863517870970625078416046824097518546521981457585351615723899314856580043852264147480834 (-1762162824857147424803757/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560460_8 : ReplayLeaf 78 5 := (decodeReplayLeaf 16 3592499985602155082485844685252534506510908250331410843755707056747935278777894459003121697609868275270963058046846680167593212685184896610300491251826965471370576144419972826485734625316483885707143243788730966050005329806397585911984110363701506 (-1761635842279136986253757/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560460_9 : ReplayLeaf 78 5 := (decodeReplayLeaf 16 3593926732315341033516729854820413894953846932241989524495668039287444461508354371227548916277904334552846645213374266581778697210286286459389027172848478033934906605873252393264727595473249695382817017018506004937664964233427963204363508876275970 (-352467091478066351172267/85150000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560460 : ChartTree 78 5 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560460_0)
      (.leaf leaf_relativeHlawka320Band1BoxCap560460_1))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band1BoxCap560460_2)
        (.leaf leaf_relativeHlawka320Band1BoxCap560460_3))
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560460_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560460_5))
          (.leaf leaf_relativeHlawka320Band1BoxCap560460_6))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560460_7)
            (.leaf leaf_relativeHlawka320Band1BoxCap560460_8))
          (.leaf leaf_relativeHlawka320Band1BoxCap560460_9))))

private def supportIndex_relativeHlawka320Band1BoxCap560460 {n : ℕ} (start : ℕ) (h : start+n≤78)
    (j : Fin n) : Fin 78 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560460_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560460.support (supportIndex_relativeHlawka320Band1BoxCap560460 0 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560460_through78 : ∀ j : Fin 14, ((model_relativeHlawka320Band1BoxCap560460.support (supportIndex_relativeHlawka320Band1BoxCap560460 64 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560460 : ∀ j, ((model_relativeHlawka320Band1BoxCap560460.support j).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560460 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560460_through64 a
    rwa [hEq] at hValid
  by_cases ht78 : j.val<78
  · let a : Fin 14 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560460 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560460_through78 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560460_0_valid : leaf_relativeHlawka320Band1BoxCap560460_0.Valid model_relativeHlawka320Band1BoxCap560460 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560460) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560460_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560460_1_valid : leaf_relativeHlawka320Band1BoxCap560460_1.Valid model_relativeHlawka320Band1BoxCap560460 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560460) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560460_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560460_2_valid : leaf_relativeHlawka320Band1BoxCap560460_2.Valid model_relativeHlawka320Band1BoxCap560460 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560460) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560460_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560460_3_valid : leaf_relativeHlawka320Band1BoxCap560460_3.Valid model_relativeHlawka320Band1BoxCap560460 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560460) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560460_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560460_4_valid : leaf_relativeHlawka320Band1BoxCap560460_4.Valid model_relativeHlawka320Band1BoxCap560460 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560460_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560460_5_valid : leaf_relativeHlawka320Band1BoxCap560460_5.Valid model_relativeHlawka320Band1BoxCap560460 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560460_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560460_6_valid : leaf_relativeHlawka320Band1BoxCap560460_6.Valid model_relativeHlawka320Band1BoxCap560460 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560460) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560460_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560460_7_valid : leaf_relativeHlawka320Band1BoxCap560460_7.Valid model_relativeHlawka320Band1BoxCap560460 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560460_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560460_8_valid : leaf_relativeHlawka320Band1BoxCap560460_8.Valid model_relativeHlawka320Band1BoxCap560460 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560460_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560460_9_valid : leaf_relativeHlawka320Band1BoxCap560460_9.Valid model_relativeHlawka320Band1BoxCap560460 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560460) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560460_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560460 : tree_relativeHlawka320Band1BoxCap560460.Valid model_relativeHlawka320Band1BoxCap560460 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka320Band1BoxCap560460_0_valid,leaf_relativeHlawka320Band1BoxCap560460_1_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560460_2_valid,leaf_relativeHlawka320Band1BoxCap560460_3_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560460_4_valid,leaf_relativeHlawka320Band1BoxCap560460_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560460_6_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560460_7_valid,leaf_relativeHlawka320Band1BoxCap560460_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560460_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560460 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560460.orders model_relativeHlawka320Band1BoxCap560460.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560460,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560460.orders model_relativeHlawka320Band1BoxCap560460.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560460.orders model_relativeHlawka320Band1BoxCap560460.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560460.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560460_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560460_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560460_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560460_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560460_4_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560460.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560460.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560460,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560460.signs i (model_relativeHlawka320Band1BoxCap560460.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560460 p (131/40 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridRelative263d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative263d80n64,support_relativeHlawka320Band1BoxCap560460,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560460 valid_relativeHlawka320Band1BoxCap560460
private def cap_relativeHlawka320Band1BoxCap560461_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560461_1_valid : cap_relativeHlawka320Band1BoxCap560461_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560461_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560461_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(53801/20000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560461_2_valid : cap_relativeHlawka320Band1BoxCap560461_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560461_2) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560461_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560461_4_valid : cap_relativeHlawka320Band1BoxCap560461_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560461_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560461_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(648841/50000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560461_7_valid : cap_relativeHlawka320Band1BoxCap560461_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560461_7) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560461 : ChartReplay 64 52 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative263d80n64 (by decide) (263/183:ℚ) 91390678246231635206506049344813376175288543220715776809678446754988202962015403150986833031423878407273027512171471557866326539847123710063518468787149848032568155568173628365511339412313783232299180336026826283462202116293230097613528035697818273023832065598477735901689197220053259641332115626940150006529739894760545479084155364131489767564507292240153722533755947008809199493821568783794141967770707660036431577040416220575484817557975458146116604415603342476601370591677885087752045473531893011728730609688546900921881247483839690053188836662006519725981815243447142369005377636734247280820769818695258551004658186466343218116838702686601332760351536467636387326716458961408599879630061150420288370862500089721463049248183269838828822772292308127185790459858237684756626831936410423567019189089948997909588977648408012991389422589438815296201890547810402505956352251917644001863499884987768237101459510309313175673151260442264059433958870590729239857521422098013960345789200660924105193789063387712077315419178211273763660511904525610318110054135132351205150027427752721133054680478858000125458179791558267331693643088240817494143829902670651920686158277726076384366430065606230611610295759109972824334186198391826578092532733608430389279544909038621654472308155277154141241869415339467488782583216895402708267765446159107207126570857024232 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560460_1,cap_relativeHlawka320Band1BoxCap560461_1,cap_relativeHlawka320Band1BoxCap560461_2,cap_relativeHlawka320Band1BoxCap560460_2,cap_relativeHlawka320Band1BoxCap560461_4,cap_relativeHlawka320Band1BoxCap560460_3,cap_relativeHlawka320Band1BoxCap560460_4,cap_relativeHlawka320Band1BoxCap560461_7,cap_relativeHlawka320Band1BoxCap560460_0]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560461_0 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3593256310348591050657108603196194692233055504467776839899853643561124970871653638976239241543986187722350398365313613276528651299928561280302520928217027736205051836680107340622919741639413168181820327216739322844767683671419006333420967482323200 (-3524013396183247758579561/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560461_1 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3590304151146158980338051035309849871330669372133844341853455995734095764796489133971941755749048944406316498899918052027040060715345894184600835014266084389347412822581594088690446211529367439330125756155450151795499327466917381209109342211240192 (-1760559086972788882715393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560461_2 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3584798845683081627913304306086084569425478611711676549685874178687911153497554878321857239640418523030239720323868580900714310666422770885028870339299753897406390546249589378516501455301240272424764087954812919366193267106208132064196524127035520 (-1757859446948643043293187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560461_3 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3593084114085248478226330733502534755424885521722462196948876242984083745260307466781602456123774441933209991364590139995475228439666506010817895375608521633992507214539374747002606045648362214811248253207956780585612602619146750160894677211640068 (-3523844587908424534123973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560461_4 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3593858307026609865585678877629486321639276107143186619777275732154062531133522846556286935403540956202332125017130863989904807716595801203606260115589149494247461133350949735072221337644884858541180494024809283402339979154980408865980519056896260 (-88115095173659248991679/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560461_5 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3591862955801433250902231637958670653587543692088894862425884817915638960677904729165743930437542391179206332035815934665564808718590314912235570095972228784927345983441540753108996486307156970769263548031285722165362439871108147102039216327315586 (-1761323498550734297822971/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560461_6 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3593605130853610954969943526262996587157093133219354869595880492514269507426911941421159078229390449250330882808521429842876203627383055042272256835211494915290358828853321042918953961015636381249192886771212431192188813032993562850095040972943624 (-1762177771470054168843187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560461_7 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3590665291849720704731908686695521114882895657142373564444601915045409125452113630591797885865112347529431517091385754664779374261373702630407682188281986414403885313886581740901843624878702744995301012643313499648337185569583166664004727913279744 (-704294472611757279433983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560461_8 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3592656006721112156947193597579793753307511068919383386038838737870097468268597635694381296283259473426736763138605791510064042968252278129021749448319998107239841669096969818447712540342889163387842663906908115028256148951344860434851938710548736 (-440428091549540021059591/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560461_9 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3591417214664753416345024150890295209234738427104560912474481095434917434056985570792769532128702567759679681998782401013113524433868046619249641124230526948307300316438123483591515676603955135462687214656394898497341461613786805660782639804285056 (-880552445122812831097971/212875000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560461 : ChartTree 52 9 :=
  .split 1 false
    (.split 2 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560461_0)
          (.leaf leaf_relativeHlawka320Band1BoxCap560461_1))
        (.leaf leaf_relativeHlawka320Band1BoxCap560461_2))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560461_3)
          (.leaf leaf_relativeHlawka320Band1BoxCap560461_4))
        (.leaf leaf_relativeHlawka320Band1BoxCap560461_5)))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560461_6)
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560461_7)
          (.leaf leaf_relativeHlawka320Band1BoxCap560461_8))
        (.leaf leaf_relativeHlawka320Band1BoxCap560461_9)))

private theorem support_relativeHlawka320Band1BoxCap560461 : ∀ j, ((model_relativeHlawka320Band1BoxCap560461.support j).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap560461_0_valid : leaf_relativeHlawka320Band1BoxCap560461_0.Valid model_relativeHlawka320Band1BoxCap560461 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560461) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560461_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560461_1_valid : leaf_relativeHlawka320Band1BoxCap560461_1.Valid model_relativeHlawka320Band1BoxCap560461 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560461) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560461_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560461_2_valid : leaf_relativeHlawka320Band1BoxCap560461_2.Valid model_relativeHlawka320Band1BoxCap560461 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560461) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560461_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560461_3_valid : leaf_relativeHlawka320Band1BoxCap560461_3.Valid model_relativeHlawka320Band1BoxCap560461 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560461) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560461_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560461_4_valid : leaf_relativeHlawka320Band1BoxCap560461_4.Valid model_relativeHlawka320Band1BoxCap560461 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560461) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560461_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560461_5_valid : leaf_relativeHlawka320Band1BoxCap560461_5.Valid model_relativeHlawka320Band1BoxCap560461 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560461) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560461_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560461_6_valid : leaf_relativeHlawka320Band1BoxCap560461_6.Valid model_relativeHlawka320Band1BoxCap560461 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560461) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560461_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560461_7_valid : leaf_relativeHlawka320Band1BoxCap560461_7.Valid model_relativeHlawka320Band1BoxCap560461 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560461) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560461_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560461_8_valid : leaf_relativeHlawka320Band1BoxCap560461_8.Valid model_relativeHlawka320Band1BoxCap560461 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560461) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560461_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560461_9_valid : leaf_relativeHlawka320Band1BoxCap560461_9.Valid model_relativeHlawka320Band1BoxCap560461 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560461) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560461_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560461 : tree_relativeHlawka320Band1BoxCap560461.Valid model_relativeHlawka320Band1BoxCap560461 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560461_0_valid,leaf_relativeHlawka320Band1BoxCap560461_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560461_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560461_3_valid,leaf_relativeHlawka320Band1BoxCap560461_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560461_5_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560461_6_valid,⟨⟨leaf_relativeHlawka320Band1BoxCap560461_7_valid,leaf_relativeHlawka320Band1BoxCap560461_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560461_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560461 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560461.orders model_relativeHlawka320Band1BoxCap560461.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560461,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560461.orders model_relativeHlawka320Band1BoxCap560461.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560461.orders model_relativeHlawka320Band1BoxCap560461.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560461.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560460_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560461_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560461_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560460_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560461_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560460_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560460_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560461_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560460_0_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560461.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560461.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560461,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560461.signs i (model_relativeHlawka320Band1BoxCap560461.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560461 p (131/40 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridRelative263d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative263d80n64,support_relativeHlawka320Band1BoxCap560461,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560461 valid_relativeHlawka320Band1BoxCap560461
private def cap_relativeHlawka320Band1BoxCap560462_3 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(624045517159/625000000000:ℚ),(1490949/100000000:ℚ),(55599/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560462_3_valid : cap_relativeHlawka320Band1BoxCap560462_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560462_3) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1138956289/10000000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(1138956289/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560462_4 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4991031087839/5000000000000:ℚ),(1490831/100000000:ℚ),(482411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560462_4_valid : cap_relativeHlawka320Band1BoxCap560462_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560462_4) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1138956289/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(1138956289/10000000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560462_5 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9953333950243/10000000000000:ℚ),(3165313/100000000:ℚ),(67109/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560462_5_valid : cap_relativeHlawka320Band1BoxCap560462_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560462_5) (p:=(131/40:ℚ)) (caps:=![⟨(41598643229/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560462_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4992364137839/5000000000000:ℚ),(1490949/100000000:ℚ),(53801/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560462_8_valid : cap_relativeHlawka320Band1BoxCap560462_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560462_8) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41598643229/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560462_9 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002907/10000000000000:ℚ),(55641/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560462_9_valid : cap_relativeHlawka320Band1BoxCap560462_9.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560462_9) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1138956289/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1138956289/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560462_10 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499332596761/2500000000000:ℚ),(24139/5000000:ℚ),(26919/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560462_10_valid : cap_relativeHlawka320Band1BoxCap560462_10.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560462_10) (p:=(131/40:ℚ)) (caps:=![⟨(1138956289/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1138956289/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560462 : ChartReplay 64 137 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative263d80n64 (by decide) (263/183:ℚ) 1516090689524402424028530562640271721340271940541710099997942714771943340426930333264192196917231013794610801081285593394007061330362858037239940102730831643146905782152676617725030862171707287057008585798725739792628221829336833374321931915350752795138452345352879842196750555582861641832093680711593782379032404914384402604605222055443015449820168265565806760652682578799967116536780481921519029068820048071203776321763568329891567571069427346851386046099365049754844613393196870624727061335054710516148433785131825444502611643255276884405108123770448438156958661536223319158561361048665767807836234560431778672994449263454714510890440173462927045169120475942325335173097263664318963599355562044588502025543357234349440677803219494391887481507112531706239892661126170884006404009475753945689527816891678762864839646177038708050549592044667073463111176480261029141872343769488615474325076161698467948823602254452442191862921866064183395343696176412656183608321023898394240419018198066566783323708083604721796645911936151045403542718516404799184629971843035819530553161343636261539470479985539943332206789366000966619677583276114551912153380925687231535617533057157239383116549856144226285460124805419897805287212949622480016777930747515580366711613465537910744422785729093548684776634813511216291195785368549581553747899318517416729322339899834104975653188340165390194993189757423456755631709861975235222186879982964153192109950029702226428316868479834896332292188002818983323741626100935203111947048315727055446475101107086268662390164091777610594134388459761852627792136114988256328894594174945737114008383565227582807535538301134579852601548354824272227991545061966169698125521791542493369494587967442185764820907621857975522732366733804119942451188919668891589860176460707988008065534712573926189539429193219957766824361848406613620289839707285613072437775901853204030401116124575703860955222104153868376447662453681902456298569147579647962498552848017230434346303554438091357666937865697054805534399503593893457133704637789180129686879755934069890847655964653476702575698599884272561441997996098650407226439673409964519315814206613221329482116362246022098103370831686278085484520559838090611291206231116460277320464675677756525118974280766375221633567750956203439190145102107622937184238945871353964687489374618496652456393543463161034614498827444935472013001483421628281264700825957512267381838243318731242290436735446116221723247727157175070542719382795635161196915319593043744160011432282522245941211653612702306394759547101554485323934886214232391750564203237017311149060694247388708834892516244720479902491955552203618456190719693642233390810948408616973850824471881143804490500057779482056398999921124701393637477486870266304415886334614409774931861685204883804743088645736437450682637739524030087518749159608646032822791053123435653613061738022926680820716031263146696664692159985144840782499847342581699604297262958809555852465663193955143378444670547413713124572823526902977175577964950380862989079111708684079715438459992670900507016429719772836599905795394740917814414589464710541927639172404396601246936002103920585037894908648239141801933153894990509314662082913525800644282731279083936240695240180524584131044742027656364726800808854900113320195480216613688739796575829580449295044118355953454665971668580318997693382447500580633804267071795763783081758065537695098979694608404870760332014441567168026449662043698329394655455207901795865173279480538702085949319704527486346637085152420970594679347994784370966980025837447753596 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560461_1,cap_relativeHlawka320Band1BoxCap560461_4,cap_relativeHlawka320Band1BoxCap560460_1,cap_relativeHlawka320Band1BoxCap560462_3,cap_relativeHlawka320Band1BoxCap560462_4,cap_relativeHlawka320Band1BoxCap560462_5,cap_relativeHlawka320Band1BoxCap560460_3,cap_relativeHlawka320Band1BoxCap560461_2,cap_relativeHlawka320Band1BoxCap560462_8,cap_relativeHlawka320Band1BoxCap560462_9,cap_relativeHlawka320Band1BoxCap560462_10,cap_relativeHlawka320Band1BoxCap560460_2,cap_relativeHlawka320Band1BoxCap560461_7,cap_relativeHlawka320Band1BoxCap560460_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560462_0 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3593944470275609445156633889852071560652696817311816487876089826662968989534426084261559835657533998439573532904482280309282876447447421214054848627055479361603379564324860635452250267077362637805056476648233066276546769758233095065894497391587457 (-1762344171796143889943187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_1 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3593795117171085255236318261059613457276916542692970567021680567848841230302050694345625396516477960916242126955528403615407183263520056705788661848160715227001284325927443728029213565393494848515528906445500511003072965496096679346719301453099139 (-704908386727799708674983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_2 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3593914776773837761610446429531912096475596192692497629524834247697789115902624293917293971404224368368925312772442654061132927669780008962725997751574758923714816022076251980911463773137283817944049688035550546331459926136439254631477312664334596 (-22029120095333949726201/5321875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_3 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3593096304049132970397009311927014328128134634658933301175451811262555734413201409544904830359906049332097231749627221210576767734558876865833751493356924982561485095798816526023636236859006361787553199520552051331774771794394913623583563419668608 (-704771300018211482756163/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_4 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3588035958314793097631406044937590735219310232997091224165444626642367010913573811405954695217205187056787612549667091217139879677140022993850372665408874381427161252008520703108769719292750327921415206623845590891243717054448714822337788212113670 (-3518893689010164419993187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_5 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3594020891972273915125111241357991973721197647582800565586152202858254916988470470636939396312197368315479442126849241900212763611389771319974643246166173848624547514096414963104284897766940987060798219293555085034029997896420782114255761990598787 (-1762381611702952079918757/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_6 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3593999142784572490753988846358225556123776924940660161519436051660992891318052584823077863800716845712457630280176292673516307045093220394255263971031548100044313486504446250466852527732455292671649586745263517060064932947152913983365533506695428 (-3524741935958130615656181/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_7 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3593987109102275678418181627962853910439692621942999255530440550269715672781865857861305129242648852965029997352825019622637832404774774951886460451509433129143738200318058986533220224586664147593088230614903543889980824199486467986778050236477700 (-8811825348339506611077/2128750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_8 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3592686143020717318279231291986775915977087973380252463789796686297621992472355268323055209026038658864869735000661558263054982240353919775887863154867736436735513963242959592537531036768714059262316344806898862575186076727232598004362884135219464 (-880863555335316656359407/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_9 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3594019824048087054808731817548936925555036405704894577918468130826177354861685681791195122358350225805650423338608554437337434473642524228805765461757605284714242775786835333722137735429546331118383226695596224205925509524806251914502272403800192 (-1762381095270586952859207/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_10 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3589141937068053180106282256404626899646669316517685757300342325209334382338419451561782719087148766605501329385632055969999823035603014910080642855773660760185075662690917121593527557686912324070826744254188172377324423383552287556813882116501766 (-1759989178177291213471179/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_11 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3593377116016324046051664612269576652985838605420379521897261362819358153881906053014098940358673941170501748784608283361698741457113770744234496463280247125252433494746110678827237839194209328775102522151635237856509141154075873336119414171070721 (-3524131885557865896489129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_12 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3592129546144090965252774713439174237292666797419773446876867469984153567600095431289350857033089049100389877876635885228873036571323567392322296483926128343328067236572751824620804046572444281999514114480188389171949264983957885656934704548106369 (-3522908368953834168639129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_13 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3592830651396004677932955604513826021058925850451067838310820142972495083712998581302144490034786238319882586239897044600534746256437152380108721484439610709143229773055964559340300448957184824106529987049113704062482488899791201056689106000244998 (-3523595959951821308573973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_14 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3593593383687559071759873346264178254776932624598986863439327594126414646260030765455576074202155394171166810309951652757987834452372951889048078907464584108541477070413909699429596746041557921113965581515595296955053229567352778542569183788101894 (-3524344009154535564204759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_15 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3591941565440333315381060138896954270392234779560053208915061940822769306442035969326839845470386467763162387539026068253239381385399787849923341659644948529968727025530698770560878837495483546837315853013175312360967118038988744624716579133419777 (-3522724038838567389339129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_16 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3591475820260354893342387576245849326699458745516544298165469498518340634066287810099704009612378436770598741378777873812430550786195096802972089773431672308943052437223638063985225242757981466645390501725763514206242331438594709109831240046055553 (-3522267300542288543543187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_17 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3593384930095737718789328614109116187872669210219296054252859827009229041354912439361264761410298169421838028509681209195367054824379467257328140417941662158163728302371037855667237731670869780979368425578558384941759656691108573536894464535339138 (-88103488469044209529179/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_18 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3593899565365912768011869482435449848183814091610470909741450380200593783380730862476749393953580550494221695247822804624237622387444342397329718267159293259360492841633636363714979688269906942271512919027221151702863778906462734660334471865237634 (-3524644295415344566854759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_19 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3593506725546863239142365212114246854716980376579616603753782224725241961049754734878390344392926323139032404661475544824527170430863128888901194979810022356572460672976763070518274990947622939145617807161194130719660015007706066241615740466327820 (-3524259040087957762435071/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_20 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3589596221598224851011472889167223576195235192685037571537627696557564801583519636019386447897915817699646852453224553269768077584855653037329188838881341862115887801754313688585943915765688890494541003003872498209272375620124234711553420140728449 (-704084775065750308723983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_21 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3593653916756082783347440141942081324311072491922527243662698325805379464915085721290174496195627886999937733428941005477715366865697902913318063817308760524337871877407465366904439725101164180919805535567871956932308607456228962074095537669845122 (-440550423761227107028341/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560462_22 : ReplayLeaf 137 14 := (decodeReplayLeaf 16 3591737878436953377206702252971266226578414365461600806257757571436870978541553553990265976039911036392136943791163040646586641618382820619094967993998904042173302258217211426008509790305957366824036156919299917535421847584725224841872222360137996 (-880631070703698368497971/212875000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560462 : ChartTree 137 14 :=
  .split 0 true
    (.split 1 true
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560462_0)
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.split 0 true
                  (.leaf leaf_relativeHlawka320Band1BoxCap560462_1)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560462_2))
                (.leaf leaf_relativeHlawka320Band1BoxCap560462_3))
              (.leaf leaf_relativeHlawka320Band1BoxCap560462_4))
            (.split 2 true
              (.split 0 false
                (.split 1 false
                  (.split 0 true
                    (.leaf leaf_relativeHlawka320Band1BoxCap560462_5)
                    (.split 2 false
                      (.leaf leaf_relativeHlawka320Band1BoxCap560462_6)
                      (.leaf leaf_relativeHlawka320Band1BoxCap560462_7)))
                  (.leaf leaf_relativeHlawka320Band1BoxCap560462_8))
                (.leaf leaf_relativeHlawka320Band1BoxCap560462_9))
              (.leaf leaf_relativeHlawka320Band1BoxCap560462_10))))
        (.leaf leaf_relativeHlawka320Band1BoxCap560462_11))
      (.split 2 true
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560462_12)
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560462_13)
            (.leaf leaf_relativeHlawka320Band1BoxCap560462_14)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560462_15)))
    (.split 1 true
      (.split 2 true
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560462_16)
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560462_17)
            (.leaf leaf_relativeHlawka320Band1BoxCap560462_18)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560462_19))
      (.split 2 true
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560462_20)
          (.leaf leaf_relativeHlawka320Band1BoxCap560462_21))
        (.leaf leaf_relativeHlawka320Band1BoxCap560462_22)))

private def supportIndex_relativeHlawka320Band1BoxCap560462 {n : ℕ} (start : ℕ) (h : start+n≤137)
    (j : Fin n) : Fin 137 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560462_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560462.support (supportIndex_relativeHlawka320Band1BoxCap560462 0 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560462_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560462.support (supportIndex_relativeHlawka320Band1BoxCap560462 64 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560462_through137 : ∀ j : Fin 9, ((model_relativeHlawka320Band1BoxCap560462.support (supportIndex_relativeHlawka320Band1BoxCap560462 128 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560462 : ∀ j, ((model_relativeHlawka320Band1BoxCap560462.support j).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560462 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560462_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560462 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560462_through128 a
    rwa [hEq] at hValid
  by_cases ht137 : j.val<137
  · let a : Fin 9 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560462 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560462_through137 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560462_0_valid : leaf_relativeHlawka320Band1BoxCap560462_0.Valid model_relativeHlawka320Band1BoxCap560462 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560462_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_1_valid : leaf_relativeHlawka320Band1BoxCap560462_1.Valid model_relativeHlawka320Band1BoxCap560462 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560462_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_2_valid : leaf_relativeHlawka320Band1BoxCap560462_2.Valid model_relativeHlawka320Band1BoxCap560462 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560462_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_3_valid : leaf_relativeHlawka320Band1BoxCap560462_3.Valid model_relativeHlawka320Band1BoxCap560462 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560462_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_4_valid : leaf_relativeHlawka320Band1BoxCap560462_4.Valid model_relativeHlawka320Band1BoxCap560462 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560462_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_5_valid : leaf_relativeHlawka320Band1BoxCap560462_5.Valid model_relativeHlawka320Band1BoxCap560462 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560462_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_6_valid : leaf_relativeHlawka320Band1BoxCap560462_6.Valid model_relativeHlawka320Band1BoxCap560462 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560462_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_7_valid : leaf_relativeHlawka320Band1BoxCap560462_7.Valid model_relativeHlawka320Band1BoxCap560462 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560462_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_8_valid : leaf_relativeHlawka320Band1BoxCap560462_8.Valid model_relativeHlawka320Band1BoxCap560462 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560462_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_9_valid : leaf_relativeHlawka320Band1BoxCap560462_9.Valid model_relativeHlawka320Band1BoxCap560462 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560462_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_10_valid : leaf_relativeHlawka320Band1BoxCap560462_10.Valid model_relativeHlawka320Band1BoxCap560462 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560462_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_11_valid : leaf_relativeHlawka320Band1BoxCap560462_11.Valid model_relativeHlawka320Band1BoxCap560462 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560462_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_12_valid : leaf_relativeHlawka320Band1BoxCap560462_12.Valid model_relativeHlawka320Band1BoxCap560462 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560462_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_13_valid : leaf_relativeHlawka320Band1BoxCap560462_13.Valid model_relativeHlawka320Band1BoxCap560462 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560462_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_14_valid : leaf_relativeHlawka320Band1BoxCap560462_14.Valid model_relativeHlawka320Band1BoxCap560462 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560462_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_15_valid : leaf_relativeHlawka320Band1BoxCap560462_15.Valid model_relativeHlawka320Band1BoxCap560462 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560462_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_16_valid : leaf_relativeHlawka320Band1BoxCap560462_16.Valid model_relativeHlawka320Band1BoxCap560462 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560462_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_17_valid : leaf_relativeHlawka320Band1BoxCap560462_17.Valid model_relativeHlawka320Band1BoxCap560462 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560462_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_18_valid : leaf_relativeHlawka320Band1BoxCap560462_18.Valid model_relativeHlawka320Band1BoxCap560462 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560462_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_19_valid : leaf_relativeHlawka320Band1BoxCap560462_19.Valid model_relativeHlawka320Band1BoxCap560462 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560462_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_20_valid : leaf_relativeHlawka320Band1BoxCap560462_20.Valid model_relativeHlawka320Band1BoxCap560462 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560462_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_21_valid : leaf_relativeHlawka320Band1BoxCap560462_21.Valid model_relativeHlawka320Band1BoxCap560462 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560462_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560462_22_valid : leaf_relativeHlawka320Band1BoxCap560462_22.Valid model_relativeHlawka320Band1BoxCap560462 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560462) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560462_22 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560462 : tree_relativeHlawka320Band1BoxCap560462.Valid model_relativeHlawka320Band1BoxCap560462 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560462_0_valid,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560462_1_valid,leaf_relativeHlawka320Band1BoxCap560462_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560462_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560462_4_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560462_5_valid,⟨leaf_relativeHlawka320Band1BoxCap560462_6_valid,leaf_relativeHlawka320Band1BoxCap560462_7_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560462_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560462_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560462_10_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560462_11_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560462_12_valid,⟨leaf_relativeHlawka320Band1BoxCap560462_13_valid,leaf_relativeHlawka320Band1BoxCap560462_14_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560462_15_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560462_16_valid,⟨leaf_relativeHlawka320Band1BoxCap560462_17_valid,leaf_relativeHlawka320Band1BoxCap560462_18_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560462_19_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560462_20_valid,leaf_relativeHlawka320Band1BoxCap560462_21_valid⟩,leaf_relativeHlawka320Band1BoxCap560462_22_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560462 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560462.orders model_relativeHlawka320Band1BoxCap560462.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560462,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560462.orders model_relativeHlawka320Band1BoxCap560462.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560462.orders model_relativeHlawka320Band1BoxCap560462.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560462.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560461_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560461_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560460_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560462_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560462_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560462_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560460_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560461_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560462_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560462_9_valid
    · exact cap_relativeHlawka320Band1BoxCap560462_10_valid
    · exact cap_relativeHlawka320Band1BoxCap560460_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560461_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560460_4_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560462.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560462.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560462,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560462.signs i (model_relativeHlawka320Band1BoxCap560462.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560462 p (131/40 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridRelative263d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative263d80n64,support_relativeHlawka320Band1BoxCap560462,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560462 valid_relativeHlawka320Band1BoxCap560462
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (131/40 : ℝ)≤p) (hb : p≤(263/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560460 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560461 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560462 p ha hb X h he ht

#print axioms solution
