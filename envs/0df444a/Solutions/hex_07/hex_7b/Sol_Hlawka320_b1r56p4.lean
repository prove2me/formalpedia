-- Prove2me | solution 1 for Hlawka320.b1r56p4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:28:59.680889+00:00
-- url     : https://prove2.me/submissions/572c0833-f6bd-4394-a22b-056dce9d4f3b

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

def gridExponentsRelative261d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112849606658, 10112849606661), (10226086532819, 10226086532822), (10339709113090, 10339709113093),
  (10453715701924, 10453715701927), (10568104673226, 10568104673229), (10682874419985, 10682874419988), (10798023353905, 10798023353908),
  (10913549905049, 10913549905052), (11029452521498, 11029452521501), (11145729669010, 11145729669013), (11262379830690, 11262379830693),
  (11379401506678, 11379401506681), (11496793213827, 11496793213830), (11614553485409, 11614553485412), (11732680870811, 11732680870814),
  (11851173935252, 11851173935255), (11970031259497, 11970031259500), (12089251439586, 12089251439589), (12208833086562, 12208833086565),
  (12328774826213, 12328774826216), (12449075298816, 12449075298819), (12569733158887, 12569733158890), (12690747074936, 12690747074939),
  (12812115729235, 12812115729238), (12933837817581, 12933837817584), (13055912049072, 13055912049075), (13178337145883, 13178337145886),
  (13301111843055, 13301111843058), (13424234888279, 13424234888282), (13547705041692, 13547705041695), (13671521075672, 13671521075675),
  (13795681774647, 13795681774650), (13920185934896, 13920185934899), (14045032364362, 14045032364365), (14170219882472, 14170219882475),
  (14295747319948, 14295747319951), (14421613518639, 14421613518642), (14547817331344, 14547817331347), (14674357621642, 14674357621645),
  (14801233263731, 14801233263734), (14928443142262, 14928443142265), (15055986152181, 15055986152184), (15183861198577, 15183861198580),
  (15312067196528, 15312067196531), (15440603070950, 15440603070953), (15569467756455, 15569467756458), (15698660197209, 15698660197212),
  (15828179346785, 15828179346788), (15958024168037, 15958024168040), (16088193632954, 16088193632957), (16218686722540, 16218686722543),
  (16349502426675, 16349502426678), (16480639743996, 16480639743999), (16612097681768, 16612097681771), (16743875255767, 16743875255770),
  (16875971490157, 16875971490160), (17008385417374, 17008385417377), (17141116078016, 17141116078019), (17274162520723, 17274162520726),
  (17407523802075, 17407523802078), (17541198986475, 17541198986478), (17675187146050, 17675187146053), (17809487360547, 17809487360550),
  (17944098717224, 17944098717227), (18079020310758, 18079020310761), (18214251243139, 18214251243142), (18349790623581, 18349790623584),
  (18485637568420, 18485637568423), (18621791201028, 18621791201031), (18758250651715, 18758250651718), (18895015057642, 18895015057645),
  (19032083562735, 19032083562738), (19169455317595, 19169455317598), (19307129479415, 19307129479418), (19445105211894, 19445105211897),
  (19583381685158, 19583381685161), (19721958075679, 19721958075682), (19860833566193, 19860833566196), (20000007345623, 20000007345626),
  (20139478609006, 20139478609009), (20279246557413, 20279246557416), (20419310397878, 20419310397881), (20559669343324, 20559669343327),
  (20700322612491, 20700322612494), (20841269429869, 20841269429872), (20982509025624, 20982509025627), (21124040635533, 21124040635536),
  (21265863500919, 21265863500922), (21407976868581, 21407976868584), (21550379990730, 21550379990733), (21693072124931, 21693072124934),
  (21836052534032, 21836052534035), (21979320486109, 21979320486112), (22122875254403, 22122875254406), (22266716117261, 22266716117264),
  (22410842358074, 22410842358077), (22555253265226, 22555253265229), (22699948132032, 22699948132035), (22844926256684, 22844926256687),
  (22990186942193, 22990186942196), (23135729496342, 23135729496345), (23281553231625, 23281553231628), (23427657465197, 23427657465200),
  (23574041518827, 23574041518830), (23720704718838, 23720704718841), (23867646396066, 23867646396069), (24014865885805, 24014865885808),
  (24162362527759, 24162362527762), (24310135665998, 24310135666001), (24458184648907, 24458184648910), (24606508829138, 24606508829141),
  (24755107563571, 24755107563574), (24903980213262, 24903980213265), (25053126143403, 25053126143406), (25202544723276, 25202544723279),
  (25352235326211, 25352235326214), (25502197329542, 25502197329545), (25652430114568, 25652430114571), (25802933066508, 25802933066511),
  (25953705574465, 25953705574468), (26104747031382, 26104747031385), (26256056834002, 26256056834005), (26407634382834, 26407634382837),
  (26559479082109, 26559479082112), (26711590339747, 26711590339750), (26863967567314, 26863967567317), (27016610179993, 27016610179996),
  (27169517596539, 27169517596542)
]

def supportGridRelative261d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative261d80n128[i.val]!⟩

theorem supportGridValidRelative261d80n128 : supportGridRelative261d80n128.Valid (261/181:ℚ) (261/181:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (13/4 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (475452570611/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (51394582311/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2475452570611/2000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2475452570611/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(13/4:ℚ)) ⟨2475452570611, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14021889487007/10000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14021889487007/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(13/4:ℚ)) ⟨14021889487007, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (13/4 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118099/100000:ℚ),(113283/50000:ℚ),(71317/100000:ℚ),(475452570611/2000000000000:ℚ),(51394582311/312500000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560040_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560040_0_valid : cap_relativeHlawka320Band1BoxCap560040_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560040_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560040_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(35719/12500000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560040_1_valid : cap_relativeHlawka320Band1BoxCap560040_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560040_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560040_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560040_2_valid : cap_relativeHlawka320Band1BoxCap560040_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560040_2) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560040_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560040_3_valid : cap_relativeHlawka320Band1BoxCap560040_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560040_3) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560040_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(155415633119/156250000000:ℚ),(2421617/100000000:ℚ),(2421617/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560040_4_valid : cap_relativeHlawka320Band1BoxCap560040_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560040_4) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560040 : ChartReplay 128 74 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative261d80n128 (by decide) (261/181:ℚ) 15111494384962326190782338856509398903825230126953034643150507329651362740537042981847164345421998881486146617233917482687287139407584387886267139378255251534107574500840221757596553681854409836792033813681895035346802248558530980075429795560954133824254183113620955058075204673961438659605821414341807572584082252844494994656299721597875448453741973519306395792021135722131964686417110598491822657407471951445171868950500185167568122746028569928104106871993600599222447123628109763185703158584606623250091616248137711263551192841264759553122471269715313871939049422449051352578735977400180674379256234013162755055159468422090873263033744793291455865265485513154656662342821742986174953155432234815428365520648423580070605322243589029179599421482640246927521997208027653051891208165706269225679143709157512592695669891092759994933610131272722689457726442507016901011855999680612319336363490241309419950643065819299396137139311755684522467700117879188127281370633878826612834591221999145311848472816170127355208585807759990876165868238948052403638272949536655955427617437838450928863199974423508454523272609349385422239888925255161054873135754975474261539832816873604456503169193314804776520863445572652147274710143755911905557268415798328231904906962609851764563847740041855923303059390059509756661272393525513341274436357610304035066084375019192649813131781348078366396742843668677276563069057094772271868445658180577212510343915469960788092533285175447519952419754843155713242301367746019059854268845140102393460212101330563218972949320240209632942745376864686592771321304666938830869576214484460170039070225839928787282074776437642230545310662038512279455131576859797350627104136596494021638123879403950517845080038781991435598216761671137300021205869559528325365694728882681150105472612677700872146961855932764160760760024490806498299790946288479569116924643942032256708442212401291179454436883279421536145398355 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560040_0,cap_relativeHlawka320Band1BoxCap560040_1,cap_relativeHlawka320Band1BoxCap560040_2,cap_relativeHlawka320Band1BoxCap560040_3,cap_relativeHlawka320Band1BoxCap560040_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560040_0 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 3537716073913310907845856133524908349127422574433132735516014474749732599257418578372296239724401475811708776250408189363749081861138725012686042292337565288702137545894858600500587593522867560382666629795186135912742713367799153296306487861412096 (-814925050681299/200000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560040_1 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 3545717222388001679017273137613338575417918529932147929512594210256333342835703233869456854228283180140715129038043871107446390995242898837971465600738446398628464619878451088982316932529442518034101332441410580733683562881658114704146021159710849 (-2041920354938128329/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560040_2 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 3546697342368840792655239976341673683138297081778873496684687709378685928076840578004051016820809580766255050374193604693981796886566924844967344604837750511254104123853543944448596833954719921123415501419200380358373438136362078591769704105476354 (-2042484851657392083/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560040_3 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 3547229923974736032731259055373095349597029501281356353473797463319704385169298688864989290569727526709323669256996109940045212265078952201889297852464695045721808296004972488960996545969532973669135431552366797971781100533665222661576937066168576 (-102139574044477737/25000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560040_4 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 3546587971303982853371830214708482962304714625002034544325374620856901501913789283012819094096815276652420875665604551529870268866163477419061159141440136408036568564134626233262996309765180574722016277058813041547550795359916661996767197186457857 (-1021210901992465071/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560040_5 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 3545318626197117845766968382725750358478732974219539448114736900907149719649317591585294902585692261222766838938321855493686092626652246074965967846572798296323482161372192608167925089040421305551215627245869081576650333792630803490755737888719105 (-2041690836311158827/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560040_6 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 3547092552458645765986322761248708705046517054833838107878752723853801030604254444898671235183504474124548377264744230657945892905724216931256353691431047600469250239242919742112212140951890798919276600670763845861374227405477901849757938421563649 (-2042712371524937271/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560040_7 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 3546807833451748015677321248563430835720337454008309247341425954629868104814847127959953498781212632184385970174218275604035467698194519751689645849093914872044011548007729214995661566931902374065441014136035427703139361806208779931857109404320002 (-2042548426755136479/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560040_8 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 3545480846485742658201836566844028826907364044166456045151512963474524878005380206089616256390715523514245707289961247774444301855992949289741848484060448724707580692257188965744443939804771947918247844905349654153784164849458564292733760983761154 (-2041784213610478269/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560040_9 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 3547284283920522556719411297083051242279302701837724574815414534855887387784472842420817214858360202768348114915097079280379096659823499162106750481292364779360871528495594081097945566087050709856870384491889851593206006695110509330436573616111874 (-510705701379483087/125000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560040 : ChartTree 74 5 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560040_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band1BoxCap560040_1)
        (.leaf leaf_relativeHlawka320Band1BoxCap560040_2)))
    (.split 1 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560040_3)
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560040_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560040_5))
          (.leaf leaf_relativeHlawka320Band1BoxCap560040_6))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560040_7)
            (.leaf leaf_relativeHlawka320Band1BoxCap560040_8))
          (.leaf leaf_relativeHlawka320Band1BoxCap560040_9))))

private def supportIndex_relativeHlawka320Band1BoxCap560040 {n : ℕ} (start : ℕ) (h : start+n≤74)
    (j : Fin n) : Fin 74 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560040_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560040.support (supportIndex_relativeHlawka320Band1BoxCap560040 0 (by decide) j)).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560040_through74 : ∀ j : Fin 10, ((model_relativeHlawka320Band1BoxCap560040.support (supportIndex_relativeHlawka320Band1BoxCap560040 64 (by decide) j)).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560040 : ∀ j, ((model_relativeHlawka320Band1BoxCap560040.support j).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560040 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560040_through64 a
    rwa [hEq] at hValid
  by_cases ht74 : j.val<74
  · let a : Fin 10 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560040 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560040_through74 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560040_0_valid : leaf_relativeHlawka320Band1BoxCap560040_0.Valid model_relativeHlawka320Band1BoxCap560040 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560040) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560040_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560040_1_valid : leaf_relativeHlawka320Band1BoxCap560040_1.Valid model_relativeHlawka320Band1BoxCap560040 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560040_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560040_2_valid : leaf_relativeHlawka320Band1BoxCap560040_2.Valid model_relativeHlawka320Band1BoxCap560040 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560040) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560040_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560040_3_valid : leaf_relativeHlawka320Band1BoxCap560040_3.Valid model_relativeHlawka320Band1BoxCap560040 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560040) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560040_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560040_4_valid : leaf_relativeHlawka320Band1BoxCap560040_4.Valid model_relativeHlawka320Band1BoxCap560040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560040_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560040_5_valid : leaf_relativeHlawka320Band1BoxCap560040_5.Valid model_relativeHlawka320Band1BoxCap560040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560040_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560040_6_valid : leaf_relativeHlawka320Band1BoxCap560040_6.Valid model_relativeHlawka320Band1BoxCap560040 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560040) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560040_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560040_7_valid : leaf_relativeHlawka320Band1BoxCap560040_7.Valid model_relativeHlawka320Band1BoxCap560040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560040_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560040_8_valid : leaf_relativeHlawka320Band1BoxCap560040_8.Valid model_relativeHlawka320Band1BoxCap560040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560040_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560040_9_valid : leaf_relativeHlawka320Band1BoxCap560040_9.Valid model_relativeHlawka320Band1BoxCap560040 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560040) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560040_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560040 : tree_relativeHlawka320Band1BoxCap560040.Valid model_relativeHlawka320Band1BoxCap560040 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka320Band1BoxCap560040_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560040_1_valid,leaf_relativeHlawka320Band1BoxCap560040_2_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560040_3_valid,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560040_4_valid,leaf_relativeHlawka320Band1BoxCap560040_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560040_6_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560040_7_valid,leaf_relativeHlawka320Band1BoxCap560040_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560040_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560040 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560040.orders model_relativeHlawka320Band1BoxCap560040.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560040,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560040.orders model_relativeHlawka320Band1BoxCap560040.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560040.orders model_relativeHlawka320Band1BoxCap560040.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560040.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560040_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560040_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560040_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560040_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560040_4_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560040.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560040.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560040,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560040.signs i (model_relativeHlawka320Band1BoxCap560040.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560040 p (13/4 : ℝ) (261/80:ℚ) (261/181:ℚ) supportGridRelative261d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative261d80n128,support_relativeHlawka320Band1BoxCap560040,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560040 valid_relativeHlawka320Band1BoxCap560040
private def cap_relativeHlawka320Band1BoxCap560041_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560041_0_valid : cap_relativeHlawka320Band1BoxCap560041_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560041_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560041_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560041_1_valid : cap_relativeHlawka320Band1BoxCap560041_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560041_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560041_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560041_2_valid : cap_relativeHlawka320Band1BoxCap560041_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560041_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560041_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560041_3_valid : cap_relativeHlawka320Band1BoxCap560041_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560041_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560041 : ChartReplay 128 49 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative261d80n128 (by decide) (261/181:ℚ) 183853942048131642130707139095360607104671323324520041234736741519990707437784795999058666527608359739401658722997197631567601727661426401115495815246686123847217735539145414986567812452451016107016800927131888546456814222967953548325664817282365601405036470757473449820857319974423062926721135994684131718131289784293696661445400949120134968636359365183872457272414558411611153430741270341308286474941369844831411709241382694795039504198667462733399125692899894022222269346463187339508628707315041555869131731511557526543358150157109408957280398309337281500050243345611173472533614368529883771939829663101305278996192270770142138117404212415528067610534400617344760383591895421040323734760426918051711143950686844324656101433519696469326617426953196512488432694300693860331635118706451467606070043832857937257398403967482064996516703554701055713126520167041416552551461583148809142128705574729623182267139994320075041664661571717442804151980044362557813657320664873827520326991501331620801615268117924843596292751589369559130100438577171906997093985612141149930629254243137135669459083754255348259037961661747429776503389893626610933542031842104089405315470552301047847817157326155660242562832480589034793001008451442246186719118554277165127123926901809254656390815198 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560041_0,cap_relativeHlawka320Band1BoxCap560041_1,cap_relativeHlawka320Band1BoxCap560041_2,cap_relativeHlawka320Band1BoxCap560041_3,cap_relativeHlawka320Band1BoxCap560040_1,cap_relativeHlawka320Band1BoxCap560040_0,cap_relativeHlawka320Band1BoxCap560040_2,cap_relativeHlawka320Band1BoxCap560040_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560041_0 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3547061374281785837321128539267703689630428817588091337499542502519141292098616221133938460206137394860023792386448525483860270467082651684369081114018534991733187197947380121902331476177448539853840119837716594370566964594890576352679458534293760 (-2042694461989137779/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560041_1 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3544025161631796118438464523088671736226157343572845267566201211209105832437278562777525376701044275313715272043087515310916855635883279959855132337619084688361438238379197039796324576151869315766744866307223199210058775731483335911816067872424192 (-31889779909870053/7812500000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560041_2 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3539046499074258854029011727943935411137621286897805407838793312952333894641588604270569714365900339709757258470826951483257850979725654234171157568035730351000687661999286823174970913279561162690408938692112714256135361501062098220548048246354050 (-509519696539443/125000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560041_3 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3547358882331990883509500805420543663083954701146657442103341698883669145991780438443832484228779897206560409980473541312320051203992191533102611662152514834497918031835613834225748787936941354210048159182543801178466494522425278657461618372477189 (-40857315936735753/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560041_4 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3546795226736961007018442378941667283644146805840902943750307097489930874286691775817323429066181583360911107546953881537422878832500311760858907734769122673602854790871291875815420189512837685428213432923784484421657328568606612794858296320426244 (-2042541166509213121/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560041_5 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3547447389804814549444620634196476908395044447143544897553261610424881778056548781445910076430619526477306149746627093962173625468900424861403884671147360439904969572163258701904599236112083451643090551299382697879917830367019804568051035173781764 (-2042916734211096629/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560041_6 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3543473149015092732822233922316185119251161964807183027852024698626550334628319822215533937809158779532165411758469515711272981370757269270552009453861308238115810459886139558924752290715195959783080830388158236440791402451356899721257610982686848 (-20406280452015489/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560041_7 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3545086548038535332018699662423872671234163456143971223217278621061408235857630491170389675326099359924114240068304996009177708368142384570014571054218582174783871086932348711659939650021829345840234992366607762944155665346654339977493136854450432 (-2041557147694938571/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560041_8 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3546120585167327850848452841218207761232377246808337604802950259192062240603373887751075399591296513513189228579230614186323202619512685545915549528219706718439977855582991197012141083688475763793571306153321377189912671401521109356466535898775808 (-8168610715874823/2000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560041_9 : ReplayLeaf 49 8 := (decodeReplayLeaf 16 3543274567210263701238142218331006676690085788604851413350412034837465018072373343191751424948063543567041394586039593878217515786658212038159416646323805183411777745375008404909031804426542893575840886912659588601556893443139260730898138936524930 (-40810273442824311/10000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560041 : ChartTree 49 8 :=
  .split 2 true
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560041_0)
          (.leaf leaf_relativeHlawka320Band1BoxCap560041_1))
        (.leaf leaf_relativeHlawka320Band1BoxCap560041_2))
      (.leaf leaf_relativeHlawka320Band1BoxCap560041_3))
    (.split 1 false
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560041_4)
          (.leaf leaf_relativeHlawka320Band1BoxCap560041_5))
        (.leaf leaf_relativeHlawka320Band1BoxCap560041_6))
      (.split 0 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560041_7)
          (.leaf leaf_relativeHlawka320Band1BoxCap560041_8))
        (.leaf leaf_relativeHlawka320Band1BoxCap560041_9)))

private theorem support_relativeHlawka320Band1BoxCap560041 : ∀ j, ((model_relativeHlawka320Band1BoxCap560041.support j).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap560041_0_valid : leaf_relativeHlawka320Band1BoxCap560041_0.Valid model_relativeHlawka320Band1BoxCap560041 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560041_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560041_1_valid : leaf_relativeHlawka320Band1BoxCap560041_1.Valid model_relativeHlawka320Band1BoxCap560041 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560041_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560041_2_valid : leaf_relativeHlawka320Band1BoxCap560041_2.Valid model_relativeHlawka320Band1BoxCap560041 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560041_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560041_3_valid : leaf_relativeHlawka320Band1BoxCap560041_3.Valid model_relativeHlawka320Band1BoxCap560041 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560041) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560041_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560041_4_valid : leaf_relativeHlawka320Band1BoxCap560041_4.Valid model_relativeHlawka320Band1BoxCap560041 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560041_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560041_5_valid : leaf_relativeHlawka320Band1BoxCap560041_5.Valid model_relativeHlawka320Band1BoxCap560041 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560041_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560041_6_valid : leaf_relativeHlawka320Band1BoxCap560041_6.Valid model_relativeHlawka320Band1BoxCap560041 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560041_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560041_7_valid : leaf_relativeHlawka320Band1BoxCap560041_7.Valid model_relativeHlawka320Band1BoxCap560041 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560041_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560041_8_valid : leaf_relativeHlawka320Band1BoxCap560041_8.Valid model_relativeHlawka320Band1BoxCap560041 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560041_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560041_9_valid : leaf_relativeHlawka320Band1BoxCap560041_9.Valid model_relativeHlawka320Band1BoxCap560041 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560041_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560041 : tree_relativeHlawka320Band1BoxCap560041.Valid model_relativeHlawka320Band1BoxCap560041 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560041_0_valid,leaf_relativeHlawka320Band1BoxCap560041_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560041_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560041_3_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560041_4_valid,leaf_relativeHlawka320Band1BoxCap560041_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560041_6_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560041_7_valid,leaf_relativeHlawka320Band1BoxCap560041_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560041_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560041 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560041.orders model_relativeHlawka320Band1BoxCap560041.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560041,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560041.orders model_relativeHlawka320Band1BoxCap560041.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560041.orders model_relativeHlawka320Band1BoxCap560041.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560041.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560041_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560041_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560041_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560041_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560040_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560040_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560040_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560040_4_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560041.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560041.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560041,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560041.signs i (model_relativeHlawka320Band1BoxCap560041.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560041 p (13/4 : ℝ) (261/80:ℚ) (261/181:ℚ) supportGridRelative261d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative261d80n128,support_relativeHlawka320Band1BoxCap560041,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560041 valid_relativeHlawka320Band1BoxCap560041
private def cap_relativeHlawka320Band1BoxCap560042_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(998406248033/1000000000000:ℚ),(780377/50000000:ℚ),(12009/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560042_7_valid : cap_relativeHlawka320Band1BoxCap560042_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560042_7) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(610351563/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560042_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4990622831977/5000000000000:ℚ),(780311/50000000:ℚ),(511/100000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560042_8_valid : cap_relativeHlawka320Band1BoxCap560042_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560042_8) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560042_9 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(30047/50000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560042_9_valid : cap_relativeHlawka320Band1BoxCap560042_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560042_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560042_10 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999717926783/1000000000000:ℚ),(511411/100000000:ℚ),(8929/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560042_10_valid : cap_relativeHlawka320Band1BoxCap560042_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560042_10) (p:=(13/4:ℚ)) (caps:=![⟨(610351563/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560042_11 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9951707531957/10000000000000:ℚ),(3286351/100000000:ℚ),(142449/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560042_11_valid : cap_relativeHlawka320Band1BoxCap560042_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560042_11) (p:=(13/4:ℚ)) (caps:=![⟨(4337646283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560042_12 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(156000976221/156250000000:ℚ),(780377/50000000:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560042_12_valid : cap_relativeHlawka320Band1BoxCap560042_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560042_12) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4337646283/1000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560042 : ChartReplay 128 162 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative261d80n128 (by decide) (261/181:ℚ) 242656737817952662612929294950200984644831235322205148365812632680314856948429536537748787712880793710999794137638825216768117298486891393659686835553790542353845909619737445229059428021406882069486483526811589006439286279319406020374855107066898270268446100007614565800417618457699339642442069551005515350938448248846657591439070434898417629951578946624693817736285741028308174608963752001221001365823640265636396466838522825343875530219849444140299264218248918592560762468083271378386409148182193582364721843027496177234206873295927323118459527585394624897730991146968455322031891214732116179710869036503870032128907088572178372095658982801151274948620939557946219818834476873270441302795248231191180034182986260595629250914250046456796758855794950811606679010306881917836465555571520142818090357305258706455049790303207804034259428302067349684203893413870106364391273770447857187455294961092877810744356148502515928905772467434528123200909716055052708631001413578325648568013160044735992378979815624037313578334484408408195779647000611719404068060740772406120952454424386165058602994483561180935635939686777979418639670060898725705660073228234367072144967546700758493489461191874007419880703591487885806173422478464581539493998782558182932730528972301350416694438598603404211511320786404120871910540967028658897231894189116691062511502711468258031554115098596604769288397360264113015904466035345934851902411454709342851595452452280449328278015843260610884612927295708380867822192615104740951746103299087504967328100182657369227416389839148232443836329559640128764584833631880755070859648641099008051756510712100821336298008324893538446468719967061245405831524829780908549167175162471454405644807926495895201678087230774732776701075223477403221934881027257688103585974955772823578083092297877272407464514005012553582513428627900571180182691264598519364272964700872513038496572449540679569069897062516611998255265744577527614840644216702376441584024913160890784833092398621448172422033647834641408481582413475293223344409723926027985544326502642667616949372138183780800270448370737084012065525926017881217518004746333063706392693772036749584196903629295276887010134157977996290755466550688086347437376357782305115005821368446783362597243706793292025342522198252104550778937312179895132367831645938912105215510704829463965961074625268979171208449547228808551430110374958599992725968070119803681372254459715212862900431333062528133972920372524933110787566919087915386087151167573164324007761044401612232475915686562521761128060014701107706541930793813799290685730495969166385508804872168029736840702368634648162996777573686267148115327999558972095028044581472950659224788572914506533381658208067462833197385510675880601429385117651437149821144265482684325236113482508880305856715982085244628105662598181570434639280405292364710658216412310329515079950672519355590859422568929125255664991925570795570608038274713803878462383687488635860136988127919521565044508902568775592869979162096040263411722339901356060613357764490225984067776802457795208724595049811380189345877660214171939210015218952717101523928608834218197954559962440367532327616814585456744964502069443521895854373886800513490103123994517093912853226433422285945637496437584540038212712720325602146964897315943352380989581838818566270747439106094479647314159627588296270362203177552744493621976667772413360544285949713660401959584586486315725024303799154013739855103612522954754154859900701410831190032151482562196135001264126437380166346734915698066117112930939615783050684687599634804828521369228674440546078291211460796355670870849245646400717557235459159014692690269153411576077393867736023078507895865389517258256324400837200099957753058357012726386956900691660940846698097520080786018488081004052702362355294144147976045349725457421245493590077152908666452973460137594308172623707289166687817506550082945949633931337286179677150988580649537817153576388374349194071790059530632018488234159300603950144146428283083585205936686235394728426515993486728148929804462133730874184740215454453373111958500357542517658741924230708172009763786981692425955592671894471470910070211871158940330202541429683205652175866035680679566061874974039 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560040_1,cap_relativeHlawka320Band1BoxCap560041_1,cap_relativeHlawka320Band1BoxCap560040_3,cap_relativeHlawka320Band1BoxCap560041_0,cap_relativeHlawka320Band1BoxCap560040_2,cap_relativeHlawka320Band1BoxCap560041_3,cap_relativeHlawka320Band1BoxCap560040_0,cap_relativeHlawka320Band1BoxCap560042_7,cap_relativeHlawka320Band1BoxCap560042_8,cap_relativeHlawka320Band1BoxCap560042_9,cap_relativeHlawka320Band1BoxCap560042_10,cap_relativeHlawka320Band1BoxCap560042_11,cap_relativeHlawka320Band1BoxCap560042_12,cap_relativeHlawka320Band1BoxCap560040_4,cap_relativeHlawka320Band1BoxCap560041_2]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560042_0 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547192234065031529575552171919049148786236676806231920780532752092684889215649464889425436990952943292295271871897938183113045260156467096338565022065684331364974568255797936527913229210857542933203456170218796710594160112858235003346800677904513 (-510692457851658531/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_1 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547053846718617609997023185266387939439155341247118808295180645645378658036914844842376254520061798077190998659007246302061876558409385829226981902137170470546153665977101024205432547377329063519566181352954484411147236451711483597555905230782593 (-2042690098528009329/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_2 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3529900561918554058233926061006897472719654323341376324029777361365792425604786641117936000653647804429406021952820451698506233630943173039986204489610225465192445977215631615480746727315853992768364029060217951597538386855822726231099981904732289 (-10164059092797849/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_3 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547459267205522734280944159154546114447689610610632930238421961313378815870961549575181793536556269570210622568604498780821783811414382728374951321824236161664691257823544382567083506964264941385302114405352059718899868165168673072167396871897217 (-5107308945428751/1250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_4 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547458329515993570113107818624315163862237009799375048709950730062463103250879810420136406432854821173020782552704112887799857018562472474896435406932066736408614441586466065020812242012379125615756950320514110235144719836045357148368976570712195 (-1021461511984801491/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_5 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547346588180380197214276337965824191181218921608497920591889773540767197726034062387529805685981517273974616327840477825217398831162568990429304122561573379557688800321286434157702950804799941263997483247885330957196150960615754132683896828166408 (-510714677719852467/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_6 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547244536303238866840912350452275500866814345370078231495952341187366655743487876442306113910332347637680239078734038169712347227144803657624673590249453141983688915350173825201330073422335072550732909560766270886067282812187873389828154792837384 (-102139995255094293/25000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_7 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3546682417477160784819789967010525806687762335952577551586293119482472306283296846688955728971802777689979748178620723686988473969443057569249915926135724652780292488951924860678961542740176907064354134587424237871108190462625938473476055246696576 (-255309522231640629/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_8 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3540056234416074816457345975973912178413518924990057403761549562068528440412502687070117405948669000753119474272839192369830295868515018476183789396760812684353371382999395401489326651973557059267491761026913414694185590896479370865748543847760130 (-2038660277451175629/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_9 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547435382169449217065454842019643459586929327635155778939535502789666723871351356018277393459087257773076405613248929774923142947032496671305702671484053699049346871709016641185901376518413077628828343184382722940530393673945424711725989705265283 (-1021454910987397959/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_10 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547348046808536961406717910397743781763355363312028533213054851794854514538678947399132432670426624575475359139977034794381489959799774762817864552620746475413870311970762000417006151219682313031277232521659106237879146549298486252068065167933571 (-4085719057263021/1000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_11 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547323015707482213849370181965619159080200455668715447214059810019817497658555078465561327882007354542246227754985795238674000612103404580231312274443896562057830781786711199408016707826243161914354998586418200703907114683067115802347653344493832 (-1021422563272614399/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_12 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547387820472751567021108632456525672440651148925859028848513324961063756301639418133415963087257223191718208498344676535009063745805115481573486473092671226728536365075940212133196138604064134068427476971760086217565449838565719001920434392498440 (-1021441196848756491/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_13 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547532094425656769445183479305931991004060140586143592036692368549647500711809987382083355640604149876715157295618175738924094944498186064412571459923237330344385098139988138414149262313194857960740959687913416850219692258407417731255496358461704 (-1021482780762780267/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_14 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3546337816575024143859096291843112694671521674742998414008433048446673253637112403690404518304192316349164469307302257972952722217767056471411755324650695868919098895137791794954680767810436547724642818767768989732228139844865197673688443065172236 (-2042277740244526821/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_15 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547523238468988159218322069788713198801596969359836268018249495865148617843705962069809725323287369650187966988423905048067528333049435169514992130991955583403463705362567737416139462557762518599013756738621598866410471120268694717934385520644224 (-8171841728707161/2000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_16 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3541887984865263248701829391259025573812014278538449561313868762166270954337789631198568920651613660463911132511241981277179132884528742759797388466831403077629897637427004861149823311364702536558954510906014870680452176397939788145360653951140098 (-2039715141468407613/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_17 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3546863157133995863463334539090594730719383935858027311734854840838060045068668106102598948914821452890470736838728202981579680799557133885350258706777975839169550607521104825143280457819838335681698397098969875210085521895048832189161242362585218 (-204258028570067103/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_18 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547320254732756101031720324879830439593085903022509732055201063879943667277198798020433920635902097282101781588953225581414711669974037640152281595223177668858418343680125101852654202389769654423446120125877299700386092512739844074302407421911170 (-1021421772640032429/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_19 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3546367379842139128239962933405919402006677629514383300582549885063816732320070356635667601695700662656378748107978752526292148440219653305053931401803868391569171114527661622621589097237073232284459035710648361342738031221978086139993588492370180 (-2042294787001280517/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_20 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3546394989589399823859595827116766345149914234380814261016914247637948608402087121433665638430144487914558162945186328155125665929901790175485448232821873403099939398572572717429127165948261403819244226806367098526160149522874758740424752143499522 (-1021155326896544829/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_21 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3546972085401020793742541088073313476805465618478393274616470386066064424586644780913759428342460293348147591516710354436920792055470826399410789584841167268480254254403482206496388906511511787364789023607928541695661967611830327907353730805367042 (-255330375159759681/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_22 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3547347708198429324752362902804289003435027601592549980492793447690273852335170487621109869244818556946304569102666429375891404558701688977983129456309569953137034608179807179344405439326837038232684187325457028287312004843622966059217414654193794 (-510714826590232137/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560042_23 : ReplayLeaf 162 15 := (decodeReplayLeaf 16 3546880764859607509061670033593898269908445244132104584947604679465551934185427354976595536039497068854989208114489622419168222141068346440222846466646634905451199373452115136849945877308858250256741376538850040842568753728327348275334682998178052 (-255323803338528069/62500000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560042 : ChartTree 162 15 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560042_0)
          (.leaf leaf_relativeHlawka320Band1BoxCap560042_1))
        (.leaf leaf_relativeHlawka320Band1BoxCap560042_2))
      (.leaf leaf_relativeHlawka320Band1BoxCap560042_3))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 0 false
                (.split 0 true
                  (.leaf leaf_relativeHlawka320Band1BoxCap560042_4)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band1BoxCap560042_5)
                    (.leaf leaf_relativeHlawka320Band1BoxCap560042_6)))
                (.leaf leaf_relativeHlawka320Band1BoxCap560042_7))
              (.leaf leaf_relativeHlawka320Band1BoxCap560042_8))
            (.split 2 false
              (.split 0 false
                (.split 1 false
                  (.split 0 true
                    (.split 2 false
                      (.leaf leaf_relativeHlawka320Band1BoxCap560042_9)
                      (.leaf leaf_relativeHlawka320Band1BoxCap560042_10))
                    (.split 2 false
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band1BoxCap560042_11)
                        (.leaf leaf_relativeHlawka320Band1BoxCap560042_12))
                      (.leaf leaf_relativeHlawka320Band1BoxCap560042_13)))
                  (.leaf leaf_relativeHlawka320Band1BoxCap560042_14))
                (.leaf leaf_relativeHlawka320Band1BoxCap560042_15))
              (.leaf leaf_relativeHlawka320Band1BoxCap560042_16)))
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560042_17)
            (.leaf leaf_relativeHlawka320Band1BoxCap560042_18)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560042_19))
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560042_20)
            (.leaf leaf_relativeHlawka320Band1BoxCap560042_21))
          (.leaf leaf_relativeHlawka320Band1BoxCap560042_22))
        (.leaf leaf_relativeHlawka320Band1BoxCap560042_23)))

private def supportIndex_relativeHlawka320Band1BoxCap560042 {n : ℕ} (start : ℕ) (h : start+n≤162)
    (j : Fin n) : Fin 162 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560042_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560042.support (supportIndex_relativeHlawka320Band1BoxCap560042 0 (by decide) j)).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560042_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560042.support (supportIndex_relativeHlawka320Band1BoxCap560042 64 (by decide) j)).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560042_through162 : ∀ j : Fin 34, ((model_relativeHlawka320Band1BoxCap560042.support (supportIndex_relativeHlawka320Band1BoxCap560042 128 (by decide) j)).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560042 : ∀ j, ((model_relativeHlawka320Band1BoxCap560042.support j).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560042 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560042_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560042 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560042_through128 a
    rwa [hEq] at hValid
  by_cases ht162 : j.val<162
  · let a : Fin 34 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560042 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560042_through162 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560042_0_valid : leaf_relativeHlawka320Band1BoxCap560042_0.Valid model_relativeHlawka320Band1BoxCap560042 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560042_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_1_valid : leaf_relativeHlawka320Band1BoxCap560042_1.Valid model_relativeHlawka320Band1BoxCap560042 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560042_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_2_valid : leaf_relativeHlawka320Band1BoxCap560042_2.Valid model_relativeHlawka320Band1BoxCap560042 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560042_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_3_valid : leaf_relativeHlawka320Band1BoxCap560042_3.Valid model_relativeHlawka320Band1BoxCap560042 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560042_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_4_valid : leaf_relativeHlawka320Band1BoxCap560042_4.Valid model_relativeHlawka320Band1BoxCap560042 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560042_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_5_valid : leaf_relativeHlawka320Band1BoxCap560042_5.Valid model_relativeHlawka320Band1BoxCap560042 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560042_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_6_valid : leaf_relativeHlawka320Band1BoxCap560042_6.Valid model_relativeHlawka320Band1BoxCap560042 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560042_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_7_valid : leaf_relativeHlawka320Band1BoxCap560042_7.Valid model_relativeHlawka320Band1BoxCap560042 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560042_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_8_valid : leaf_relativeHlawka320Band1BoxCap560042_8.Valid model_relativeHlawka320Band1BoxCap560042 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560042_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_9_valid : leaf_relativeHlawka320Band1BoxCap560042_9.Valid model_relativeHlawka320Band1BoxCap560042 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560042_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_10_valid : leaf_relativeHlawka320Band1BoxCap560042_10.Valid model_relativeHlawka320Band1BoxCap560042 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560042_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_11_valid : leaf_relativeHlawka320Band1BoxCap560042_11.Valid model_relativeHlawka320Band1BoxCap560042 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560042_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_12_valid : leaf_relativeHlawka320Band1BoxCap560042_12.Valid model_relativeHlawka320Band1BoxCap560042 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560042_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_13_valid : leaf_relativeHlawka320Band1BoxCap560042_13.Valid model_relativeHlawka320Band1BoxCap560042 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560042_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_14_valid : leaf_relativeHlawka320Band1BoxCap560042_14.Valid model_relativeHlawka320Band1BoxCap560042 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560042_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_15_valid : leaf_relativeHlawka320Band1BoxCap560042_15.Valid model_relativeHlawka320Band1BoxCap560042 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560042_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_16_valid : leaf_relativeHlawka320Band1BoxCap560042_16.Valid model_relativeHlawka320Band1BoxCap560042 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560042_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_17_valid : leaf_relativeHlawka320Band1BoxCap560042_17.Valid model_relativeHlawka320Band1BoxCap560042 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560042_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_18_valid : leaf_relativeHlawka320Band1BoxCap560042_18.Valid model_relativeHlawka320Band1BoxCap560042 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560042_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_19_valid : leaf_relativeHlawka320Band1BoxCap560042_19.Valid model_relativeHlawka320Band1BoxCap560042 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560042_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_20_valid : leaf_relativeHlawka320Band1BoxCap560042_20.Valid model_relativeHlawka320Band1BoxCap560042 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560042_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_21_valid : leaf_relativeHlawka320Band1BoxCap560042_21.Valid model_relativeHlawka320Band1BoxCap560042 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560042_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_22_valid : leaf_relativeHlawka320Band1BoxCap560042_22.Valid model_relativeHlawka320Band1BoxCap560042 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560042_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560042_23_valid : leaf_relativeHlawka320Band1BoxCap560042_23.Valid model_relativeHlawka320Band1BoxCap560042 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560042) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560042_23 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560042 : tree_relativeHlawka320Band1BoxCap560042.Valid model_relativeHlawka320Band1BoxCap560042 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560042_0_valid,leaf_relativeHlawka320Band1BoxCap560042_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560042_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560042_3_valid⟩,⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560042_4_valid,⟨leaf_relativeHlawka320Band1BoxCap560042_5_valid,leaf_relativeHlawka320Band1BoxCap560042_6_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560042_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560042_8_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560042_9_valid,leaf_relativeHlawka320Band1BoxCap560042_10_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560042_11_valid,leaf_relativeHlawka320Band1BoxCap560042_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560042_13_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560042_14_valid⟩,leaf_relativeHlawka320Band1BoxCap560042_15_valid⟩,leaf_relativeHlawka320Band1BoxCap560042_16_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560042_17_valid,leaf_relativeHlawka320Band1BoxCap560042_18_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560042_19_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560042_20_valid,leaf_relativeHlawka320Band1BoxCap560042_21_valid⟩,leaf_relativeHlawka320Band1BoxCap560042_22_valid⟩,leaf_relativeHlawka320Band1BoxCap560042_23_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560042 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560042.orders model_relativeHlawka320Band1BoxCap560042.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560042,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560042.orders model_relativeHlawka320Band1BoxCap560042.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560042.orders model_relativeHlawka320Band1BoxCap560042.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560042.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560040_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560041_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560040_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560041_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560040_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560041_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560040_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560042_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560042_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560042_9_valid
    · exact cap_relativeHlawka320Band1BoxCap560042_10_valid
    · exact cap_relativeHlawka320Band1BoxCap560042_11_valid
    · exact cap_relativeHlawka320Band1BoxCap560042_12_valid
    · exact cap_relativeHlawka320Band1BoxCap560040_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560041_2_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560042.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560042.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560042,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560042.signs i (model_relativeHlawka320Band1BoxCap560042.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560042 p (13/4 : ℝ) (261/80:ℚ) (261/181:ℚ) supportGridRelative261d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative261d80n128,support_relativeHlawka320Band1BoxCap560042,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560042 valid_relativeHlawka320Band1BoxCap560042
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(261/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560040 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560041 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560042 p ha hb X h he ht

#print axioms solution
