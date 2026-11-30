-- Prove2me | solution 1 for Hlawka330.b0r78
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:52:40.798135+00:00
-- url     : https://prove2.me/submissions/8256b8a0-31d8-4dc0-881c-2252dce21d79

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

def gridExponentsRelative267d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111733592500, 10111733592503), (10223838349296, 10223838349299), (10336312633989, 10336312633992),
  (10449154829856, 10449154829859), (10562363339461, 10562363339464), (10675936584281, 10675936584284), (10789873004345, 10789873004348),
  (10904171057878, 10904171057881), (11018829220958, 11018829220961), (11133845987178, 11133845987181), (11249219867320, 11249219867323),
  (11364949389037, 11364949389040), (11481033096542, 11481033096545), (11597469550306, 11597469550309), (11714257326763, 11714257326766),
  (11831395018019, 11831395018022), (11948881231580, 11948881231583), (12066714590068, 12066714590071), (12184893730961, 12184893730964),
  (12303417306333, 12303417306336), (12422283982596, 12422283982599), (12541492440254, 12541492440257), (12661041373662, 12661041373665),
  (12780929490788, 12780929490791), (12901155512983, 12901155512986), (13021718174758, 13021718174761), (13142616223558, 13142616223561),
  (13263848419553, 13263848419556), (13385413535426, 13385413535429), (13507310356167, 13507310356170), (13629537678872, 13629537678875),
  (13752094312547, 13752094312550), (13874979077918, 13874979077921), (13998190807244, 13998190807247), (14121728344128, 14121728344131),
  (14245590543344, 14245590543347), (14369776270661, 14369776270664), (14494284402666, 14494284402669), (14619113826603, 14619113826606),
  (14744263440204, 14744263440207), (14869732151529, 14869732151532), (14995518878811, 14995518878814), (15121622550299, 15121622550302),
  (15248042104108, 15248042104111), (15374776488074, 15374776488077), (15501824659604, 15501824659607), (15629185585538, 15629185585541),
  (15756858242010, 15756858242013), (15884841614311, 15884841614314), (16013134696757, 16013134696760), (16141736492556, 16141736492559),
  (16270646013682, 16270646013685), (16399862280751, 16399862280754), (16529384322894, 16529384322897), (16659211177641, 16659211177644),
  (16789341890797, 16789341890800), (16919775516334, 16919775516337), (17050511116271, 17050511116274), (17181547760564, 17181547760567),
  (17312884526999, 17312884527002), (17444520501082, 17444520501085), (17576454775935, 17576454775938), (17708686452193, 17708686452196),
  (17841214637903, 17841214637906), (17974038448424, 17974038448427), (18107157006327, 18107157006330), (18240569441304, 18240569441307),
  (18374274890073, 18374274890076), (18508272496280, 18508272496283), (18642561410418, 18642561410421), (18777140789728, 18777140789731),
  (18912009798121, 18912009798124), (19047167606083, 19047167606086), (19182613390598, 19182613390601), (19318346335063, 19318346335066),
  (19454365629205, 19454365629208), (19590670469002, 19590670469005), (19727260056606, 19727260056609), (19864133600263, 19864133600266),
  (20001290314240, 20001290314243), (20138729418749, 20138729418752), (20276450139874, 20276450139877), (20414451709499, 20414451709502),
  (20552733365236, 20552733365239), (20691294350359, 20691294350362), (20830133913731, 20830133913734), (20969251309741, 20969251309744),
  (21108645798234, 21108645798237), (21248316644448, 21248316644451), (21388263118950, 21388263118953), (21528484497575, 21528484497578),
  (21668980061358, 21668980061361), (21809749096479, 21809749096482), (21950790894202, 21950790894205), (22092104750814, 22092104750817),
  (22233689967567, 22233689967570), (22375545850625, 22375545850628), (22517671711002, 22517671711005), (22660066864511, 22660066864514),
  (22802730631709, 22802730631712), (22945662337840, 22945662337843), (23088861312786, 23088861312789), (23232326891017, 23232326891020),
  (23376058411532, 23376058411535), (23520055217817, 23520055217820), (23664316657790, 23664316657793), (23808842083755, 23808842083758),
  (23953630852354, 23953630852357), (24098682324519, 24098682324522), (24243995865422, 24243995865425), (24389570844437, 24389570844440),
  (24535406635087, 24535406635090), (24681502615004, 24681502615007), (24827858165882, 24827858165885), (24974472673439, 24974472673442),
  (25121345527368, 25121345527371), (25268476121297, 25268476121300), (25415863852753, 25415863852756), (25563508123112, 25563508123115),
  (25711408337566, 25711408337569), (25859563905082, 25859563905085), (26007974238360, 26007974238363), (26156638753797, 26156638753800),
  (26305556871450, 26305556871453), (26454728014996, 26454728014999), (26604151611697, 26604151611700), (26753827092363, 26753827092366),
  (26903753891316, 26903753891319)
]

def supportGridRelative267d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative267d80n128[i.val]!⟩

theorem supportGridValidRelative267d80n128 : supportGridRelative267d80n128.Valid (267/187:ℚ) (267/187:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1067/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2310644380347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (397953953479/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12310644380347/10000000000000 : ℝ) ^ (1067/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12310644380347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1067/320:ℚ)) ⟨12310644380347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13902460194263/10000000000000 : ℝ) ^ (1067/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13902460194263/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1067/320:ℚ)) ⟨13902460194263, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1067/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(129247171/106700000:ℚ),(469611501/213400000:ℚ),(22401/31250:ℚ),(2310644380347/10000000000000:ℚ),(397953953479/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0780_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000271/2000000000000:ℚ),(11589/25000000:ℚ),(46743/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0780_0_valid : cap_relativeHlawka330Band0Box0780_0.Valid (1067/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0780_0) (p:=(1067/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9744494721/10000000000000:ℚ)⟩,⟨(120759817/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120759817/1250000000000:ℚ),(9744494721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0780_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000271/2000000000000:ℚ),(46743/20000000:ℚ),(46743/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0780_1_valid : cap_relativeHlawka330Band0Box0780_1.Valid (1067/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0780_1) (p:=(1067/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9744494721/10000000000000:ℚ)⟩,⟨(9744494721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9744494721/10000000000000:ℚ),(9744494721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0780_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997658008349/10000000000000:ℚ),(16843/4000000:ℚ),(233699/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0780_2_valid : cap_relativeHlawka330Band0Box0780_2.Valid (1067/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0780_2) (p:=(1067/320:ℚ)) (caps:=![⟨(120759817/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(120759817/1250000000000:ℚ),(9744494721/10000000000000:ℚ)⟩,⟨(9744494721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9744494721/10000000000000:ℚ),(9744494721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0780_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976466167573/10000000000000:ℚ),(1058211/50000000:ℚ),(58389/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0780_3_valid : cap_relativeHlawka330Band0Box0780_3.Valid (1067/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0780_3) (p:=(1067/320:ℚ)) (caps:=![⟨(9744494721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9744494721/10000000000000:ℚ),(9744494721/10000000000000:ℚ)⟩,⟨(49144647093/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49144647093/5000000000000:ℚ),(9744494721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0780_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000271/2000000000000:ℚ),(1175069/100000000:ℚ),(46743/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0780_4_valid : cap_relativeHlawka330Band0Box0780_4.Valid (1067/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0780_4) (p:=(1067/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9744494721/10000000000000:ℚ)⟩,⟨(49144647093/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49144647093/5000000000000:ℚ),(9744494721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0780_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976466167573/10000000000000:ℚ),(4587/390625:ℚ),(1058211/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0780_5_valid : cap_relativeHlawka330Band0Box0780_5.Valid (1067/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0780_5) (p:=(1067/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9744494721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(49144647093/5000000000000:ℚ)⟩,⟨(49144647093/5000000000000:ℚ),(9744494721/10000000000000:ℚ)⟩,⟨(49144647093/5000000000000:ℚ),(49144647093/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0780_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1175069/100000000:ℚ),(1175069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0780_6_valid : cap_relativeHlawka330Band0Box0780_6.Valid (1067/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0780_6) (p:=(1067/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(49144647093/5000000000000:ℚ)⟩,⟨(49144647093/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49144647093/5000000000000:ℚ),(49144647093/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0780 : ChartReplay 128 68 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n128 (by decide) (267/187:ℚ) 70440186929272679617457726123721424582805468204851707609474226816162801993818194673791887323731204573102642371214889916413584541638762535899264447275101966595484408990936143097893280073985342300658137868673606280769235328809662086138701052966675597175320857040773734256052816056661895487915617565258455934240120337520599037205705017487857245552010833294301802980735440942949965269075695101953180359324404093999975508662616684489941618744454853352643268807593094227895397196059410947036106131508610341287504355881578538768852416073645350244894321420726430855950119596098107268748679374182986833929232623958771195259042725346045637786396973556668546172500710422216296418615571270462778083814910764377996591668467260968750748231844291694787308627205201955699939553350969816171824216264996732648164251716692203646385147865309807687099887292775741693269219075740269783079839030339381458892891046548497367356125628620658518101928294223501911136580145247070688563626290307099604127191134504523595890349598290337131746296686244614820945354021974719354098613041300425767893491694166845066944991306365884280288627257349872146492008080604121922317647813673214517643949340907784414973972051301629819105913850266597309834581280202199870257652978133540426388044778923297065274138562122779555259552791896114881630792692440983144302635155354332393238057228946925613000804050410408515329969344680892604795588555861360021964730926441489729294597458215553010948427628067112787716346960610902095240156147816166047785981615461794506861888672737475580642621033321315031824628190364180329453331990071700350104770533573482635603775356129443277071198323390840810718250466393991509417019425599460786184598919502729080783326908848610034061534989085227014949163466951812542738619268708840 j.val
  caps := ![cap_relativeHlawka330Band0Box0780_0,cap_relativeHlawka330Band0Box0780_1,cap_relativeHlawka330Band0Box0780_2,cap_relativeHlawka330Band0Box0780_3,cap_relativeHlawka330Band0Box0780_4,cap_relativeHlawka330Band0Box0780_5,cap_relativeHlawka330Band0Box0780_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0780_0 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3705312839878696392616465559939868739730704237275178653472384945195699168517845742896155157725086100976655747455137685381446263456107570664107905184341406528392715399541902819490207860244335448342514347105699121280001423993415650698439245189140609 (-227679541605436476792201/53350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0780_1 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3705252489138692586325360439054704947864024189551880363229027446722812920462344772628982224520231598381590136252792203654182414658286524024825512782163804341264605655661457902237570088315450754934300465334017226585259668991868882343517452611522818 (-227675832426215569632201/53350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0780_2 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3705452269102364630126727497507097696362072118108976888528509344307932582318937270229629285133592620117562505019666694034966553837006036229688534921804466134354525602075490180446341529401949626564963497632499327115269403164015673052123314274078978 (-455376216494551072662201/106700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0780_3 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3700507311274031063356983857636250396056492213567052989001914116607453942691789922239023256001531891060112788983016870451942419247633431417027279056584563071328434073433208450794844767798844494347699183103808085996351386043435893646065772784947457 (-454768514719972157382201/106700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0780_4 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3705371054770326986053760316160425369477513439815954995358081839649417325224161396519299299886209667158444787684818610590544798216450049574703106572390386959763051483766056845406465579018770592096162580127529649153328577223272939466357641506623745 (-2276831215884151639576173/533500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0780_5 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3705497747044551636310433746801664985776966069553202654125768973945820453671115123903081011072021199261756728079446400771836305579174823437145614613073030373865273280604838111569248049372648196303296693858430541065583899755054554871335450109280384 (-2276909031157516752376173/533500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0780_6 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3703570873201968646212100949365237975923627750557513036712219879511440895719672025517408727812604034761073883172134739615625198625259123026260705280088219269836318094892724490721411034245720356386235028574028334656736604223297015059002760956907780 (-71116408313768835178599/16671875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0780_7 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3704431854518683376155290612913592827253801811589828304373317992509806868207338160388490666450807189955404964215981479913750843713484722244150811154335854629140866887947968087394268070118968313041040122418530770571611646157850080435359292198330498 (-227625406491365606322201/53350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0780_8 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3702934572715325112131815065569756878975631400735808912668157437464930003128702309103816982862366108800943780284133176442440568984142085978629635013461564059685789104723078923100420396158977299099815474515195886240709953319680260622491955448754306 (-455066803986521194992201/106700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0780_9 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3701758371435069320901028071688740862550235524810901887420998141159721169508361690827725487666945140620053638392228938157675596549022077042567081106425738842062123105324830297712569077837475651133046651027033435332662410392883541830263301446668418 (-1137305653129891354304163/266750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0780_10 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3703854914988651107658077336411127377321841114507156303715531386296895863080961847385976924265456005682376026157206851869067121905989112503873038329484619673921376768448170238532472531490584507309797101081207343532190057014724752112592173548343558 (-2275899627046607681937831/533500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0780 : ChartTree 68 7 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band0Box0780_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0780_1)
                  (.leaf leaf_relativeHlawka330Band0Box0780_2)))
              (.leaf leaf_relativeHlawka330Band0Box0780_3))
            (.leaf leaf_relativeHlawka330Band0Box0780_4))
          (.leaf leaf_relativeHlawka330Band0Box0780_5))
        (.leaf leaf_relativeHlawka330Band0Box0780_6))
      (.split 2 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0780_7)
          (.leaf leaf_relativeHlawka330Band0Box0780_8))
        (.leaf leaf_relativeHlawka330Band0Box0780_9)))
    (.leaf leaf_relativeHlawka330Band0Box0780_10)

private def supportIndex_relativeHlawka330Band0Box0780 {n : ℕ} (start : ℕ) (h : start+n≤68)
    (j : Fin n) : Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0780_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0780.support (supportIndex_relativeHlawka330Band0Box0780 0 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0780_through68 : ∀ j : Fin 4, ((model_relativeHlawka330Band0Box0780.support (supportIndex_relativeHlawka330Band0Box0780 64 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0780 : ∀ j, ((model_relativeHlawka330Band0Box0780.support j).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0780 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0780_through64 a
    rwa [hEq] at hValid
  by_cases ht68 : j.val<68
  · let a : Fin 4 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0780 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0780_through68 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0780_0_valid : leaf_relativeHlawka330Band0Box0780_0.Valid model_relativeHlawka330Band0Box0780 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0780) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0780_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0780_1_valid : leaf_relativeHlawka330Band0Box0780_1.Valid model_relativeHlawka330Band0Box0780 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0780) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0780_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0780_2_valid : leaf_relativeHlawka330Band0Box0780_2.Valid model_relativeHlawka330Band0Box0780 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0780) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0780_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0780_3_valid : leaf_relativeHlawka330Band0Box0780_3.Valid model_relativeHlawka330Band0Box0780 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0780) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0780_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0780_4_valid : leaf_relativeHlawka330Band0Box0780_4.Valid model_relativeHlawka330Band0Box0780 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0780) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0780_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0780_5_valid : leaf_relativeHlawka330Band0Box0780_5.Valid model_relativeHlawka330Band0Box0780 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0780) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0780_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0780_6_valid : leaf_relativeHlawka330Band0Box0780_6.Valid model_relativeHlawka330Band0Box0780 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0780) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0780_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0780_7_valid : leaf_relativeHlawka330Band0Box0780_7.Valid model_relativeHlawka330Band0Box0780 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0780) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0780_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0780_8_valid : leaf_relativeHlawka330Band0Box0780_8.Valid model_relativeHlawka330Band0Box0780 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0780) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0780_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0780_9_valid : leaf_relativeHlawka330Band0Box0780_9.Valid model_relativeHlawka330Band0Box0780 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0780) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0780_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0780_10_valid : leaf_relativeHlawka330Band0Box0780_10.Valid model_relativeHlawka330Band0Box0780 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0780) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band0Box0780_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0780 : tree_relativeHlawka330Band0Box0780.Valid model_relativeHlawka330Band0Box0780 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0780_0_valid,⟨leaf_relativeHlawka330Band0Box0780_1_valid,leaf_relativeHlawka330Band0Box0780_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0780_3_valid⟩,leaf_relativeHlawka330Band0Box0780_4_valid⟩,leaf_relativeHlawka330Band0Box0780_5_valid⟩,leaf_relativeHlawka330Band0Box0780_6_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0780_7_valid,leaf_relativeHlawka330Band0Box0780_8_valid⟩,leaf_relativeHlawka330Band0Box0780_9_valid⟩⟩,leaf_relativeHlawka330Band0Box0780_10_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0780 (p : ℝ) (hpa : (1067/320 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (129247171/106700000 : ℝ) (469611501/213400000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0780.orders model_relativeHlawka330Band0Box0780.signs := by
    simpa only [model_relativeHlawka330Band0Box0780,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0780.orders model_relativeHlawka330Band0Box0780.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0780.orders model_relativeHlawka330Band0Box0780.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0780.caps j).Valid (1067/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0780_0_valid
    · exact cap_relativeHlawka330Band0Box0780_1_valid
    · exact cap_relativeHlawka330Band0Box0780_2_valid
    · exact cap_relativeHlawka330Band0Box0780_3_valid
    · exact cap_relativeHlawka330Band0Box0780_4_valid
    · exact cap_relativeHlawka330Band0Box0780_5_valid
    · exact cap_relativeHlawka330Band0Box0780_6_valid
  have hExtra : model_relativeHlawka330Band0Box0780.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0780.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0780,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0780.signs i (model_relativeHlawka330Band0Box0780.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0780 p (1067/320 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n128,support_relativeHlawka330Band0Box0780,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0780 valid_relativeHlawka330Band0Box0780
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1067/320 : ℝ)≤p) (hb : p≤(267/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (129247171/106700000 : ℝ) (469611501/213400000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0780 p ha hb X h he ht

#print axioms solution
