-- Prove2me | solution 1 for Hlawka350.advCommonp5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:27:00.825219+00:00
-- url     : https://prove2.me/submissions/437f80f3-f4c4-4abb-9eda-36ef7b83f70c

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerCommonN64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerCommonN64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerCommonN64[i.val]!⟩

theorem supportGridValidAdverse375BLowerCommonN64 : supportGridAdverse375BLowerCommonN64.Valid (15/11:ℚ) (15/11:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

section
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩
private def cap_adv350Common_20_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_20_0_valid : cap_adv350Common_20_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_20_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_20_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_20_1_valid : cap_adv350Common_20_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_20_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_20_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_20_2_valid : cap_adv350Common_20_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_20_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_20_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_20_3_valid : cap_adv350Common_20_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_20_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_20_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_20_4_valid : cap_adv350Common_20_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_20_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_20 : ChartReplay 64 59 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1435124446268452541408584590559180404798678153278932613972253859917331350426623086421400135855867927118948968082760575885073196849935024084096478010972884101257111083956727580871401049671700782409787226535487534570075347487186613667260571898842662299243358719108100266475686365722974554110412465490152098637652863336343905394191313952402223982040614821585502701792920977610594163125656056940215949221137841641822522737659657305996216421358693320451437804544416743572115133185300828660312982333479674025585694439434758012057995581085965590647105604065276807035657160696078914214391646733008926700792523965993077011002188645125178989781578231791864920228959114481339346397523065333889942815231610069839297385931908954385784311089412739959038621555595579620749380434970953417235491053883275851261397214293640119078560687082570741060951853835410107419588242603661343493742351612597018315225700477058516070678851026457358291088542645877441932538477455573414028021935792701681938431599366852517519113808532560617303517117466163253867242150239176530967881553462792955809169584390400427617854686086187648126659606367474485115989672760561725978608461490788058792772616509642597792008046981186448716064248502219801065251627276446008547760434776225791131966853533941285313912004416458744349188327518418552266910095355352976501969510492370148994818526840240297527728651435100562552015479715196706523014151953007502019772271799907705656219304666892549469732345004975984564683548235266123059256671142802865124325207453168969307450478269135823 j.val
  caps := ![cap_adv350Common_20_0,cap_adv350Common_20_1,cap_adv350Common_20_2,cap_adv350Common_20_3,cap_adv350Common_20_4]
  extra := asRow 0 0

private def leaf_adv350Common_20_0 : ReplayLeaf 59 5 := (decodeReplayLeaf 12 4172292395762342321754273696157770938028590234489816029883575453530089449134883799891784247736915492455503823253745833137921880957859339181116328443981375427127746341985106279510671616 (-2237467014624132595911/500000000000000000000:ℚ) true)
private def leaf_adv350Common_20_1 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 729591843791034204637893551950963342336786104212127027690053256283636535199850623564036950569019435487279914459810811359449165182364028923888295517682808072992587523480906249286870245577252475134485780964148634040049943221326535830589261114081536 (-1112873381326873875867/250000000000000000000:ℚ) true)
private def leaf_adv350Common_20_2 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 3383106400668854230175154374221239144704106803827789695456699231534016432564143925154860271116120337601388506311612985015681637090069791632840602082541479845235230396124617456642611794986212188985502406682750052021915829690432291764513762672769 (-2301993736236493148601/500000000000000000000:ℚ) true)
private def leaf_adv350Common_20_3 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 355830255911172871771304098824518403450587613058885025341902889971033963288718917291625842510320708023300302197193518668791802117103304961261112192537269970293940935169662212365264481069216431646734067936600588798081432172602996983982249646067968 (-2300109384618074762241/500000000000000000000:ℚ) true)
private def leaf_adv350Common_20_4 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 105305452151639637619575246387722504025528620927349134136672258861047928599361078293214782287728730324145103782824150293626457724983971502172121133416814007298988674983990440043266632137578240674003395907416857708385073463851048261091032780828802 (-280157323094901048447/62500000000000000000:ℚ) true)
private def leaf_adv350Common_20_5 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 3007827225831245199928835685998344235164870946487693876542383292624177612583855616652585359955168508048421836520104169855400127006264043946475384148191384893165392011772888525919184109944631725353122628377278124894420686156092531593229096709095680 (-143704291997557259043/31250000000000000000:ℚ) true)
private def leaf_adv350Common_20_6 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 1497507370502386018019021855694967238192665505360635898188686209652265782913660426568855120954113109582266428146914252510521227293225411221664770757501538491605567834015606382733123667925482803340760404303979309423925672074316641156764656288956545 (-1140359345397674039001/250000000000000000000:ℚ) true)
private def leaf_adv350Common_20_7 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 359654857080125032271031114687051479513219181796213422597951791549700141579550475912897680307903401578381535200318018638921072956871951645318124981625595544096082013138214731643599053578659725680999233879497059105141032458544399898148091034894595 (-2299662547749920054187/500000000000000000000:ℚ) true)
private def leaf_adv350Common_20_8 : ReplayLeaf 59 5 := (decodeReplayLeaf 11 1416790217360042806244349356395131443514344650520132183787732298588859042536625271449655885119350833823441638718434268742312683232628767213754703408314136769031436337411 (-1122171545754214437861/250000000000000000000:ℚ) true)
private def leaf_adv350Common_20_9 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 2789930813930058104427636014073680713676263644923199969450514555710326622488549805426306858744077564650814873421604403764320684711804758084709915144704155954247417769274417255363635851500319220389568559874236758417077376167365721483937710167130372 (-143512256499447586071/31250000000000000000:ℚ) true)
private def leaf_adv350Common_20_10 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 1345167073653292305845123270337902837636880378039672566548169529772852056211466900444791654517411880171897275759061411915953441386868190649101519798066558893724271998612044671734068609763556626190929238462531189728493814029673229687539070219157764 (-459142503269712614223/100000000000000000000:ℚ) true)
private def leaf_adv350Common_20_11 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 363329766534446295126421519603642895039962665360668037945049625837567105917611744423406083125147404412602713566072643470863843663762976687287729437624234599738530469835525498799599990598263713822849818183524509774474973765986548655134564951290115 (-56150755124027861949/12500000000000000000:ℚ) true)
private def leaf_adv350Common_20_12 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 1411038799372898594168919858206249168301151627767450629074172935867000694374589696432683000102561014678841818686955217949035662418526203224985598307998680545651175574718065803328695852108933093931631951046180178495308034768433913811953942646587651 (-2296752085469414351733/500000000000000000000:ℚ) true)
private def leaf_adv350Common_20_13 : ReplayLeaf 59 5 := (decodeReplayLeaf 16 1307365526800806355935735072337406435671376850093746066765679016746180321745071231441274315680285392270309937149676672000841689501273918399776896179174125128364358751719354962326233821067605713458029287776396943455626967574148443988169360409723140 (-285163771824486825711/62500000000000000000:ℚ) true)
private def leaf_adv350Common_20_14 : ReplayLeaf 59 5 := (decodeReplayLeaf 12 4897201230214668508848262943189079054450464365141943491828714875114317191935895168854639292796267696506508331605374052055566564234228969231685271219903974778106929901209243579004846340 (-2310501438526122598173/500000000000000000000:ℚ) true)

private def tree_adv350Common_20 : ChartTree 59 5 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_20_0)
          (.leaf leaf_adv350Common_20_1))
        (.leaf leaf_adv350Common_20_2))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350Common_20_3)
          (.leaf leaf_adv350Common_20_4))
        (.split 0 true
          (.leaf leaf_adv350Common_20_5)
          (.leaf leaf_adv350Common_20_6))))
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350Common_20_7)
          (.leaf leaf_adv350Common_20_8))
        (.split 1 false
          (.leaf leaf_adv350Common_20_9)
          (.leaf leaf_adv350Common_20_10)))
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350Common_20_11)
          (.leaf leaf_adv350Common_20_12))
        (.split 1 false
          (.leaf leaf_adv350Common_20_13)
          (.leaf leaf_adv350Common_20_14))))

private theorem support_adv350Common_20 : ∀ j, ((model_adv350Common_20.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_20_0_valid : leaf_adv350Common_20_0.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv350Common_20_0 (by decide +kernel)
private theorem leaf_adv350Common_20_1_valid : leaf_adv350Common_20_1.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_20_1 (by decide +kernel)
private theorem leaf_adv350Common_20_2_valid : leaf_adv350Common_20_2.Valid model_adv350Common_20 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350Common_20_2 (by decide +kernel)
private theorem leaf_adv350Common_20_3_valid : leaf_adv350Common_20_3.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_adv350Common_20_3 (by decide +kernel)
private theorem leaf_adv350Common_20_4_valid : leaf_adv350Common_20_4.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_adv350Common_20_4 (by decide +kernel)
private theorem leaf_adv350Common_20_5_valid : leaf_adv350Common_20_5.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_adv350Common_20_5 (by decide +kernel)
private theorem leaf_adv350Common_20_6_valid : leaf_adv350Common_20_6.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv350Common_20_6 (by decide +kernel)
private theorem leaf_adv350Common_20_7_valid : leaf_adv350Common_20_7.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv350Common_20_7 (by decide +kernel)
private theorem leaf_adv350Common_20_8_valid : leaf_adv350Common_20_8.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350Common_20_8 (by decide +kernel)
private theorem leaf_adv350Common_20_9_valid : leaf_adv350Common_20_9.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_adv350Common_20_9 (by decide +kernel)
private theorem leaf_adv350Common_20_10_valid : leaf_adv350Common_20_10.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_adv350Common_20_10 (by decide +kernel)
private theorem leaf_adv350Common_20_11_valid : leaf_adv350Common_20_11.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350Common_20_11 (by decide +kernel)
private theorem leaf_adv350Common_20_12_valid : leaf_adv350Common_20_12.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_adv350Common_20_12 (by decide +kernel)
private theorem leaf_adv350Common_20_13_valid : leaf_adv350Common_20_13.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_adv350Common_20_13 (by decide +kernel)
private theorem leaf_adv350Common_20_14_valid : leaf_adv350Common_20_14.Valid model_adv350Common_20 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true) leaf_adv350Common_20_14 (by decide +kernel)

private theorem valid_adv350Common_20 : tree_adv350Common_20.Valid model_adv350Common_20 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_20_0_valid,leaf_adv350Common_20_1_valid⟩,leaf_adv350Common_20_2_valid⟩,⟨⟨leaf_adv350Common_20_3_valid,leaf_adv350Common_20_4_valid⟩,⟨leaf_adv350Common_20_5_valid,leaf_adv350Common_20_6_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_20_7_valid,leaf_adv350Common_20_8_valid⟩,⟨leaf_adv350Common_20_9_valid,leaf_adv350Common_20_10_valid⟩⟩,⟨⟨leaf_adv350Common_20_11_valid,leaf_adv350Common_20_12_valid⟩,⟨leaf_adv350Common_20_13_valid,leaf_adv350Common_20_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_20 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_20.orders model_adv350Common_20.signs := by
    simpa only [model_adv350Common_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_20.orders model_adv350Common_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_20.orders model_adv350Common_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_20.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_20_0_valid
    · exact cap_adv350Common_20_1_valid
    · exact cap_adv350Common_20_2_valid
    · exact cap_adv350Common_20_3_valid
    · exact cap_adv350Common_20_4_valid
  have hExtra : model_adv350Common_20.extra.eval (chartPoint p X)≤model_adv350Common_20.extra.bound := by
    simp only [model_adv350Common_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_20.signs i (model_adv350Common_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_20 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_20 valid_adv350Common_20
private def model_adv350Common_21 : ChartReplay 64 57 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 205615418058221587659808243516813191556302834615491964002677459774884413968127304944883699207427761314343596497070870775801692287997857579827670335615555968098625126511504541437183032662751134817347480924408149368691971746006169738685038628431011388553632207854420849354154895671447575371054941596713065930301866810824546374662602607972360400918305172940592069185751550302493890002811097238675859566165078033205630689558754737444532956942389039495815489107514575759406264670893190885008222102767323085116187716397543160288638616712111854979660174332615752117906532313254440817887634065655659089416916211576983492626422051274399314509776648396525252948150877619258791522535895944620578101009837801910800134803394440849108783833752370435390498873392642694558543247627029775359797902687938217554684629948366167276902935296987427479313756054663086864656522030494324679548910752768872019463201763797638751912368423268656660837989988790962197125315107766961899067601796969808067310259342193665908981128538910233213922738872280201080850768495231603706158626008075893059222935218175113276497225137235634252385791831266438204227261855651385209552548273595718910195964290206668974055854948840317750166213976803411164535439778988789044806540193610482348566897776769727168108074774750809617659842461429417411434485002794428779540413836578199253788684526348756484607237128010427658891189758104673523041903754926458734841286527247679011020669363396305820125188564087303797967593483094041239 j.val
  caps := ![cap_adv350Common_20_0,cap_adv350Common_20_1,cap_adv350Common_20_2,cap_adv350Common_20_3,cap_adv350Common_20_4]
  extra := asRow 0 0

private def leaf_adv350Common_21_0 : ReplayLeaf 57 5 := (decodeReplayLeaf 12 2266264820000764972137503263921081142861745081328496384388671896962224718957838945648686771102400246508847421438505650502712283356915127707881629971379872833438339204525473794805039360 (-139841693197062779823/31250000000000000000:ℚ) true)
private def leaf_adv350Common_21_1 : ReplayLeaf 57 5 := (decodeReplayLeaf 16 743208580436259482784586642279551825369937381936812900540868704513632672648870334966629851933569373416682909935487087272023132863836476003533146830926125531260963328290365906289153186999396101524372551963881141622070460968115989724857325218529536 (-2224678273193162520603/500000000000000000000:ℚ) true)
private def leaf_adv350Common_21_2 : ReplayLeaf 57 5 := (decodeReplayLeaf 15 548779932628563629346021723773109673973082764237358985602826242341518114533363699099050859622133253430510910675965942447285221563499385992783719718634774559614477183599586268427559693377539006209626360342793524417191640529681506433 (-1150996921345556087829/250000000000000000000:ℚ) true)
private def leaf_adv350Common_21_3 : ReplayLeaf 57 5 := (decodeReplayLeaf 16 895963648620622560927093228319132446091877982160684602316863110973115856527655297364986851011402124003288891926697863024446453014847808093077664441518335227083101637145901163896606022319924935892534868335479204100816227749092894192770554991849728 (-143782645037999611899/31250000000000000000:ℚ) true)
private def leaf_adv350Common_21_4 : ReplayLeaf 57 5 := (decodeReplayLeaf 15 135378267623751785726263140008067702511088540761857540660746788196317815755270464929973413658902263166644675551865688877748738076232540187588800402219266940346117608713919002251825221358550743673200299343504281559640983530368311425 (-2244983050130943276951/500000000000000000000:ℚ) true)
private def leaf_adv350Common_21_5 : ReplayLeaf 57 5 := (decodeReplayLeaf 16 2891667887858133997830570480465454345653891744245874022850395383466957648468241121767948611591758102216237213718126171589045734206460567874538087846858860115470376868982331512213168889393454323496793707684450191756914185671149144383147450628669696 (-2296111683409020728913/500000000000000000000:ℚ) true)
private def leaf_adv350Common_21_6 : ReplayLeaf 57 5 := (decodeReplayLeaf 16 1838192689538849451307917855932754342984366236626516539652624458120688099448202257356615565190508205787561426121447480326587526825841465383217213112973875210716164151341517213300988334494455762364473147156843493181129140309985809087060900536070273 (-2281137019000516621341/500000000000000000000:ℚ) true)
private def leaf_adv350Common_21_7 : ReplayLeaf 57 5 := (decodeReplayLeaf 16 890459984114221756100299208517055009702122017669364794971431952123289958118884350349813918984240696207352355577231157037106888147219260599691003389591395367213688466573422735255503991824493444484805090570949656653894938549649981203441056706097411 (-2300597743455755357967/500000000000000000000:ℚ) true)
private def leaf_adv350Common_21_8 : ReplayLeaf 57 5 := (decodeReplayLeaf 11 296414959844539386618604271051530976033497954796867129720425770749708455165433995695978932358250840710643798487676560592940364232523176564806014814646033405984652755203 (-1125363506923268342127/250000000000000000000:ℚ) true)
private def leaf_adv350Common_21_9 : ReplayLeaf 57 5 := (decodeReplayLeaf 16 3048687854539472025035713913404921577752423215989653900825401612914845064893344345708639398978119293823860867718204949548466201444703466227364537223454538584204722460826505956912945431412480493380144025872741332138507852776333502739869310112596228 (-2296690764616299924321/500000000000000000000:ℚ) true)
private def leaf_adv350Common_21_10 : ReplayLeaf 57 5 := (decodeReplayLeaf 16 1107946000564609675047696318330918941039896898098022846318056813587080955456013648046495175967736193234614047168793554303990556980578728526723522923791660782573463605522610061159311563152349122229251215681415443247088953921961427559092903713276164 (-574583904108064639893/125000000000000000000:ℚ) true)
private def leaf_adv350Common_21_11 : ReplayLeaf 57 5 := (decodeReplayLeaf 16 105521120743453466164184039806345145581784480244475625928157044143215966178948508570444903348798871363501395905272904784763374506576597815586223163301394712914797197780289300888276973946019215819782335509071336594045191204910137953923399119241475 (-1125212496129329193081/250000000000000000000:ℚ) true)
private def leaf_adv350Common_21_12 : ReplayLeaf 57 5 := (decodeReplayLeaf 16 435190749702141971413329557743006928296906188526568784413571743864222052860511254912123791776190148893563242012854025065634971176730144005688081122990821090723606105473440740230577924989494454171725808284080552668625796216653405961436105342288132 (-456652823743615538139/100000000000000000000:ℚ) true)
private def leaf_adv350Common_21_13 : ReplayLeaf 57 5 := (decodeReplayLeaf 16 1348357458090111653460300139563812252779030382374345527351922763583831695926809075491167553715834144939349046251141478339197777746702363944120617306811584779585775789715705731880345629263362473465733478925707014506948574494069487639928078986514561 (-287265192662929497/62500000000000000:ℚ) true)
private def leaf_adv350Common_21_14 : ReplayLeaf 57 5 := (decodeReplayLeaf 12 4822036341904721595707543554918815478618921274953282477691861339843580655596907207993195396513382346556974642133857424961996135487956742582790590067548347833186995894328960770599125252 (-231124655133460544367/50000000000000000000:ℚ) true)

private def tree_adv350Common_21 : ChartTree 57 5 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_21_0)
          (.leaf leaf_adv350Common_21_1))
        (.leaf leaf_adv350Common_21_2))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350Common_21_3)
          (.leaf leaf_adv350Common_21_4))
        (.split 0 true
          (.leaf leaf_adv350Common_21_5)
          (.leaf leaf_adv350Common_21_6))))
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350Common_21_7)
          (.leaf leaf_adv350Common_21_8))
        (.split 1 false
          (.leaf leaf_adv350Common_21_9)
          (.leaf leaf_adv350Common_21_10)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350Common_21_11)
          (.leaf leaf_adv350Common_21_12))
        (.split 0 true
          (.leaf leaf_adv350Common_21_13)
          (.leaf leaf_adv350Common_21_14))))

private theorem support_adv350Common_21 : ∀ j, ((model_adv350Common_21.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_21_0_valid : leaf_adv350Common_21_0.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv350Common_21_0 (by decide +kernel)
private theorem leaf_adv350Common_21_1_valid : leaf_adv350Common_21_1.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_21_1 (by decide +kernel)
private theorem leaf_adv350Common_21_2_valid : leaf_adv350Common_21_2.Valid model_adv350Common_21 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350Common_21_2 (by decide +kernel)
private theorem leaf_adv350Common_21_3_valid : leaf_adv350Common_21_3.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_adv350Common_21_3 (by decide +kernel)
private theorem leaf_adv350Common_21_4_valid : leaf_adv350Common_21_4.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_adv350Common_21_4 (by decide +kernel)
private theorem leaf_adv350Common_21_5_valid : leaf_adv350Common_21_5.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_adv350Common_21_5 (by decide +kernel)
private theorem leaf_adv350Common_21_6_valid : leaf_adv350Common_21_6.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv350Common_21_6 (by decide +kernel)
private theorem leaf_adv350Common_21_7_valid : leaf_adv350Common_21_7.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv350Common_21_7 (by decide +kernel)
private theorem leaf_adv350Common_21_8_valid : leaf_adv350Common_21_8.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350Common_21_8 (by decide +kernel)
private theorem leaf_adv350Common_21_9_valid : leaf_adv350Common_21_9.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_adv350Common_21_9 (by decide +kernel)
private theorem leaf_adv350Common_21_10_valid : leaf_adv350Common_21_10.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_adv350Common_21_10 (by decide +kernel)
private theorem leaf_adv350Common_21_11_valid : leaf_adv350Common_21_11.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true false) leaf_adv350Common_21_11 (by decide +kernel)
private theorem leaf_adv350Common_21_12_valid : leaf_adv350Common_21_12.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true true) leaf_adv350Common_21_12 (by decide +kernel)
private theorem leaf_adv350Common_21_13_valid : leaf_adv350Common_21_13.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false) leaf_adv350Common_21_13 (by decide +kernel)
private theorem leaf_adv350Common_21_14_valid : leaf_adv350Common_21_14.Valid model_adv350Common_21 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_21) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) leaf_adv350Common_21_14 (by decide +kernel)

private theorem valid_adv350Common_21 : tree_adv350Common_21.Valid model_adv350Common_21 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_21_0_valid,leaf_adv350Common_21_1_valid⟩,leaf_adv350Common_21_2_valid⟩,⟨⟨leaf_adv350Common_21_3_valid,leaf_adv350Common_21_4_valid⟩,⟨leaf_adv350Common_21_5_valid,leaf_adv350Common_21_6_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_21_7_valid,leaf_adv350Common_21_8_valid⟩,⟨leaf_adv350Common_21_9_valid,leaf_adv350Common_21_10_valid⟩⟩,⟨⟨leaf_adv350Common_21_11_valid,leaf_adv350Common_21_12_valid⟩,⟨leaf_adv350Common_21_13_valid,leaf_adv350Common_21_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_21 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_21.orders model_adv350Common_21.signs := by
    simpa only [model_adv350Common_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_21.orders model_adv350Common_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_21.orders model_adv350Common_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_21.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_20_0_valid
    · exact cap_adv350Common_20_1_valid
    · exact cap_adv350Common_20_2_valid
    · exact cap_adv350Common_20_3_valid
    · exact cap_adv350Common_20_4_valid
  have hExtra : model_adv350Common_21.extra.eval (chartPoint p X)≤model_adv350Common_21.extra.bound := by
    simp only [model_adv350Common_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_21.signs i (model_adv350Common_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_21 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_21 valid_adv350Common_21
private def cap_adv350Common_22_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_22_2_valid : cap_adv350Common_22_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_22_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_22_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_22_6_valid : cap_adv350Common_22_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_22_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_22 : ChartReplay 64 44 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 70171588604415418250858125577857367595420442516138621899431018307494502970250358356750422326852149267829411414760768832290472793399215998836667252805769308941403939251620592082537375808928183146016322611324980443317212814456907753978813281453954257276687240639445432962919601373646142447974165768461990884706160492923973354296995373040766894345557041201060006113141331924067400993508624058314592854995937733724681773884660128116222152128734184817679139056141526504012630176703875512656692328414320995888031434342534962802077078957600395525834830142478414381662336123730779152392781170607454207856705874037348174021100528781928838976660658228732089939427668994849299023217286531455927545859061661320304824226124242426577612517363793976445894266478385597581479596074135350049315349910047557664017161069388401440759018877280143505582612530806103646379793768499159115301440568036419277855067027289320504939141593610438661803413951854139653489610730539109320621292040391857118062725732485152495371592174015698936646302838289979034816211291017832256709950605742330276087059521753727382794641271721728561527927426484595369704855449206218688106852 j.val
  caps := ![cap_adv350Common_20_2,cap_adv350Common_20_0,cap_adv350Common_22_2,cap_adv350Common_20_1,cap_adv350Common_20_3,cap_adv350Common_20_4,cap_adv350Common_22_6]
  extra := asRow 0 0

private def leaf_adv350Common_22_0 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 481738960299231934599642356487995480561201547722690428282695310615303452797118322331451882979273767041244496075152648951560771310828330736511192374175544464949078737196393614492849754036155998976638484572818565646163367908613423580038526068162816 (-1152741286773889445193/250000000000000000000:ℚ) true)
private def leaf_adv350Common_22_1 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 689747436110536713612021558534145634020303071840334911613498618696449346076978642198501513299170757595016835103899523249384659643200869706964297710028533227992997500438978188156158848434392629897110290868587351304810925150622282467660791131767040 (-1141691000991469737/250000000000000000:ℚ) true)
private def leaf_adv350Common_22_2 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 1065425479060429252039974406400020197259002692470149154397386367009870196545859082193072216125946509321757387360884430385840790702588688409809077683460381845272551291720635593026089941265157247822121419012699226242360450725464470775190305708802308 (-9180386309016903/2000000000000000:ℚ) true)
private def leaf_adv350Common_22_3 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 2375615951132235658169693678125414861507917676676059300753327054439259495484956806746812635781583556771549127073401895801682526364944921433379364726766327965557340622248621593491080038631628715934829055160996740737494312266148024645925730098708741 (-8913872990268033/2000000000000000:ℚ) true)
private def leaf_adv350Common_22_4 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 1949436242246769913845031808479846154597994645699761424920509358800650281765669953921129515140467974193606479451453369115689458568736166728247363165331133020941059995219380427929014430562155583406374479079745009705038651996986286908630778957103365 (-1109130386201135149653/250000000000000000000:ℚ) true)
private def leaf_adv350Common_22_5 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 1086436027881394411869485340546044220064503250891655098575044286208892451731839645658990676291797564077457591439653699338178194461515898962783704584242945045447401934679169360334082481096782214215069378326679957638117353656125953976942264646586624 (-459459067516911624183/100000000000000000000:ℚ) true)
private def leaf_adv350Common_22_6 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 2510699061971997514670108822149298829132778715114423945392203319927394040051096948767932740690361890380691078847247380488381939424958780475857604993899571677388034159203157018844107313072232776503794109442783183979336351425716685969850290970657025 (-2230965220408501100613/500000000000000000000:ℚ) true)
private def leaf_adv350Common_22_7 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 1987930350957678770919500647482777636919449776134743542392803273466537499641839262769849291429405467514577846885371578051023329119240827612322739910475905211845467043079230769473249573533809424893696532421299084905137671574482149065875098203938945 (-2218178722471732425999/500000000000000000000:ℚ) true)
private def leaf_adv350Common_22_8 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 574135995338971297295436707482354366207791796814018916146091177401545409910275329708427620069475930837850288525419899617861916348908290207158578164964125240511464349776635680568953412286144462448739981640269754961462671998222593613179315693498499 (-2278638267648834432819/500000000000000000000:ℚ) true)
private def leaf_adv350Common_22_9 : ReplayLeaf 44 7 := (decodeReplayLeaf 16 1912244115447745090892634069093281421114618226135813526866103443527914119171197568556066710676394215804895951110461847246969275346080011338818441525822103428499976456607830663780307119575849738977770142775665696899301231502340265844972741075239173 (-556203870157078369917/125000000000000000000:ℚ) true)
private def leaf_adv350Common_22_10 : ReplayLeaf 44 7 := (decodeReplayLeaf 12 4410773608928262835949077586974307714179206909483884394610599625411727529785627497300346746713536199933343647657364042255488237674967193293898793860835817657997260765641174091589320965 (-142241631190505716137/31250000000000000000:ℚ) true)

private def tree_adv350Common_22 : ChartTree 44 7 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.leaf leaf_adv350Common_22_0)
        (.leaf leaf_adv350Common_22_1))
      (.split 0 true
        (.leaf leaf_adv350Common_22_2)
        (.split 1 true
          (.leaf leaf_adv350Common_22_3)
          (.leaf leaf_adv350Common_22_4))))
    (.split 0 false
      (.split 1 true
        (.leaf leaf_adv350Common_22_5)
        (.split 0 true
          (.leaf leaf_adv350Common_22_6)
          (.leaf leaf_adv350Common_22_7)))
      (.split 0 true
        (.leaf leaf_adv350Common_22_8)
        (.split 1 true
          (.leaf leaf_adv350Common_22_9)
          (.leaf leaf_adv350Common_22_10))))

private theorem support_adv350Common_22 : ∀ j, ((model_adv350Common_22.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_22_0_valid : leaf_adv350Common_22_0.Valid model_adv350Common_22 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv350Common_22_0 (by decide +kernel)
private theorem leaf_adv350Common_22_1_valid : leaf_adv350Common_22_1.Valid model_adv350Common_22 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_22_1 (by decide +kernel)
private theorem leaf_adv350Common_22_2_valid : leaf_adv350Common_22_2.Valid model_adv350Common_22 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_22_2 (by decide +kernel)
private theorem leaf_adv350Common_22_3_valid : leaf_adv350Common_22_3.Valid model_adv350Common_22 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv350Common_22_3 (by decide +kernel)
private theorem leaf_adv350Common_22_4_valid : leaf_adv350Common_22_4.Valid model_adv350Common_22 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv350Common_22_4 (by decide +kernel)
private theorem leaf_adv350Common_22_5_valid : leaf_adv350Common_22_5.Valid model_adv350Common_22 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv350Common_22_5 (by decide +kernel)
private theorem leaf_adv350Common_22_6_valid : leaf_adv350Common_22_6.Valid model_adv350Common_22 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_adv350Common_22_6 (by decide +kernel)
private theorem leaf_adv350Common_22_7_valid : leaf_adv350Common_22_7.Valid model_adv350Common_22 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_adv350Common_22_7 (by decide +kernel)
private theorem leaf_adv350Common_22_8_valid : leaf_adv350Common_22_8.Valid model_adv350Common_22 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_adv350Common_22_8 (by decide +kernel)
private theorem leaf_adv350Common_22_9_valid : leaf_adv350Common_22_9.Valid model_adv350Common_22 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv350Common_22_9 (by decide +kernel)
private theorem leaf_adv350Common_22_10_valid : leaf_adv350Common_22_10.Valid model_adv350Common_22 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_22) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv350Common_22_10 (by decide +kernel)

private theorem valid_adv350Common_22 : tree_adv350Common_22.Valid model_adv350Common_22 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_22_0_valid,leaf_adv350Common_22_1_valid⟩,⟨leaf_adv350Common_22_2_valid,⟨leaf_adv350Common_22_3_valid,leaf_adv350Common_22_4_valid⟩⟩⟩,⟨⟨leaf_adv350Common_22_5_valid,⟨leaf_adv350Common_22_6_valid,leaf_adv350Common_22_7_valid⟩⟩,⟨leaf_adv350Common_22_8_valid,⟨leaf_adv350Common_22_9_valid,leaf_adv350Common_22_10_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_22 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_22.orders model_adv350Common_22.signs := by
    simpa only [model_adv350Common_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_22.orders model_adv350Common_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_22.orders model_adv350Common_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_22.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_20_2_valid
    · exact cap_adv350Common_20_0_valid
    · exact cap_adv350Common_22_2_valid
    · exact cap_adv350Common_20_1_valid
    · exact cap_adv350Common_20_3_valid
    · exact cap_adv350Common_20_4_valid
    · exact cap_adv350Common_22_6_valid
  have hExtra : model_adv350Common_22.extra.eval (chartPoint p X)≤model_adv350Common_22.extra.bound := by
    simp only [model_adv350Common_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_22.signs i (model_adv350Common_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_22 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_22 valid_adv350Common_22
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![false,false,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_20 p ha hb X h
  · exact middlePrimal_replay_adv350Common_21 p ha hb X h
  · exact middlePrimal_replay_adv350Common_22 p ha hb X h

#print axioms solution
