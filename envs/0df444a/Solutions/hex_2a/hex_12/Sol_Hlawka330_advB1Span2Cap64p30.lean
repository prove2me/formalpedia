-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p30
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:03:28.405974+00:00
-- url     : https://prove2.me/submissions/5338a6da-bb0a-4909-97ef-9607fb84303e

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span2N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridAdverse375BLower330B1Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B1Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span2N128 : supportGridAdverse375BLower330B1Span2N128.Valid (17/12:ℚ) (17/12:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_Hlawka330_advB1Span2Cap64p30_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_0_0_valid : cap_Hlawka330_advB1Span2Cap64p30_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p30_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_0_1_valid : cap_Hlawka330_advB1Span2Cap64p30_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p30_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_0_2_valid : cap_Hlawka330_advB1Span2Cap64p30_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p30_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_0_3_valid : cap_Hlawka330_advB1Span2Cap64p30_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p30_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_0_4_valid : cap_Hlawka330_advB1Span2Cap64p30_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p30_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_0_5_valid : cap_Hlawka330_advB1Span2Cap64p30_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p30_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_0_6_valid : cap_Hlawka330_advB1Span2Cap64p30_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p30_0 : ChartReplay 128 23 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 3373724515710225523287667522161614542837905680353648548981198426358672835457895129895595172999862662946867528485908495530799601813096583858481939719193162060378617456195116264336538467119983622969878984491984795423911691491345308079738129419018830952269301495944894915501066614015845173976149352343898091566129146581782478732131277319444929733611348719861358511498914677601973063907253537709849133466056004080086256559058049348963130593921777518694367626089217874854356600188276559561999047430756687951142507645589753441718014021728744837721774657416028629401438699565850057431529166375023211078 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p30_0_0,cap_Hlawka330_advB1Span2Cap64p30_0_1,cap_Hlawka330_advB1Span2Cap64p30_0_2,cap_Hlawka330_advB1Span2Cap64p30_0_3,cap_Hlawka330_advB1Span2Cap64p30_0_4,cap_Hlawka330_advB1Span2Cap64p30_0_5,cap_Hlawka330_advB1Span2Cap64p30_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p30_0_0 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 606178357288234092806410169400681345086217657285392602637706599823649470738435211717702812600163139402377738483369939942521896049357291507866809848477485890827085999442530042751300467890764858278778417108344459223450176149895574676280444544823552 (-42996652552574697/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_0_1 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 2735688209569120300228755170387060346412820712710810831308795272658064451574744373617712511098147229420689599094866222417659641276106340688863945277614888798055899288219129356269643587389820559169116915272177552816283041099938408172041204286419200 (-2077384662049114441593/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_0_2 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 2158226282281016071361393012546076534881544030677995460067060401287573520247454873173744534644412969478473629342495518203764213074832108352386948241625721654384538196562356432968406385401916437284574424711267355174583912073184237967417599767376132 (-2134518398860747499949/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_0_3 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 1112638381299366412206479769722459642074298511661573310003584370733437075986576077076783226435757618550858559755152057298794838497950245294281475246220307943657192878551618343163050161292090082441683066302961029125921553916725875157848257355661568 (-214854805098211212381/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_0_4 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3586720588280182113278758165341628035546626865613757553307374474862212014282739144141667011915320072784183739344056864232382648775186309733178378750131479294913767149638134875845792165065467175329585798118872708831261925194983837723745060233543808 (-206553356009636199/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_0_5 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3368869289664143255609764949949975302911827226651732193565036384142589490981747099670484488898996406297023464132332939840000708258453987152123344897843758036705990577271856875985020445180564427759380328880569016367822841396355341448386003895066752 (-970038282500106139287/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p30_0 : ChartTree 23 7 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p30_0_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p30_0_1))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p30_0_2))
    (.split 2 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p30_0_3)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p30_0_4))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p30_0_5))

private theorem support_Hlawka330_advB1Span2Cap64p30_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p30_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p30_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p30_0_0.Valid model_Hlawka330_advB1Span2Cap64p30_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p30_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p30_0_1.Valid model_Hlawka330_advB1Span2Cap64p30_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p30_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p30_0_2.Valid model_Hlawka330_advB1Span2Cap64p30_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p30_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p30_0_3.Valid model_Hlawka330_advB1Span2Cap64p30_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p30_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p30_0_4.Valid model_Hlawka330_advB1Span2Cap64p30_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p30_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p30_0_5.Valid model_Hlawka330_advB1Span2Cap64p30_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p30_0_5 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p30_0 : tree_Hlawka330_advB1Span2Cap64p30_0.Valid model_Hlawka330_advB1Span2Cap64p30_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p30_0_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p30_0_2_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_0_3_valid,leaf_Hlawka330_advB1Span2Cap64p30_0_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p30_0_5_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p30_0.orders model_Hlawka330_advB1Span2Cap64p30_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p30_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p30_0.orders model_Hlawka330_advB1Span2Cap64p30_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p30_0.orders model_Hlawka330_advB1Span2Cap64p30_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p30_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p30_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p30_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p30_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p30_0.signs i (model_Hlawka330_advB1Span2Cap64p30_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p30_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p30_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p30_0 valid_Hlawka330_advB1Span2Cap64p30_0
private def cap_Hlawka330_advB1Span2Cap64p30_1_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_1_2_valid : cap_Hlawka330_advB1Span2Cap64p30_1_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_1_2) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p30_1 : ChartReplay 128 22 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 186652179593617349762282678540324010319163639108143380803819680857430907019376563844222211426555797677765705134135025231030144585806384023302111871216680742941362340768282759885337418046586155913654910028737758207244726290360152637131599120113653774842504122195390375253702767901408653201079538020626396722284154544243515583546859888345188645806781634971012087140346194236909815247315321545476115361283508870883450665640470616134389182226317754919598724947980242291901806977793522081544087133621677708490301284711593916963341602796662732194622376240155563156138459489686 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p30_0_0,cap_Hlawka330_advB1Span2Cap64p30_0_3,cap_Hlawka330_advB1Span2Cap64p30_1_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p30_1_0 : ReplayLeaf 22 3 := (decodeReplayLeaf 16 476450808103056263033391067168314325054767777498835531740447451020692272176886457542428251570351464180319754498699741188537277202122679730117076621788669142617058265571378750674527976142465639968740238611154659031164274216602713024626092572352641 (-13447317579374741019/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_1_1 : ReplayLeaf 22 3 := (decodeReplayLeaf 16 1154965217821816871330643415927605813818683251334888265881368955363953864203502637603173662175266445276038627688764001435917162329958967168103847052111958202605846543811255245553088736998289160053222817615523600699951721638364183683744608466747521 (-2121172735546481304663/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_1_2 : ReplayLeaf 22 3 := (decodeReplayLeaf 16 1087158335335449949280482855460282820232212080659888130432397994092458906208430363828272213666714900349977731017102176919133023658041952322887477611971547986707261892337648100941502388306398704308539834030108220691873183272438522103729729430196353 (-2143786297802553878601/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_1_3 : ReplayLeaf 22 3 := (decodeReplayLeaf 16 1572282171789523858920446503442184990185670063309420093755652851179440196497131890261924967354080682862812811575461252596951223088878993249619055586814458643235217818889562059511649742419404567748934473244367477252497367439653824929875980344512645 (-208622446604797613193/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_1_4 : ReplayLeaf 22 3 := (decodeReplayLeaf 13 25878687936574226666809322964505068556183980885716467858994502985530665726923613218500835630163731482086973182499348102673212636064139364272483031587634557802814247449264786830266363125618119710454274 (-66774233240986488021/15625000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p30_1 : ChartTree 22 3 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB1Span2Cap64p30_1_0)
    (.split 1 true
      (.leaf leaf_Hlawka330_advB1Span2Cap64p30_1_1)
      (.split 2 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p30_1_2)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p30_1_3)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p30_1_4))))

private theorem support_Hlawka330_advB1Span2Cap64p30_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p30_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p30_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p30_1_0.Valid model_Hlawka330_advB1Span2Cap64p30_1 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p30_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p30_1_1.Valid model_Hlawka330_advB1Span2Cap64p30_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p30_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p30_1_2.Valid model_Hlawka330_advB1Span2Cap64p30_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p30_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p30_1_3.Valid model_Hlawka330_advB1Span2Cap64p30_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p30_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_1_4_valid : leaf_Hlawka330_advB1Span2Cap64p30_1_4.Valid model_Hlawka330_advB1Span2Cap64p30_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p30_1_4 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p30_1 : tree_Hlawka330_advB1Span2Cap64p30_1.Valid model_Hlawka330_advB1Span2Cap64p30_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB1Span2Cap64p30_1_0_valid,⟨leaf_Hlawka330_advB1Span2Cap64p30_1_1_valid,⟨leaf_Hlawka330_advB1Span2Cap64p30_1_2_valid,⟨leaf_Hlawka330_advB1Span2Cap64p30_1_3_valid,leaf_Hlawka330_advB1Span2Cap64p30_1_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p30_1.orders model_Hlawka330_advB1Span2Cap64p30_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p30_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p30_1.orders model_Hlawka330_advB1Span2Cap64p30_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p30_1.orders model_Hlawka330_advB1Span2Cap64p30_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p30_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_1_2_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p30_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p30_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p30_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p30_1.signs i (model_Hlawka330_advB1Span2Cap64p30_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p30_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p30_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p30_1 valid_Hlawka330_advB1Span2Cap64p30_1
private def model_Hlawka330_advB1Span2Cap64p30_2 : ChartReplay 128 17 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 68841151603208431576615168766780463829483812765407304024966109380776180965425954022993437109651052685803511875817397575734962331035818875040474827260097606484368723587936836855480672465033666018199005286197076797271151420052408121740627633883411585421390262128057233281497198558852302451991592127377065876440512438884607640168444992200902321209881002794435882219241400914566965861871719010048862848363239499934490732196325103730072865759892 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p30_0_0,cap_Hlawka330_advB1Span2Cap64p30_0_3,cap_Hlawka330_advB1Span2Cap64p30_1_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p30_2_0 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 1558957473338914056108286584409325236476230226992356697518067914543941649923710766884794893811193868266969725520995267765004723413125813890893743834032944038305649160160144706402521134293340708606916605088887913360437100167320927519542204977672321 (-267161946428312770209/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_2_1 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 718765150247341340798397504758849564149891988149129090258422270372618364079881651759141092395012300146930797329507641230654423370777449699925627188411522252766900135273364625998600247823183219231727392564145706946799682068391709811655360807075969 (-2136927347388818995797/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_2_2 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 2039880200230959932250603274335577052850095791973695018935004417873045921937526104902003359786952182680739180753175350739172545722381237073158035711866189852352144110015106592855938048328422587001750371530951218433716109726289132763574528939757697 (-1042019959742244963/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_2_3 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 2170064013513095136415111452985933946607131360283692554666510642544942495773336116938471404955131201972802437323493821418435587750321408997459105434483197023701916500165784883259116618241660212247523430492274327510234663479445744138166970423398529 (-206477612276952849537/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_2_4 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 11110163016464092360195826443593959777108065142225076379807314733000439072094282095924635266381870502151097569838200929615021402516251609447231937550596109756570268073176028181180104389090253096301840761295928432622855594470606061629210015609346 (-2143577388386919545853/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p30_2 : ChartTree 17 3 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB1Span2Cap64p30_2_0)
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p30_2_1)
      (.split 2 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p30_2_2)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p30_2_3)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p30_2_4))))

private theorem support_Hlawka330_advB1Span2Cap64p30_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p30_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p30_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p30_2_0.Valid model_Hlawka330_advB1Span2Cap64p30_2 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p30_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_2_1_valid : leaf_Hlawka330_advB1Span2Cap64p30_2_1.Valid model_Hlawka330_advB1Span2Cap64p30_2 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p30_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_2_2_valid : leaf_Hlawka330_advB1Span2Cap64p30_2_2.Valid model_Hlawka330_advB1Span2Cap64p30_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p30_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_2_3_valid : leaf_Hlawka330_advB1Span2Cap64p30_2_3.Valid model_Hlawka330_advB1Span2Cap64p30_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p30_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_2_4_valid : leaf_Hlawka330_advB1Span2Cap64p30_2_4.Valid model_Hlawka330_advB1Span2Cap64p30_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p30_2_4 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p30_2 : tree_Hlawka330_advB1Span2Cap64p30_2.Valid model_Hlawka330_advB1Span2Cap64p30_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB1Span2Cap64p30_2_0_valid,⟨leaf_Hlawka330_advB1Span2Cap64p30_2_1_valid,⟨leaf_Hlawka330_advB1Span2Cap64p30_2_2_valid,⟨leaf_Hlawka330_advB1Span2Cap64p30_2_3_valid,leaf_Hlawka330_advB1Span2Cap64p30_2_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p30_2.orders model_Hlawka330_advB1Span2Cap64p30_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p30_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p30_2.orders model_Hlawka330_advB1Span2Cap64p30_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p30_2.orders model_Hlawka330_advB1Span2Cap64p30_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p30_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_1_2_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p30_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p30_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p30_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p30_2.signs i (model_Hlawka330_advB1Span2Cap64p30_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p30_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p30_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p30_2 valid_Hlawka330_advB1Span2Cap64p30_2

private def model_Hlawka330_advB1Span2Cap64p30_3 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p30_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29433768690433264233522396591316572639626324757210029032517141269209254305871444540465215798456808408255104856056484639615528743619971172235930074707499731175386319270934797151362529157124828495810560 (-62139716633071617/15625000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p30_3 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p30_3_0

private theorem support_Hlawka330_advB1Span2Cap64p30_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p30_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p30_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p30_3_0.Valid model_Hlawka330_advB1Span2Cap64p30_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p30_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p30_3 : tree_Hlawka330_advB1Span2Cap64p30_3.Valid model_Hlawka330_advB1Span2Cap64p30_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p30_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p30_3.orders model_Hlawka330_advB1Span2Cap64p30_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p30_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p30_3.orders model_Hlawka330_advB1Span2Cap64p30_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p30_3.orders model_Hlawka330_advB1Span2Cap64p30_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p30_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p30_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p30_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p30_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p30_3.signs i (model_Hlawka330_advB1Span2Cap64p30_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p30_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p30_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p30_3 valid_Hlawka330_advB1Span2Cap64p30_3

private def model_Hlawka330_advB1Span2Cap64p30_4 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p30_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 109007583947525981365381656695782670848278535827488801313594240222253407427573525318415002024538012872984243313992829711973408253539161441879068058282910215490851721534162971165278687102679457280408950867007133642752 (-1053057827133836307207/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p30_4 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p30_4_0

private theorem support_Hlawka330_advB1Span2Cap64p30_4 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p30_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p30_4_0_valid : leaf_Hlawka330_advB1Span2Cap64p30_4_0.Valid model_Hlawka330_advB1Span2Cap64p30_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p30_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p30_4 : tree_Hlawka330_advB1Span2Cap64p30_4.Valid model_Hlawka330_advB1Span2Cap64p30_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p30_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p30_4.orders model_Hlawka330_advB1Span2Cap64p30_4.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p30_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p30_4.orders model_Hlawka330_advB1Span2Cap64p30_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p30_4.orders model_Hlawka330_advB1Span2Cap64p30_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p30_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p30_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p30_4.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p30_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p30_4.signs i (model_Hlawka330_advB1Span2Cap64p30_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p30_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p30_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p30_4 valid_Hlawka330_advB1Span2Cap64p30_4

private def model_Hlawka330_advB1Span2Cap64p30_5 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p30_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2214686340050994955430681470707747527202912672846533042117381756926575203410763321837492506411096566977206173853788433759639259079541966108746954222313437777061294543153293389904159584065196998537022777911082182868011238008589824392323677204717568 (-119652287594202451833/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p30_5 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p30_5_0

private theorem support_Hlawka330_advB1Span2Cap64p30_5 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p30_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p30_5_0_valid : leaf_Hlawka330_advB1Span2Cap64p30_5_0.Valid model_Hlawka330_advB1Span2Cap64p30_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p30_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p30_5 : tree_Hlawka330_advB1Span2Cap64p30_5.Valid model_Hlawka330_advB1Span2Cap64p30_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p30_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p30_5.orders model_Hlawka330_advB1Span2Cap64p30_5.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p30_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p30_5.orders model_Hlawka330_advB1Span2Cap64p30_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p30_5.orders model_Hlawka330_advB1Span2Cap64p30_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p30_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p30_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p30_5.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p30_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p30_5.signs i (model_Hlawka330_advB1Span2Cap64p30_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p30_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p30_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p30_5 valid_Hlawka330_advB1Span2Cap64p30_5
private def cap_Hlawka330_advB1Span2Cap64p30_6_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_6_2_valid : cap_Hlawka330_advB1Span2Cap64p30_6_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_6_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p30_6_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(330708274253/400000000000:ℚ),(40310071/100000000:ℚ),(214443/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_6_5_valid : cap_Hlawka330_advB1Span2Cap64p30_6_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_6_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p30_6_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8064516272573/10000000000000:ℚ),(20063241/50000000:ℚ),(9567017/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_6_6_valid : cap_Hlawka330_advB1Span2Cap64p30_6_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_6_6) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p30_6_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3620062366633/5000000000000:ℚ),(9632677/25000000:ℚ),(13825311/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_6_8_valid : cap_Hlawka330_advB1Span2Cap64p30_6_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_6_8) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(3814654702979/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3814654702979/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p30_6_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2909255266633/5000000000000:ℚ),(17161367/50000000:ℚ),(24705397/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_6_9_valid : cap_Hlawka330_advB1Span2Cap64p30_6_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_6_9) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(3814654702979/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3814654702979/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p30_6_10 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3620062366633/5000000000000:ℚ),(13825311/50000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_6_10_valid : cap_Hlawka330_advB1Span2Cap64p30_6_10.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_6_10) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p30_6_11 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909255266633/5000000000000:ℚ),(24705397/50000000:ℚ),(17161367/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p30_6_11_valid : cap_Hlawka330_advB1Span2Cap64p30_6_11.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p30_6_11) (p:=(67/20:ℚ)) (caps:=![⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p30_6 : ChartReplay 128 135 12 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 388244547672921465661968004486652015580609382103084597507126291933953665346957807145499286763570388508858100991273798142658674890709042828431904341889037580500786237255285731984439745376063109046723284570152502907634399746980912444782254462454826227717727811109712323886672935218844852044819345575558259023285330484593687448928296453098981007462607917802044269601084717062497328471348266211344095485784817352117189539116282151502858186949549072330399295082720184437215821821084841036580908020058354316156942914145281395854213075036044472104679741450199793427561764512579572438424267587195227087524432501112155643960685084886697049758940425034306012588440757373831707213336411831680988592872360064772530257991917066619461787043167188630065977236187527649915928920806799814612245209664616166908632896734640489249611453900362776154820202715380818735801969368964822423987975070385061690617784744368408331378628646088391029238998822667779990902766080260992505734161439258656177984123197804643994788919636260071726000026660703976809331481816030141433767399242602896042359733460176879990775266301872206456602433140064097707336300277881571014603370216362690846225942147136316936945198126793898424831712827518412380359817374615374423717330127858157918333370741278882597650754111989015961170134278576311381764646085317656293692641200211292421804442670997612082045333222571292170859865257217635129934544254367028307346241726993297566672761661105752667608840269732638700446812234904634247396190285596039517799038122918836016908551005232955863343101146731958950800291885328756704895896629829033430182466535880359156890584049392613244125407480682413598624157387603128856579139698612229792261954665081438211300331518473308135415912896778665758275985255023853900941440703181066933504113809001067910984426973879678807046716024915832111398909218188667298064201457909520714977343967848983435452674885019426436878746470080549967139635455727889447040059590719770323956209105618110041166696766900764045155978981974521332712066888799638921299526098499999905402420108657164028274602234485388375925295004809957798685567619902632054729409799760055955877600279122413801497394362065502437048073803779226480789201567635232048341386466816975877323290773632225585085512685114454939939846034807872140382079133166691997244495292929627841795629489510798873034468444953312002142671920146884599353416703554225668672509770499910202461878092092534836799834222280678212193031277913704439373385106049796884715942029300415363175547402748521161026698791841851377867036738956053757480527824706602858180170791275607988438888406468377038710112684175027167552347151001356543511329322856190562408673081261361971505164538669457789315604590304779665981744147599746643900694482463484025893719094994965841291190587738714371971320878514621112674154647602523750493366412406076482591978047796643190419964138982328961284005721528461798953347968943268847860288825402677292565933367761053499692030277326569235501478241271405341217137843136552245437501080141964104112380483325584225964755312681081521969358751385990352028124814025813218806321389970256677477821081124314108095589575274006685359922187610969198395530664002791926243940118669179061290239788097723244711243661479575396304077214481901526666616368219864327804648304628391205152869320449983953940602806644992396739762040623529689338828824056172916520022875772393436262566567277236334876726070837994837572627175716528663082410850879606544440089380754540270794666524170714524304550734350675427085 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p30_0_1,cap_Hlawka330_advB1Span2Cap64p30_0_0,cap_Hlawka330_advB1Span2Cap64p30_6_2,cap_Hlawka330_advB1Span2Cap64p30_0_3,cap_Hlawka330_advB1Span2Cap64p30_1_2,cap_Hlawka330_advB1Span2Cap64p30_6_5,cap_Hlawka330_advB1Span2Cap64p30_6_6,cap_Hlawka330_advB1Span2Cap64p30_0_6,cap_Hlawka330_advB1Span2Cap64p30_6_8,cap_Hlawka330_advB1Span2Cap64p30_6_9,cap_Hlawka330_advB1Span2Cap64p30_6_10,cap_Hlawka330_advB1Span2Cap64p30_6_11]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p30_6_0 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 2639246398649486402355262433241202625081755413400356527751513294917983658911568078219061624921519691065774427607880557221892039790925034492003077655670699004849862429473635836461132606378055233541578759327234473553049545704507106740525065990168709 (-5325452577492543/1250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_1 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 3564067910670464184259483251228607699877721554847720565884061680609141311974190123948531692584315758013754956029106915720050999255446880068609077702257948867810102197162769133575836105016800622683876977822558434528409438714132152852913684229718149 (-2077689539620182897159/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_2 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 1952855969914376495833145826061738255460743370142431355142149580547202518296746654066501962083365320646920993889109698438879132157214977973194639182502332763308018648338659975251103862567576250813225481404523006551463573428049686511267528495640705 (-1062811608598107916509/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_3 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 1292069648677338858425824039901738892007607235501766687013996669794996784984693353593297294996231733288239106259973915508564593342682811805899432055045432020043927515704515407482440672561978469239560073939592153054453891290952724387136969679094019 (-3405690828653813523/800000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_4 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 1870519405837970039948448181660334354496949235088044393792652434182514895948357557346601277192722909216532838051043139028310584573295755475675980322589351120784399031663715266770018711783314143316800562489688094723549001816111256621010490675036420 (-534842049632852395041/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_5 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 1193544031153566932379834257063579105667686567348906201546693132392599615132696105529901459296873315353300777213914788022474799200871267049805405084524442645066079979049677150093472653127670967312012969704057746999194587773661704608573667935957507 (-26719915889555637201/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_6 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 2329780775281629077005976673158516388120798435602764632813513885379772742895501765217361657762480261123136871127294669149204799857201148116140360517815608741413340262466481509309726911244439617355044966615257258561712834725021396436612154442092674 (-2149343436576327248049/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_7 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 1832457259437042960202639829260675987633815184334921207104240532044184095067815901812742921260361035006283008719228002720883896608766431346814144256920616208890958883230915465271489033366753555859417063647392717049626444332967914440608185108189314 (-267616739635367902737/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_8 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 2520363645625308327508394451832357780003501559932693736366252913205462356764313028533855333013055205666933925541344651784089461309710297276097894010572957268709155968539104241133151428173500073319376569941628292355903220228652165871492704973910149 (-531974290227511980117/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_9 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 2115577609874454315052280887454908040679636197649787356295134115713544976082203013384459089220793199886033941510227833445403021332011825557967205759881058541103835039318638081584561978259766772278885687852339567094044772549431847830184437467050113 (-1053421773605399421927/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_10 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 2458486841958939587531096408163082036692434693307259851162632502471731877774844018960022914777940572140162479826694445665347503944239175129783987237251128679949933251563378561464777514261337464725549721336803352137022024124470765181730677468561537 (-1052308494201358943109/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_11 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 1323988079327102974170472283964729894209510189615282298439635864417552822474905238598496654865737607338267853204105897755545931089004255777767613270377301806296855868978266670464647866616553578874879134491425076652086216351013224470759457626013825 (-133718316211042656501/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_12 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 998418471789763202865266854988717960599987017113909707121701401850075440773501227444102215769375464269691663275144911784985932499597902730586818315059105520606424237055179790444310864613119836137177366309651886643591111299230590110764471816413443 (-134084627041911668067/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_13 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 1401578501802387651158228470132182333659444619179532257829267667036896747366137491452565388946690523250971164869581135964600360389753124102498026469732913710689108054284922688390225927047984198389384245741099433721351748793936160086352904959930628 (-1071714929305609019007/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_14 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 1317700115669965841428550848139417419127119097394058840090787288116647962407037896919655689485105020571660297796496576437865073573696302828144266098610805029077496284602763261523990972444262119020393734523471050184196753389193788945663239473352964 (-17214033067042859601/4000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_15 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 2666490316759418770490317315691233123458995570774650584245126316849365230756882568618210351635904674297898370428185549190502781825686010290425298044169035806366426627673627489546651986202607685596028317838124006516792422481204538861169031910994049 (-66009904172534306697/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_16 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 2341983762632426709203720188442952609658820920226555034318328010471755233129390250724929133261429271596915431490428962391164335476295155428279155253739192424803195710592607435327853150687766773270293749573074469688322085424724933086950545062264962 (-534668569544569004049/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_17 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 2462606086015644626861432786027580764192799885566732398575564003192201053561026379728182088782500243556837335948392040099959901957365965564993885870537467854126826026978133769797735845276593643471262517582342626880785552173986708639495448988963079 (-1055027068067630170257/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_18 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 965979545310263511301909289016370298781626036743126409631139056842930410708450508395664089681041962277389448412675089330173060525716028579651111125501683840295629267009005551770185354609319189770328872050525847911083236229008616143581833438392449 (-268889923016832402063/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_19 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 1224122086714596731043233619231493365068894975533716381971322410813877444347645834170519667481453595623844181050957194185746343650077929948773497052590900255494997450262695671917335643323320836617706175175234355539837468966303692475780985689084163 (-42866813316404785839/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_20 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 1491214848632257611334832613591013294202303263087491999152153304922843011452892660832562049760585235566284327112306102462070107966713439446479619720609363529112146429537610095309336256131999572133693891827451410454898408080556169021387480515678339 (-530576030834805763449/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_21 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 982147630977869273018656083059126406069851562087887745463458076803805430785686077249698933186529796940398652949689073523142449689151305027897831213364083292264083570777424596747606429009569232530381494876520165655313026325634603286013584768684292 (-2148569180363815128549/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_22 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 815866964361174048036603762859321651057856690080830133322394447149654958708585342794060074985744568966391865226260754237293393064070212825247062128887805218164045668400421285376947562766764206339910517787475440944350022930641423310073514223218948 (-1070487023450618157951/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_23 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 2115222928809873333613257982349252329813077039649652628456309637149014848782548758984715222905416783046482438775133566915181858927352586473605955607218629553047560918575244602557277608020925317666759583748497268649136947219154044116297027538391169 (-1066827359588005269/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_24 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 2119924972956171636556453361347562522743120576958861073018986548484523089587479476102205906668346077260782120259608792915572669882370337417107113172715592469107627724510443615459009436131796907357723519138185660794037724403010692309467345987715201 (-533080090091090397/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_25 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 954487977796205234994099930394521536962306087446842334167236249912067139603694640529663500545703668822615925930552622872829474198152955037887838391849071295960211329874445916724459753769678149033599836114515544864508706470596170832264278145532163 (-267797007608784617907/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_26 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 2285046811595841089597448774685188322398249317932836863630881171996677902676674244861836238634858317835907533668446365732046562762364216970602754218537955234635969072394221081557459926252962746195175077388237027587153120647861112925236532386918530 (-530043615473598297/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_27 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 185219729750644987513671820220879595467050186645285418604796522929965037432065263354988392772186860076181842701511022059057381061550730188718406136171502407621978105229424310723637178449841091265036970186343218642882684996927952298403144380387587 (-66806954924318709729/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_28 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 1473653720980670375982425456747039706792518612079340125217552997966730068784069534687826804138514796588983445429421769775524700682590871108160714581706758861567309578061126944507292376171486842231986494958069384837871613613299447636766164547191044 (-33420155368193409543/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_29 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 887485528738529532988977843706232844359312325028873846237060244869952384295589726808155014270288869086149480454191256713494144654052702999135208599351220646675707917461449338214319112214412185459262574791121060598490072634899384976064287146569988 (-106373308644868731993/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_6_30 : ReplayLeaf 135 12 := (decodeReplayLeaf 16 1670778746984808968488929264914558748547146240774271691743239104498466502769599935193665412983999419351737452335531532554862714919582771399563391384024629039897912628550862844017477846932870559305755266890043210587643300790778324151080682197287172 (-26474156155236662871/6250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p30_6 : ChartTree 135 12 :=
  .split 2 false
    (.split 1 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_1))
      (.split 1 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_2)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_3)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_4)))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_5))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_6)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_7))))
    (.split 1 false
      (.split 2 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_8)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_9)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_10)))
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_11)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_12)
              (.split 2 true
                (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_13)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_14))))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_15)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_16))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_17)))
        (.split 1 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_18)
            (.split 0 true
              (.split 2 true
                (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_19)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_20))
              (.split 2 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_21)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_22))))
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_23)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_24))
            (.split 0 true
              (.split 2 true
                (.split 1 true
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_25)
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_26))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_27))
              (.split 1 true
                (.split 2 false
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_28)
                  (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_29))
                (.leaf leaf_Hlawka330_advB1Span2Cap64p30_6_30)))))))

private def supportIndex_Hlawka330_advB1Span2Cap64p30_6 {n : ℕ} (start : ℕ) (h : start+n≤135)
    (j : Fin n) : Fin 135 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB1Span2Cap64p30_6_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB1Span2Cap64p30_6.support (supportIndex_Hlawka330_advB1Span2Cap64p30_6 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p30_6_through128 : ∀ j : Fin 64, ((model_Hlawka330_advB1Span2Cap64p30_6.support (supportIndex_Hlawka330_advB1Span2Cap64p30_6 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p30_6_through135 : ∀ j : Fin 7, ((model_Hlawka330_advB1Span2Cap64p30_6.support (supportIndex_Hlawka330_advB1Span2Cap64p30_6 128 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p30_6 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p30_6.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p30_6 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p30_6_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p30_6 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p30_6_through128 a
    rwa [hEq] at hValid
  by_cases ht135 : j.val<135
  · let a : Fin 7 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p30_6 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p30_6_through135 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_0_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_0.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p30_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_1_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_1.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p30_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_2_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_2.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p30_6_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_3_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_3.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p30_6_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_4_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_4.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p30_6_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_5_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_5.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p30_6_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_6_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_6.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p30_6_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_7_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_7.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p30_6_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_8_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_8.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p30_6_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_9_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_9.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p30_6_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_10_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_10.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p30_6_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_11_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_11.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p30_6_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_12_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_12.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p30_6_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_13_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_13.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p30_6_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_14_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_14.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p30_6_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_15_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_15.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p30_6_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_16_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_16.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p30_6_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_17_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_17.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p30_6_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_18_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_18.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p30_6_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_19_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_19.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p30_6_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_20_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_20.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p30_6_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_21_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_21.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p30_6_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_22_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_22.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p30_6_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_23_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_23.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p30_6_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_24_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_24.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p30_6_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_25_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_25.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p30_6_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_26_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_26.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p30_6_26 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_27_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_27.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p30_6_27 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_28_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_28.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p30_6_28 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_29_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_29.Valid model_Hlawka330_advB1Span2Cap64p30_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p30_6_29 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_6_30_valid : leaf_Hlawka330_advB1Span2Cap64p30_6_30.Valid model_Hlawka330_advB1Span2Cap64p30_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p30_6_30 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p30_6 : tree_Hlawka330_advB1Span2Cap64p30_6.Valid model_Hlawka330_advB1Span2Cap64p30_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_6_0_valid,leaf_Hlawka330_advB1Span2Cap64p30_6_1_valid⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_6_2_valid,⟨leaf_Hlawka330_advB1Span2Cap64p30_6_3_valid,leaf_Hlawka330_advB1Span2Cap64p30_6_4_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p30_6_5_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p30_6_6_valid,leaf_Hlawka330_advB1Span2Cap64p30_6_7_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_6_8_valid,⟨leaf_Hlawka330_advB1Span2Cap64p30_6_9_valid,leaf_Hlawka330_advB1Span2Cap64p30_6_10_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_6_11_valid,⟨leaf_Hlawka330_advB1Span2Cap64p30_6_12_valid,⟨leaf_Hlawka330_advB1Span2Cap64p30_6_13_valid,leaf_Hlawka330_advB1Span2Cap64p30_6_14_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_6_15_valid,leaf_Hlawka330_advB1Span2Cap64p30_6_16_valid⟩,leaf_Hlawka330_advB1Span2Cap64p30_6_17_valid⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_6_18_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_6_19_valid,leaf_Hlawka330_advB1Span2Cap64p30_6_20_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p30_6_21_valid,leaf_Hlawka330_advB1Span2Cap64p30_6_22_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_6_23_valid,leaf_Hlawka330_advB1Span2Cap64p30_6_24_valid⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_6_25_valid,leaf_Hlawka330_advB1Span2Cap64p30_6_26_valid⟩,leaf_Hlawka330_advB1Span2Cap64p30_6_27_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_6_28_valid,leaf_Hlawka330_advB1Span2Cap64p30_6_29_valid⟩,leaf_Hlawka330_advB1Span2Cap64p30_6_30_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_6 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p30_6.orders model_Hlawka330_advB1Span2Cap64p30_6.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p30_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p30_6.orders model_Hlawka330_advB1Span2Cap64p30_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p30_6.orders model_Hlawka330_advB1Span2Cap64p30_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p30_6.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_6_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_6_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_6_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_6_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_6_9_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_6_10_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_6_11_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p30_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p30_6.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p30_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p30_6.signs i (model_Hlawka330_advB1Span2Cap64p30_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p30_6 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p30_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p30_6 valid_Hlawka330_advB1Span2Cap64p30_6
private def model_Hlawka330_advB1Span2Cap64p30_7 : ChartReplay 128 18 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 7218040086978415279629340410727562060392221725028195839604801977245517640280562250563932054062116726584200228838982731874488237654894127513533415660761841848646384496722470494484392358353146111253639240248633946290449430750705813526373346648025543866578305202275936484916661450263034311204069132018009814492820751765862379852598139878647390184945423451240041292872461666381434940001666701517369910557672583729401184417715232176205592224078760675924218724634513658660 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p30_0_5,cap_Hlawka330_advB1Span2Cap64p30_0_1,cap_Hlawka330_advB1Span2Cap64p30_0_3,cap_Hlawka330_advB1Span2Cap64p30_0_2,cap_Hlawka330_advB1Span2Cap64p30_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p30_7_0 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 2004223566083625221541044041626439723898357353510348664704719215459262615312242598541165307813546842147778843606444846779200551827294834609364264205324863728898747814286826781237693050862649076660990736946198489302782703831124229197765799439004160 (-2151222624451412120679/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_7_1 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 2068691362201933459351639604555747760933531815475964568257836222712815720851160521115330725670578065472715396311071033399859817468384692853071203029319297276256794160284086675894860016215617265534815726635202985275099784621946904271195186701164677 (-2068340230199034302607/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_7_2 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 1414673622599828148713334301969332049047054592411025367126136923019525531938827026853311767143003048373564507798018326348326237812075170849934527679011530790163910047158004575454925152653125023116571173870266566203155290964004647919808468330434694 (-213231876996053897229/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_7_3 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3592839064554840209743971142657148090013739389707212518309390317018082121996854610578804910330237400757855931830629872043264202482413894380464424845100656086836746616230898116827498998168785416653424593928843075958740186748548209817948169926709378 (-25863213569740658829/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p30_7_4 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3492856537971347294475419626833196649860284736994376874203128211428099575572041560483506991641837910992200076419830313251683738956109053224414347533333986567555066710498309379230021654379914695601658984022153354921485871290198244849068234740183170 (-1005739401667742319/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p30_7 : ChartTree 18 5 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p30_7_0)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p30_7_1)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p30_7_2)))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p30_7_3))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p30_7_4)

private theorem support_Hlawka330_advB1Span2Cap64p30_7 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p30_7.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p30_7_0_valid : leaf_Hlawka330_advB1Span2Cap64p30_7_0.Valid model_Hlawka330_advB1Span2Cap64p30_7 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p30_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_7_1_valid : leaf_Hlawka330_advB1Span2Cap64p30_7_1.Valid model_Hlawka330_advB1Span2Cap64p30_7 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p30_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_7_2_valid : leaf_Hlawka330_advB1Span2Cap64p30_7_2.Valid model_Hlawka330_advB1Span2Cap64p30_7 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p30_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_7_3_valid : leaf_Hlawka330_advB1Span2Cap64p30_7_3.Valid model_Hlawka330_advB1Span2Cap64p30_7 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_7) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p30_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p30_7_4_valid : leaf_Hlawka330_advB1Span2Cap64p30_7_4.Valid model_Hlawka330_advB1Span2Cap64p30_7 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_7) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p30_7_4 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p30_7 : tree_Hlawka330_advB1Span2Cap64p30_7.Valid model_Hlawka330_advB1Span2Cap64p30_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p30_7_0_valid,⟨leaf_Hlawka330_advB1Span2Cap64p30_7_1_valid,leaf_Hlawka330_advB1Span2Cap64p30_7_2_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p30_7_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p30_7_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_7 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p30_7.orders model_Hlawka330_advB1Span2Cap64p30_7.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p30_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p30_7.orders model_Hlawka330_advB1Span2Cap64p30_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p30_7.orders model_Hlawka330_advB1Span2Cap64p30_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p30_7.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p30_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p30_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p30_7.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p30_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p30_7.signs i (model_Hlawka330_advB1Span2Cap64p30_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p30_7 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p30_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p30_7 valid_Hlawka330_advB1Span2Cap64p30_7

private def model_Hlawka330_advB1Span2Cap64p30_8 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p30_8_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 132794885506616260082205815867850644728506862191833472448146990801357807730973274910400604615644436366321673888818331289241999598781942777993467464648420288613624250767445660128991951745666098385847397614072998408193 (-967440037775753180793/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p30_8 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p30_8_0

private theorem support_Hlawka330_advB1Span2Cap64p30_8 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p30_8.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p30_8_0_valid : leaf_Hlawka330_advB1Span2Cap64p30_8_0.Valid model_Hlawka330_advB1Span2Cap64p30_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p30_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p30_8 : tree_Hlawka330_advB1Span2Cap64p30_8.Valid model_Hlawka330_advB1Span2Cap64p30_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p30_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_8 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p30_8.orders model_Hlawka330_advB1Span2Cap64p30_8.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p30_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p30_8.orders model_Hlawka330_advB1Span2Cap64p30_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p30_8.orders model_Hlawka330_advB1Span2Cap64p30_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p30_8.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p30_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p30_8.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p30_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p30_8.signs i (model_Hlawka330_advB1Span2Cap64p30_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p30_8 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p30_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p30_8 valid_Hlawka330_advB1Span2Cap64p30_8

private def model_Hlawka330_advB1Span2Cap64p30_9 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p30_9_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 132794885506616260082205815867850644728506862191833472448146990801357807730973274910400604615644436366321673888818331289241999598781942777993467464648420288613624250767445660128991951745666098385847397614072998408193 (-967440046699511372793/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p30_9 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p30_9_0

private theorem support_Hlawka330_advB1Span2Cap64p30_9 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p30_9.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p30_9_0_valid : leaf_Hlawka330_advB1Span2Cap64p30_9_0.Valid model_Hlawka330_advB1Span2Cap64p30_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p30_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p30_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p30_9 : tree_Hlawka330_advB1Span2Cap64p30_9.Valid model_Hlawka330_advB1Span2Cap64p30_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p30_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_9 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p30_9.orders model_Hlawka330_advB1Span2Cap64p30_9.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p30_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p30_9.orders model_Hlawka330_advB1Span2Cap64p30_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p30_9.orders model_Hlawka330_advB1Span2Cap64p30_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p30_9.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p30_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p30_9.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p30_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p30_9.signs i (model_Hlawka330_advB1Span2Cap64p30_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p30_9 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p30_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p30_9 valid_Hlawka330_advB1Span2Cap64p30_9
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 10) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 10 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 10 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p30_9 p ha hb X h

#print axioms solution
