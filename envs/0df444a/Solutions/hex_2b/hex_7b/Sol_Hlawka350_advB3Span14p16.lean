-- Prove2me | solution 1 for Hlawka350.advB3Span14p16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:19:04.530645+00:00
-- url     : https://prove2.me/submissions/7c520f5a-9868-4397-8bcd-41ffeac40349

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB3Span14N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10214737912714, 10214737912717), (10430702935443, 10430702935446), (10647883327935, 10647883327938),
  (10866267636318, 10866267636321), (11085844681995, 11085844681998), (11306603551125, 11306603551128), (11528533584646, 11528533584649),
  (11751624368814, 11751624368817), (11975865726218, 11975865726221), (12201247707246, 12201247707249), (12427760581968, 12427760581971),
  (12655394832411, 12655394832414), (12884141145209, 12884141145212), (13113990404599, 13113990404602), (13344933685738, 13344933685741),
  (13576962248335, 13576962248338), (13810067530572, 13810067530575), (14044241143292, 14044241143295), (14279474864451, 14279474864454),
  (14515760633810, 14515760633813), (14753090547861, 14753090547864), (14991456854962, 14991456854965), (15230851950688, 15230851950691),
  (15471268373367, 15471268373370), (15712698799809, 15712698799812), (15955136041202, 15955136041205), (16198573039180, 16198573039183),
  (16443002862043, 16443002862046), (16688418701129, 16688418701132), (16934813867332, 16934813867335), (17182181787744, 17182181787747),
  (17430516002438, 17430516002441), (17679810161363, 17679810161366), (17930058021361, 17930058021364), (18181253443295, 18181253443298),
  (18433390389274, 18433390389277), (18686462919995, 18686462919998), (18940465192163, 18940465192166), (19195391456016, 19195391456019),
  (19451236052931, 19451236052934), (19707993413114, 19707993413117), (19965658053374, 19965658053377), (20224224574969, 20224224574972),
  (20483687661528, 20483687661531), (20744042077039, 20744042077042), (21005282663909, 21005282663912), (21267404341089, 21267404341092),
  (21530402102252, 21530402102255), (21794271014038, 21794271014041), (22059006214353, 22059006214356), (22324602910725, 22324602910728),
  (22591056378704, 22591056378707), (22858361960321, 22858361960324), (23126515062591, 23126515062594), (23395511156064, 23395511156067),
  (23665345773413, 23665345773416), (23936014508078, 23936014508081), (24207513012937, 24207513012940), (24479836999028, 24479836999031),
  (24752982234299, 24752982234302), (25026944542403, 25026944542406), (25301719801522, 25301719801525), (25577303943229, 25577303943232),
  (25853692951377, 25853692951380)
]

def supportGridAdverse375BLowerB3Span14N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB3Span14N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB3Span14N64 : supportGridAdverse375BLowerB3Span14N64.Valid (37/27:ℚ) (37/27:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (73/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2091327137817/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1420626673069/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12091327137817/10000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12091327137817/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(73/20:ℚ)) ⟨12091327137817, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6755976905443/5000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6755976905443/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(73/20:ℚ)) ⟨6755976905443, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (73/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(133029/100000:ℚ),(2002923/1000000:ℚ),(148017/200000:ℚ),(2091327137817/10000000000000:ℚ),(1420626673069/10000000000000:ℚ)⟩
private def cap_adv350B3Span14_39_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_39_0_valid : cap_adv350B3Span14_39_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_39_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_39_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_39_1_valid : cap_adv350B3Span14_39_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_39_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_39_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_39_2_valid : cap_adv350B3Span14_39_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_39_2) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_39_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_39_3_valid : cap_adv350B3Span14_39_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_39_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_39_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_39_4_valid : cap_adv350B3Span14_39_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_39_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_39_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_39_5_valid : cap_adv350B3Span14_39_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_39_5) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_39_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_39_6_valid : cap_adv350B3Span14_39_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_39_6) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_39_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_39_7_valid : cap_adv350B3Span14_39_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_39_7) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_39 : ChartReplay 64 54 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 285747033409267928786698742602258446655258795463111759662321657025263201102569286360197179561561945580765696699901699970589081452762180076213487002073130920631858398520710897477776575150413457727859486148753100889254772262365330264612643522795491313203703769850080779588871817421963849090857043892575514496536682972221237727100862323357321781337283435925892141034126758257081836337792851298414048266344871174170870005035682211824487951883956967937761531859635492356432320856095042897845371796089066411069589900109861566648107901182204592803592382768420887517983287884221665467085749626129928074456371199665280810043071499936608889937974870096134862437850251894867388152467805110301745414128954072307011897090825112054593378274409674472114165153568023928081660001976655107481533185494744455320537979853213872151149821983466146304448731038830451948371574564779890431181419034166438978543823786795211124076774503918831547362930933668671802910078603028534589236002289350955482989468097500278456965435597800482766134596472449395614615197420093476426895737963395991436948840574787199453889206007571909664092350649882810566071834970065088287827811811275472902688418898521038762211901348114283615308122377683900172843590286129642129520572610901852435722630971095704357577344514673649782018774345727604377400128176397321922463815128733104826222522830096718775449764488937843485894308086741506959747664161052 j.val
  caps := ![cap_adv350B3Span14_39_0,cap_adv350B3Span14_39_1,cap_adv350B3Span14_39_2,cap_adv350B3Span14_39_3,cap_adv350B3Span14_39_4,cap_adv350B3Span14_39_5,cap_adv350B3Span14_39_6,cap_adv350B3Span14_39_7]
  extra := asRow 0 0

private def leaf_adv350B3Span14_39_0 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4312634760923588761891746425014975254299502045487476181191223854976944771954030549694511326854540478034715270027122483581253322203093827189095066775237158871857219907303979021865894356687427047589612351033602015476153398662186901749977670314656000 (-6208938954816891/1250000000000000:ℚ) true)
private def leaf_adv350B3Span14_39_1 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4141563047796074954647454971055953363554246935297223629843642448273067517934697696940848993129987722843945346245209497122994811761538559274843252657498098910789351610831272536739586270714233676046399442444428036022866371047789641502200063284355328 (-2385058179469907061/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_39_2 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4185758256753231750067937483791584812606799661750810359093245135695371678959681055663364501678382260487822550015548277573333693492123518979282647581212383426839396832170855708094844805962829160204396402265837991355293187566775547763196664188797184 (-12052547308977729/2500000000000000:ℚ) true)
private def leaf_adv350B3Span14_39_3 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4273959912555846867720000864639632420983169618954616518280369184371360985145280660809419171728825817001192007835505848209287558995709041639211865078398732561350176741188502302473558099938976953412756589377454832947770073875038223338734764202176768 (-2461303371599652163083/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_39_4 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4282505676318729119806721314485390530248262189928967072100152021617682617414687232947342717977176329708569445077552366462536285165944818000905114866284883848387075835110564948605372584256540183721542881043671601228526638408314619309876031110283525 (-2466224734594597671/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_39_5 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4266367570669140539574597473269988551538980013350078383081407957451755657626039490886527807207817483556850232653891879816189100899260457941004410033023114988051714073299933298712181081186769617055602765740505935548514108572550799264333485177786505 (-2456931056632928829/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_39_6 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 4264304523469311006511314394246500197242818919992211614364686182338065668015249903885936890061079559103924755107153958432881270427695846627612204616221687387368051539201393721752949818710749123765219615435208524834802796519330770690366571209588993 (-76741967965501117311/15625000000000000000:ℚ) true)
private def leaf_adv350B3Span14_39_7 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3105066020757196440551721364425292274753285830753895997197524450804590446890900985213638662631693998594073893520629616895663928442272517527159732297459492035371164014522140615683625788438468150251401270990484812708623550464163258794598349609275522 (-601392682117097190279/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_39_8 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3157067234579156825353520317272797631305345969981396125875525496054383955496224435867129889617661137067113167066138782179237261587574356471819377570854820823778421470614990671127524845744482371359373046725972748232678421737338232592752779748941952 (-1202842055103951237/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_39_9 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 2462239267081042151118014817877657120297267105448201549764183111840907622162145995959552610956015565243591064439013217516522984587612186982759448420456816938664538848586432084584425926446375113042033410514472447720242962850199396863784473722388743 (-606387102230728040073/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_39 : ChartTree 54 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 2 false
          (.split 1 false
            (.leaf leaf_adv350B3Span14_39_0)
            (.leaf leaf_adv350B3Span14_39_1))
          (.leaf leaf_adv350B3Span14_39_2))
        (.leaf leaf_adv350B3Span14_39_3))
      (.leaf leaf_adv350B3Span14_39_4))
    (.split 2 false
      (.leaf leaf_adv350B3Span14_39_5)
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B3Span14_39_6)
          (.leaf leaf_adv350B3Span14_39_7))
        (.split 0 true
          (.leaf leaf_adv350B3Span14_39_8)
          (.leaf leaf_adv350B3Span14_39_9))))

private theorem support_adv350B3Span14_39 : ∀ j, ((model_adv350B3Span14_39.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_39_0_valid : leaf_adv350B3Span14_39_0.Valid model_adv350B3Span14_39 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_39) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_39_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_39_1_valid : leaf_adv350B3Span14_39_1.Valid model_adv350B3Span14_39 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_39) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_39_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_39_2_valid : leaf_adv350B3Span14_39_2.Valid model_adv350B3Span14_39 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv350B3Span14_39_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_39_3_valid : leaf_adv350B3Span14_39_3.Valid model_adv350B3Span14_39 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_39) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B3Span14_39_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_39_4_valid : leaf_adv350B3Span14_39_4.Valid model_adv350B3Span14_39 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_39) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv350B3Span14_39_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_39_5_valid : leaf_adv350B3Span14_39_5.Valid model_adv350B3Span14_39 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_39) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false false) leaf_adv350B3Span14_39_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_39_6_valid : leaf_adv350B3Span14_39_6.Valid model_adv350B3Span14_39 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 0 true false) leaf_adv350B3Span14_39_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_39_7_valid : leaf_adv350B3Span14_39_7.Valid model_adv350B3Span14_39 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false false).bisect 0 true true) leaf_adv350B3Span14_39_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_39_8_valid : leaf_adv350B3Span14_39_8.Valid model_adv350B3Span14_39 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv350B3Span14_39_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_39_9_valid : leaf_adv350B3Span14_39_9.Valid model_adv350B3Span14_39 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 2 false true).bisect 0 false true).bisect 0 true true) leaf_adv350B3Span14_39_9 (by decide +kernel)

private theorem valid_adv350B3Span14_39 : tree_adv350B3Span14_39.Valid model_adv350B3Span14_39 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B3Span14_39_0_valid,leaf_adv350B3Span14_39_1_valid⟩,leaf_adv350B3Span14_39_2_valid⟩,leaf_adv350B3Span14_39_3_valid⟩,leaf_adv350B3Span14_39_4_valid⟩,⟨leaf_adv350B3Span14_39_5_valid,⟨⟨leaf_adv350B3Span14_39_6_valid,leaf_adv350B3Span14_39_7_valid⟩,⟨leaf_adv350B3Span14_39_8_valid,leaf_adv350B3Span14_39_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_39 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_39.orders model_adv350B3Span14_39.signs := by
    simpa only [model_adv350B3Span14_39,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_39.orders model_adv350B3Span14_39.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_39.orders model_adv350B3Span14_39.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_39.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_39_0_valid
    · exact cap_adv350B3Span14_39_1_valid
    · exact cap_adv350B3Span14_39_2_valid
    · exact cap_adv350B3Span14_39_3_valid
    · exact cap_adv350B3Span14_39_4_valid
    · exact cap_adv350B3Span14_39_5_valid
    · exact cap_adv350B3Span14_39_6_valid
    · exact cap_adv350B3Span14_39_7_valid
  have hExtra : model_adv350B3Span14_39.extra.eval (chartPoint p X)≤model_adv350B3Span14_39.extra.bound := by
    simp only [model_adv350B3Span14_39,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_39.signs i (model_adv350B3Span14_39.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_39 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_39,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_39 valid_adv350B3Span14_39
private def cap_adv350B3Span14_40_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_40_1_valid : cap_adv350B3Span14_40_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_40_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_40 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 87038526881105805325790114839362719269754876362867543861830793451962560357685059456305210932588226637782367300860948707564082218310576670630947444641150838671556835242371033874917006853117950855921087336316189258459905196245772563640442088224808352517191913322057900493354500793513639554654147311755264052832531369935750208108792091397211966685625436366947208258975219164186028155381460543365199125998740133448311700004677732739395816611557 j.val
  caps := ![cap_adv350B3Span14_39_1,cap_adv350B3Span14_40_1,cap_adv350B3Span14_39_2,cap_adv350B3Span14_39_4]
  extra := asRow 0 0

private def leaf_adv350B3Span14_40_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4322203075118526187750930972877351312718729713450568154546525682462399010917670060435079295866086332303283746644720696884781026941091333463229295899258633672305907374135384834328749816248204102769881594557809195331807890082279749840219171578261638 (-2489085826172267403/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_40_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4169969362312633637731918689626904015035669581352688225027290642279345928312950032192128623597107721549637285421136582873849496623290945872564491616536885213562484009090088052896801864331461293369477222297409678900859846071688122720910616086622340 (-2401416902078740077/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_40_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4074025881284131784282056559580812861231144694258326760621112297622028645956460772492393655796082877621800100684086596236236401141863828430577814888332823059880473127798012433721825212055550606219148858303387067922245967567667858879480845357015174 (-2346164656950598977/500000000000000000:ℚ) true)

private def tree_adv350B3Span14_40 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B3Span14_40_0)
      (.leaf leaf_adv350B3Span14_40_1))
    (.leaf leaf_adv350B3Span14_40_2)

private theorem support_adv350B3Span14_40 : ∀ j, ((model_adv350B3Span14_40.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_40_0_valid : leaf_adv350B3Span14_40_0.Valid model_adv350B3Span14_40 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_40) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B3Span14_40_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_40_1_valid : leaf_adv350B3Span14_40_1.Valid model_adv350B3Span14_40 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_40) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_40_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_40_2_valid : leaf_adv350B3Span14_40_2.Valid model_adv350B3Span14_40 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_40) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_40_2 (by decide +kernel)

private theorem valid_adv350B3Span14_40 : tree_adv350B3Span14_40.Valid model_adv350B3Span14_40 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B3Span14_40_0_valid,leaf_adv350B3Span14_40_1_valid⟩,leaf_adv350B3Span14_40_2_valid⟩

theorem middlePrimal_replay_adv350B3Span14_40 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_40.orders model_adv350B3Span14_40.signs := by
    simpa only [model_adv350B3Span14_40,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_40.orders model_adv350B3Span14_40.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_40.orders model_adv350B3Span14_40.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_40.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_39_1_valid
    · exact cap_adv350B3Span14_40_1_valid
    · exact cap_adv350B3Span14_39_2_valid
    · exact cap_adv350B3Span14_39_4_valid
  have hExtra : model_adv350B3Span14_40.extra.eval (chartPoint p X)≤model_adv350B3Span14_40.extra.bound := by
    simp only [model_adv350B3Span14_40,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_40.signs i (model_adv350B3Span14_40.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_40 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_40,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_40 valid_adv350B3Span14_40
private def model_adv350B3Span14_41 : ChartReplay 64 25 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 96542828427980790898083047895456603095179419101711823596953961882995197665682333922136888989380954355857309956667469333585731747266477753912036307012992098874965732592952777234713610116535677338531786387681608836950896115873930089537430289967728829937446696137698226831839733886655157740996129961768137456916579859627630845953598515160042608118683380599785480120142822152644504963535279817841305631162058674915373697739271234212443771518438259947034788878009598822382284302778958690418608885120082175291630984940084515714362408966263579519137348894442676405513507848585378423905807458444345743010415300955783399909445625595314383506690984126932712 j.val
  caps := ![cap_adv350B3Span14_39_1,cap_adv350B3Span14_39_6,cap_adv350B3Span14_39_5,cap_adv350B3Span14_40_1,cap_adv350B3Span14_39_2,cap_adv350B3Span14_39_4]
  extra := asRow 0 0

private def leaf_adv350B3Span14_41_0 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 4322709661886905630878210323789909174682581351256297171978926786472415585543766011653797696290715494941880826831745891578918297476342827516306339753298417998271441593773554366029306556049853791206274327480975562723877798129540166599908067465465986 (-2489377533429141711/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_41_1 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 3942721164357058206744610160867759315760987892224487549960158918611226273501714944069646084295958462856698348309871355528911830014225007352700449768639817663951247262086205201492528110180590621389893322781310319358277765064250181490092024118075522 (-2270548462850557689/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_41_2 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 4032150385988607950994995322727803590052901743903064620663665634990291492170592801802048485364414656429557571749786296732155154726978866435212942875093659413873317335963695781065403416883456152451984362979527710407960742924226147524393224937562240 (-2322049265562937689/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_41_3 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 4178432921960086583603975301467678653547973382689331324198829469838976406893214063800436464477451588284540829232217923707437788488624227954238943440432297454113314758301887786581493693296522997044203773227687501708930372965511364341915087404953859 (-601572738491524611579/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_41_4 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 4011290127961696019114027196476569488619541048481907807486383660450064402717055424185489251436143494527369889069114011630380106328372436418491954096875884108749765787208452061904771170269027777050318828290932916478041614768192947718755219693326595 (-2310036154174489409229/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_41_5 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 4130070360263967162230927985523129236312991317022847773460902801725834855436301040233733795611553366459286164382548455571005889681721946669842003006272128478757636225026546744384769089868327727364040208248122683022978118755774986197378236095586432 (-2378439747207304497/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_41_6 : ReplayLeaf 25 6 := (decodeReplayLeaf 16 4266581884820521753078363979378407896239006957591444897634445555115912945656266916163153257616776697439682410648307485348688083636973565607089338720156531737408291971072160881485901469270781807266457844454849363628052011152188195985476890959241350 (-2457054468402307821/500000000000000000:ℚ) true)

private def tree_adv350B3Span14_41 : ChartTree 25 6 :=
  .split 2 false
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.split 0 false
            (.split 0 true
              (.leaf leaf_adv350B3Span14_41_0)
              (.leaf leaf_adv350B3Span14_41_1))
            (.leaf leaf_adv350B3Span14_41_2))
          (.leaf leaf_adv350B3Span14_41_3))
        (.leaf leaf_adv350B3Span14_41_4))
      (.leaf leaf_adv350B3Span14_41_5))
    (.leaf leaf_adv350B3Span14_41_6)

private theorem support_adv350B3Span14_41 : ∀ j, ((model_adv350B3Span14_41.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_41_0_valid : leaf_adv350B3Span14_41_0.Valid model_adv350B3Span14_41 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_41) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B3Span14_41_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_41_1_valid : leaf_adv350B3Span14_41_1.Valid model_adv350B3Span14_41 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_41) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B3Span14_41_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_41_2_valid : leaf_adv350B3Span14_41_2.Valid model_adv350B3Span14_41 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_41) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B3Span14_41_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_41_3_valid : leaf_adv350B3Span14_41_3.Valid model_adv350B3Span14_41 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_41) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_41_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_41_4_valid : leaf_adv350B3Span14_41_4.Valid model_adv350B3Span14_41 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_41) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B3Span14_41_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_41_5_valid : leaf_adv350B3Span14_41_5.Valid model_adv350B3Span14_41 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_41) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) leaf_adv350B3Span14_41_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_41_6_valid : leaf_adv350B3Span14_41_6.Valid model_adv350B3Span14_41 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_41) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B3Span14_41_6 (by decide +kernel)

private theorem valid_adv350B3Span14_41 : tree_adv350B3Span14_41.Valid model_adv350B3Span14_41 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_41_0_valid,leaf_adv350B3Span14_41_1_valid⟩,leaf_adv350B3Span14_41_2_valid⟩,leaf_adv350B3Span14_41_3_valid⟩,leaf_adv350B3Span14_41_4_valid⟩,leaf_adv350B3Span14_41_5_valid⟩,leaf_adv350B3Span14_41_6_valid⟩

theorem middlePrimal_replay_adv350B3Span14_41 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_41.orders model_adv350B3Span14_41.signs := by
    simpa only [model_adv350B3Span14_41,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_41.orders model_adv350B3Span14_41.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_41.orders model_adv350B3Span14_41.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_41.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_39_1_valid
    · exact cap_adv350B3Span14_39_6_valid
    · exact cap_adv350B3Span14_39_5_valid
    · exact cap_adv350B3Span14_40_1_valid
    · exact cap_adv350B3Span14_39_2_valid
    · exact cap_adv350B3Span14_39_4_valid
  have hExtra : model_adv350B3Span14_41.extra.eval (chartPoint p X)≤model_adv350B3Span14_41.extra.bound := by
    simp only [model_adv350B3Span14_41,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_41.signs i (model_adv350B3Span14_41.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_41 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_41,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_41 valid_adv350B3Span14_41
private def model_adv350B3Span14_42 : ChartReplay 64 24 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 1264018099048804677073559678460915915146704341755486856623915295504864630085302523091428797037613302381476611777336430813102541164594295817143028964109278316022174202335760251009616266159052904689994844732320551941302942625397987713538487031039419640466587942542380165802031317508893992305953930636185289492099112489113850638984910258366886920172895978760410456254071110761212991609873130756516745156494994066702744522551253312018790981419102949504234168382519865669241367844679327375232875180541120717663143916104965367570230998597033467340018292205214908314714121908521119812009073840768513407368321778122335622236951612 j.val
  caps := ![cap_adv350B3Span14_39_1,cap_adv350B3Span14_39_2,cap_adv350B3Span14_40_1,cap_adv350B3Span14_39_3,cap_adv350B3Span14_39_4]
  extra := asRow 0 0

private def leaf_adv350B3Span14_42_0 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4322917255929992369425988025721563833307121290798731989248522748598859430852324941267375728447539741449331696179714087397460122500224943912289994147156626005514962907561549454448288609156766154048164865791860299539086911854645459294856620559175814 (-497899419655368813/100000000000000000:ℚ) true)
private def leaf_adv350B3Span14_42_1 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4120215894480906560750136751364453978976496978950639258362877185833418223560583673732212605729301840005154730819602417279989156284141694703159780292307069727108516046858894704362525996419208033263803815220863275169101219759114338921088861897621636 (-47455294641237939/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_42_2 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4170926170289889213885735041452262891304374362309056183774852195946784539720696923669148051738135416648072503077168560242136036733495269623877892959375263583260566381128954301381827605917542886080569687474968685656447391957767688751107795120529538 (-2401967961691477479/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_42_3 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4024046065618726460606862575085511963462364134910991655300867974545905754298729035857763126750578727578128377571811157288797344393396564282683296277858687412189917577150118621664042002835871574555035153916305887990295829748889428628027395245310082 (-9269528366056719/2000000000000000:ℚ) true)
private def leaf_adv350B3Span14_42_4 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 3965217247815330656279147394754856973389529797299695255204912612893935315235076147303813211594579616078649858532886227599414002544546820209915050662280232797770300755327509451362595510490672839077451746307794193442368948963875823431182111543033990 (-1141751776523841387/250000000000000000:ℚ) true)

private def tree_adv350B3Span14_42 : ChartTree 24 5 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B3Span14_42_0)
          (.leaf leaf_adv350B3Span14_42_1))
        (.leaf leaf_adv350B3Span14_42_2))
      (.leaf leaf_adv350B3Span14_42_3))
    (.leaf leaf_adv350B3Span14_42_4)

private theorem support_adv350B3Span14_42 : ∀ j, ((model_adv350B3Span14_42.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_42_0_valid : leaf_adv350B3Span14_42_0.Valid model_adv350B3Span14_42 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_42) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_42_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_42_1_valid : leaf_adv350B3Span14_42_1.Valid model_adv350B3Span14_42 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_42) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_42_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_42_2_valid : leaf_adv350B3Span14_42_2.Valid model_adv350B3Span14_42 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_42) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B3Span14_42_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_42_3_valid : leaf_adv350B3Span14_42_3.Valid model_adv350B3Span14_42 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_42) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_42_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_42_4_valid : leaf_adv350B3Span14_42_4.Valid model_adv350B3Span14_42 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_42) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_42_4 (by decide +kernel)

private theorem valid_adv350B3Span14_42 : tree_adv350B3Span14_42.Valid model_adv350B3Span14_42 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_42_0_valid,leaf_adv350B3Span14_42_1_valid⟩,leaf_adv350B3Span14_42_2_valid⟩,leaf_adv350B3Span14_42_3_valid⟩,leaf_adv350B3Span14_42_4_valid⟩

theorem middlePrimal_replay_adv350B3Span14_42 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_42.orders model_adv350B3Span14_42.signs := by
    simpa only [model_adv350B3Span14_42,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_42.orders model_adv350B3Span14_42.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_42.orders model_adv350B3Span14_42.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_42.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_39_1_valid
    · exact cap_adv350B3Span14_39_2_valid
    · exact cap_adv350B3Span14_40_1_valid
    · exact cap_adv350B3Span14_39_3_valid
    · exact cap_adv350B3Span14_39_4_valid
  have hExtra : model_adv350B3Span14_42.extra.eval (chartPoint p X)≤model_adv350B3Span14_42.extra.bound := by
    simp only [model_adv350B3Span14_42,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_42.signs i (model_adv350B3Span14_42.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_42 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_42,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_42 valid_adv350B3Span14_42
private def model_adv350B3Span14_43 : ChartReplay 64 21 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 1130363097796015464936710065865935417756177395719612160427172102454507833763426905335884159825777011848110690496163363969395122334607369852051729843284756570565814866630187553020898752551335302697715137938919671168562730058424788812366508136229930785465355433706525522553063856700344252326257271982736505065099969197317409895322555160147824971331195394102944245514060410970349187686903313879136394983194307128236046025477861609178479097512873473710801511788749669781778064481455016291609533107579373937687302544247961222777130540606149808728348 j.val
  caps := ![cap_adv350B3Span14_40_1,cap_adv350B3Span14_39_1,cap_adv350B3Span14_39_0,cap_adv350B3Span14_39_2,cap_adv350B3Span14_39_5,cap_adv350B3Span14_39_4]
  extra := asRow 0 0

private def leaf_adv350B3Span14_43_0 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4324188189899671618328071811321909408531663010018907235052477316598795513014108578020809948901461846916325141200659578737985842655083128676313541198448587692692706739249280922515364680781795625622242705319175716175282468526628733419126092349313280 (-2490229011472896454407/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_43_1 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4167637328452459443296251692476754695638100368699017330503200600864722223005947211440837256811000640861848178862213879401857532013827341554735834422157185040886543207454507003622889161641795499627155554573680273943947116025329950480798634189717632 (-960029575136799/200000000000000:ℚ) true)
private def leaf_adv350B3Span14_43_2 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4173792713228879934491790296022148745161669005701039095901179045844393093416655904110280300988557103246178037204933454048939830765233559577288142214818177954616794873213967317817687694874030284588525992599551410673026630521519071890439883726389376 (-300452342531733651/62500000000000000:ℚ) true)
private def leaf_adv350B3Span14_43_3 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4176723956745415728326612756036526595377330807992671201460465342405261217895597700982134578258478292041032302413219033433014735687143800012203660225579790399706865603329142754601853009046748743986034528677054214134086774239133350063374014626807938 (-2405306804711589597/500000000000000000:ℚ) true)

private def tree_adv350B3Span14_43 : ChartTree 21 6 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv350B3Span14_43_0)
        (.leaf leaf_adv350B3Span14_43_1))
      (.leaf leaf_adv350B3Span14_43_2))
    (.leaf leaf_adv350B3Span14_43_3)

private theorem support_adv350B3Span14_43 : ∀ j, ((model_adv350B3Span14_43.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_43_0_valid : leaf_adv350B3Span14_43_0.Valid model_adv350B3Span14_43 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_43) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_43_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_43_1_valid : leaf_adv350B3Span14_43_1.Valid model_adv350B3Span14_43 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_43) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_43_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_43_2_valid : leaf_adv350B3Span14_43_2.Valid model_adv350B3Span14_43 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_43) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv350B3Span14_43_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_43_3_valid : leaf_adv350B3Span14_43_3.Valid model_adv350B3Span14_43 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_43) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_43_3 (by decide +kernel)

private theorem valid_adv350B3Span14_43 : tree_adv350B3Span14_43.Valid model_adv350B3Span14_43 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B3Span14_43_0_valid,leaf_adv350B3Span14_43_1_valid⟩,leaf_adv350B3Span14_43_2_valid⟩,leaf_adv350B3Span14_43_3_valid⟩

theorem middlePrimal_replay_adv350B3Span14_43 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_43.orders model_adv350B3Span14_43.signs := by
    simpa only [model_adv350B3Span14_43,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_43.orders model_adv350B3Span14_43.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_43.orders model_adv350B3Span14_43.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_43.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_40_1_valid
    · exact cap_adv350B3Span14_39_1_valid
    · exact cap_adv350B3Span14_39_0_valid
    · exact cap_adv350B3Span14_39_2_valid
    · exact cap_adv350B3Span14_39_5_valid
    · exact cap_adv350B3Span14_39_4_valid
  have hExtra : model_adv350B3Span14_43.extra.eval (chartPoint p X)≤model_adv350B3Span14_43.extra.bound := by
    simp only [model_adv350B3Span14_43,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_43.signs i (model_adv350B3Span14_43.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_43 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_43,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_43 valid_adv350B3Span14_43
private def model_adv350B3Span14_44 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 2498793453383757613647848881552637306253825654835422707479013939789350588126689376285159721868028341377805447658350095143489358569598889454552937211870179314377278529817629374001891583288924139546249507233403599948566887152458061537721212759012672964869180325900897262619688585229109857529027887233309120228565912012274661815382823885241722439658497289733660826004465387903887265342178667690765751205318736999840943991552090350095667443236897866960350932643365628188 j.val
  caps := ![cap_adv350B3Span14_39_1,cap_adv350B3Span14_40_1,cap_adv350B3Span14_39_2,cap_adv350B3Span14_39_4]
  extra := asRow 0 0

private def leaf_adv350B3Span14_44_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4315559675035799243234339875384599942506303569018927581763242928670415763439625587735291462627484724358774138163406044129416996297024968798839910844292988701296189618474107593379772090367229890461175315440805371105332859153025665632616683523310080 (-1242629986891255563/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_44_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4138780870867819050037602155910923986350841886998868349327058167154615723711018201405187262219525616262214812068053570577023711462138434645270701776718705010140914299660320013903888807406230794299087375016517453180427956050769987900455596465954946 (-2383455955398778803/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_44_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4101387739899346693847970174078815483692967981693428557565239782520167656696832319557167205530647716490964287706172195488027175864615690781065239846112102471837974348980506769567612184588953137673890167836532768216202576324054967848054039808544896 (-147620117333106318099/31250000000000000000:ℚ) true)

private def tree_adv350B3Span14_44 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B3Span14_44_0)
      (.leaf leaf_adv350B3Span14_44_1))
    (.leaf leaf_adv350B3Span14_44_2)

private theorem support_adv350B3Span14_44 : ∀ j, ((model_adv350B3Span14_44.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_44_0_valid : leaf_adv350B3Span14_44_0.Valid model_adv350B3Span14_44 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_44) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B3Span14_44_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_44_1_valid : leaf_adv350B3Span14_44_1.Valid model_adv350B3Span14_44 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_44) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_44_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_44_2_valid : leaf_adv350B3Span14_44_2.Valid model_adv350B3Span14_44 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_44) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_44_2 (by decide +kernel)

private theorem valid_adv350B3Span14_44 : tree_adv350B3Span14_44.Valid model_adv350B3Span14_44 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B3Span14_44_0_valid,leaf_adv350B3Span14_44_1_valid⟩,leaf_adv350B3Span14_44_2_valid⟩

theorem middlePrimal_replay_adv350B3Span14_44 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_44.orders model_adv350B3Span14_44.signs := by
    simpa only [model_adv350B3Span14_44,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_44.orders model_adv350B3Span14_44.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_44.orders model_adv350B3Span14_44.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_44.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_39_1_valid
    · exact cap_adv350B3Span14_40_1_valid
    · exact cap_adv350B3Span14_39_2_valid
    · exact cap_adv350B3Span14_39_4_valid
  have hExtra : model_adv350B3Span14_44.extra.eval (chartPoint p X)≤model_adv350B3Span14_44.extra.bound := by
    simp only [model_adv350B3Span14_44,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_44.signs i (model_adv350B3Span14_44.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_44 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_44,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_44 valid_adv350B3Span14_44
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_39 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_40 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_41 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_42 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_43 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_44 p ha hb X h

#print axioms solution
