-- Prove2me | solution 1 for Hlawka320.advB1Span2p40
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:36:44.005154+00:00
-- url     : https://prove2.me/submissions/aadde4be-f853-45f4-a6c7-e6579640b276

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225701506607, 10225701506610), (10452934532226, 10452934532229), (10681686027537, 10681686027540),
  (10911943248178, 10911943248181), (11143693743223, 11143693743226), (11376925344253, 11376925344256), (11611626154994, 11611626154997),
  (11847784541467, 11847784541470), (12085389122630, 12085389122633), (12324428761483, 12324428761486), (12564892556591, 12564892556594),
  (12806769834023, 12806769834026), (13050050139661, 13050050139664), (13294723231870, 13294723231873), (13540779074502, 13540779074505),
  (13788207830218, 13788207830221), (14036999854103, 14036999854106), (14287145687573, 14287145687576), (14538636052532, 14538636052535),
  (14791461845797, 14791461845800), (15045614133744, 15045614133747), (15301084147195, 15301084147198), (15557863276501, 15557863276504),
  (15815943066841, 15815943066844), (16075315213700, 16075315213703), (16335971558540, 16335971558543), (16597904084630, 16597904084633),
  (16861104913051, 16861104913054), (17125566298847, 17125566298850), (17391280627332, 17391280627335), (17658240410529, 17658240410532),
  (17926438283750, 17926438283753), (18195867002297, 18195867002300), (18466519438290, 18466519438293), (18738388577606, 18738388577609),
  (19011467516930, 19011467516933), (19285749460913, 19285749460916), (19561227719428, 19561227719431), (19837895704921, 19837895704924),
  (20115746929860, 20115746929863), (20394775004261, 20394775004264), (20674973633309, 20674973633312), (20956336615054, 20956336615057),
  (21238857838180, 21238857838183), (21522531279856, 21522531279859), (21807351003652, 21807351003655), (22093311157522, 22093311157525),
  (22380405971857, 22380405971860), (22668629757593, 22668629757596), (22957976904383, 22957976904386), (23248441878828, 23248441878831),
  (23540019222758, 23540019222761), (23832703551568, 23832703551571), (24126489552607, 24126489552610), (24421371983613, 24421371983616),
  (24717345671194, 24717345671197), (25014405509358, 25014405509361), (25312546458081, 25312546458084), (25611763541925, 25611763541928),
  (25912051848687, 25912051848690), (26213406528089, 26213406528092), (26515822790515, 26515822790518), (26819295905769, 26819295905772),
  (27123821201876, 27123821201879)
]

def supportGridAdverse375BLower320B1Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B1Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span2N64 : supportGridAdverse375BLower320B1Span2N64.Valid (131/91:ℚ) (131/91:ℚ) := by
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
private def cap_adv320B1Span2p40_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_0_0_valid : cap_adv320B1Span2p40_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_0_1_valid : cap_adv320B1Span2p40_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_0_2_valid : cap_adv320B1Span2p40_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_0_3_valid : cap_adv320B1Span2p40_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_0_4_valid : cap_adv320B1Span2p40_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_0_5_valid : cap_adv320B1Span2p40_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_0_6_valid : cap_adv320B1Span2p40_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_0_7_valid : cap_adv320B1Span2p40_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_0_8_valid : cap_adv320B1Span2p40_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_0_9_valid : cap_adv320B1Span2p40_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_0_10_valid : cap_adv320B1Span2p40_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span2p40_0 : ChartReplay 64 84 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 3369956308915671507186886368969461084684294988796531416742991166497812085470413035662735758596235554636939678889249402760138852364189891717029806212059276091732965359663854446752919786839730194571101501823298520633078415738724297536075590609131751616772520129256718355158573781557437981139601121401419228790030873974935509142957531672122169117658583464887380694548550268754169609438758150335267213903827584570307897815639163183560636661594409766940263579923897252839633441083271579902766664355426566046776813354187412033986720876335419169198367422083694342592193693655017815185965395167803551033663726830176931586686291674530577183827195285405416127755538123343115653162113545126324662766725017060848024970541094827333465773951754899136719918213868193004072889362522527520032690622673572282358088271838973758180546712450390067465770949921181519790845608044372487630139856582776858239757062347912379724548870994151564169094465913583912126818840355298296128847117075435061799105586768457286920623511016121336133087183785560161574501462050690907868343405825729611943396177012348210501038327378992713492329544101971944149653510126628706747522289210646663610412055391272195590914554148828188398314753407627724518374968502136821303922860109960442486534334923686006382415655263914744210286883966534741230770162233961948164699620725516920547809741279085536846637096756333062707478246271719099829199429795257783880030070039365731107396525449543144993083689843079888436375964931657056489828581669495849937667437430848896630318650647167088698159491286348528401324561525162344906276159827865418134456038666288790060063759020204804131210509451174328881960945663921639636054618836631318655394611886724014178500643195231411561613748632310517663186039130851768789197982891046958460727200225918969733767231397711727163476797943349322535615321801093831298391776124226717027446977548074265400399186933982547322600897869487619174690804507402827757603420555178576662853919289511031396024696794692544523276729962817228608663142988840581310876126705156262749287646533725899743214251806438529170452883783111421398850107628778715474961123749438997585946856885706213901948772059464095634405958560035 j.val
  caps := ![cap_adv320B1Span2p40_0_0,cap_adv320B1Span2p40_0_1,cap_adv320B1Span2p40_0_2,cap_adv320B1Span2p40_0_3,cap_adv320B1Span2p40_0_4,cap_adv320B1Span2p40_0_5,cap_adv320B1Span2p40_0_6,cap_adv320B1Span2p40_0_7,cap_adv320B1Span2p40_0_8,cap_adv320B1Span2p40_0_9,cap_adv320B1Span2p40_0_10]
  extra := asRow 0 0

private def leaf_adv320B1Span2p40_0_0 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3547500082746992788448091819523870923832600898797635322900354660071514863725423591776399079792371915035927678607059779180531702250674057459847135769587721622504228688364947772928408925398466364094330234894669163767375092990454968566422394577600642 (-408589419944173671/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_1 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3533174739333617524695640673447578836425545888114702262180491215920757783571593285149017626326880544787521879326980776259421575764452202136000316279374450631340184619664878460666762351197437847275803506358138517924686208031694516102614235661394048 (-1017348683340274263/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_2 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3546689528289427118570128970290994848737968738484137459053381286547828956762548730476609108716762176427396088198739710210702733187450822409825706984294479216208129253969854821813346224877100041591278359306742850993553979948302054134926440568516738 (-2042480283857802027/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_3 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3445511447555664839694372447176159869624972341709404800619935399306527783661575419547305417236170454023495554541627539579707591013905566341941037701488633057660293322161899156400208781030883820191764554908987509292892398901097671141901201565487234 (-124013346223393089/31250000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_4 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3526481485424232020871922135925323657874163573948746068147273080668994403286666976760201245421091980190645221419258272003375000153946400253039779877637703938256489398887298857772139086638183731968806832444725387821723890829470963087396167480701058 (-2030842806750152853/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_5 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3226015024753762769331466570464788734800707050330547804060295024985143500479740963384237398277118425265663472981073816725901372055717240424607060902511283715648232031262695791639290084895014829766091904835665876955790815175230836376451658597007490 (-1857809110111131621/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_6 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 2946145331352380561409844226309858431557633715730058059827963499173963196845645205791141236158915303000494009602654630338353449903283455241882705079305739447922926709970759554319973379593964670501659024768671174999326604297577099036956232931360898 (-424159198097737053/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_7 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3528763691504679239600660061466700228843359707456164825900579506383842549775802224062834076224487689194174630616749854534116175312973020133886301815758039644935814797566872941215273775103958007203016052865255388457102850460964086297742690381320322 (-2032157091849504303/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_8 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3529994487153104390284764472500464647667317488001756995896913431948350146151157498823230869322658649975644234062048491545688355903470525704407999186441662109012248188091814891170175365096128137215384213018748048098985082550066522440035460297490689 (-406573179108701433/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_9 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3479668064971845473969632495916129353537956344610539352506457637591629071797410922944483784900364394827693704543058853894569680026374616614240144450939370468541719815600163897351391702758571073213922822450123397211283440553858664884623454534623362 (-51048442246093563/12500000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_10 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3526523863781584868589978067120265772292710477544525938626017833796656162392527651673853427414075739094633049123227145251868588106240162588058318666247011202089135339224592196505892329010242325437125559427128457399281344956866868096031380584894594 (-126929203594727427/31250000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_11 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3538516730536952649047893461052005946898044922352450093387175742850340065895675980152832681569564521836243476859366628472922431165012035810456271596374065448330833399635535249368581110910637713952605055570034085603674819342305118203664229248045186 (-127360858945160223/31250000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_12 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3423481265558958719695775920732159659241240381326242035133708534367554027397156879139455368260051946463512788529985632825392730284529709993137935465007628619739912571609913671881449385043046760910977513158544814691804757195085230497083342790557957 (-492881679467437839/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_13 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 1926534295503759661960893258655990693335634296411637947454192426907690254869614821954705517258698096930184800857802300857539085225532019960088855880008132173074971419072315671001038825187184823525149850437904132184316222558371380466980452963143810 (-1011825275263607567211/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_0_14 : ReplayLeaf 84 11 := (decodeReplayLeaf 16 3229270344190507881252656096932746225037688575837402922291679714125058776979149268202201285632807999510798550814841459768550422526369132172563405287085625233892312732500103321052300557413228804802316969963719786203847520165250012888955110176485506 (-248607354156055668351/62500000000000000000:ℚ) true)

private def tree_adv320B1Span2p40_0 : ChartTree 84 11 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.leaf leaf_adv320B1Span2p40_0_0)
                      (.leaf leaf_adv320B1Span2p40_0_1))
                    (.leaf leaf_adv320B1Span2p40_0_2))
                  (.leaf leaf_adv320B1Span2p40_0_3))
                (.leaf leaf_adv320B1Span2p40_0_4))
              (.leaf leaf_adv320B1Span2p40_0_5))
            (.leaf leaf_adv320B1Span2p40_0_6))
          (.leaf leaf_adv320B1Span2p40_0_7))
        (.split 0 false
          (.leaf leaf_adv320B1Span2p40_0_8)
          (.leaf leaf_adv320B1Span2p40_0_9)))
      (.leaf leaf_adv320B1Span2p40_0_10))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv320B1Span2p40_0_11)
        (.split 1 false
          (.leaf leaf_adv320B1Span2p40_0_12)
          (.leaf leaf_adv320B1Span2p40_0_13)))
      (.leaf leaf_adv320B1Span2p40_0_14))

private def supportIndex_adv320B1Span2p40_0 {n : ℕ} (start : ℕ) (h : start+n≤84)
    (j : Fin n) : Fin 84 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B1Span2p40_0_through64 : ∀ j : Fin 64, ((model_adv320B1Span2p40_0.support (supportIndex_adv320B1Span2p40_0 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span2p40_0_through84 : ∀ j : Fin 20, ((model_adv320B1Span2p40_0.support (supportIndex_adv320B1Span2p40_0 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span2p40_0 : ∀ j, ((model_adv320B1Span2p40_0.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B1Span2p40_0 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B1Span2p40_0_through64 a
    rwa [hEq] at hValid
  by_cases ht84 : j.val<84
  · let a : Fin 20 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B1Span2p40_0 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B1Span2p40_0_through84 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B1Span2p40_0_0_valid : leaf_adv320B1Span2p40_0_0.Valid model_adv320B1Span2p40_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span2p40_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_1_valid : leaf_adv320B1Span2p40_0_1.Valid model_adv320B1Span2p40_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span2p40_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_2_valid : leaf_adv320B1Span2p40_0_2.Valid model_adv320B1Span2p40_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span2p40_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_3_valid : leaf_adv320B1Span2p40_0_3.Valid model_adv320B1Span2p40_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span2p40_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_4_valid : leaf_adv320B1Span2p40_0_4.Valid model_adv320B1Span2p40_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span2p40_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_5_valid : leaf_adv320B1Span2p40_0_5.Valid model_adv320B1Span2p40_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span2p40_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_6_valid : leaf_adv320B1Span2p40_0_6.Valid model_adv320B1Span2p40_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv320B1Span2p40_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_7_valid : leaf_adv320B1Span2p40_0_7.Valid model_adv320B1Span2p40_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span2p40_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_8_valid : leaf_adv320B1Span2p40_0_8.Valid model_adv320B1Span2p40_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span2p40_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_9_valid : leaf_adv320B1Span2p40_0_9.Valid model_adv320B1Span2p40_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span2p40_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_10_valid : leaf_adv320B1Span2p40_0_10.Valid model_adv320B1Span2p40_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span2p40_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_11_valid : leaf_adv320B1Span2p40_0_11.Valid model_adv320B1Span2p40_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span2p40_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_12_valid : leaf_adv320B1Span2p40_0_12.Valid model_adv320B1Span2p40_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span2p40_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_13_valid : leaf_adv320B1Span2p40_0_13.Valid model_adv320B1Span2p40_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span2p40_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_0_14_valid : leaf_adv320B1Span2p40_0_14.Valid model_adv320B1Span2p40_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span2p40_0_14 (by decide +kernel)

private theorem valid_adv320B1Span2p40_0 : tree_adv320B1Span2p40_0.Valid model_adv320B1Span2p40_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p40_0_0_valid,leaf_adv320B1Span2p40_0_1_valid⟩,leaf_adv320B1Span2p40_0_2_valid⟩,leaf_adv320B1Span2p40_0_3_valid⟩,leaf_adv320B1Span2p40_0_4_valid⟩,leaf_adv320B1Span2p40_0_5_valid⟩,leaf_adv320B1Span2p40_0_6_valid⟩,leaf_adv320B1Span2p40_0_7_valid⟩,⟨leaf_adv320B1Span2p40_0_8_valid,leaf_adv320B1Span2p40_0_9_valid⟩⟩,leaf_adv320B1Span2p40_0_10_valid⟩,⟨⟨leaf_adv320B1Span2p40_0_11_valid,⟨leaf_adv320B1Span2p40_0_12_valid,leaf_adv320B1Span2p40_0_13_valid⟩⟩,leaf_adv320B1Span2p40_0_14_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span2p40_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p40_0.orders model_adv320B1Span2p40_0.signs := by
    simpa only [model_adv320B1Span2p40_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p40_0.orders model_adv320B1Span2p40_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p40_0.orders model_adv320B1Span2p40_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p40_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p40_0_0_valid
    · exact cap_adv320B1Span2p40_0_1_valid
    · exact cap_adv320B1Span2p40_0_2_valid
    · exact cap_adv320B1Span2p40_0_3_valid
    · exact cap_adv320B1Span2p40_0_4_valid
    · exact cap_adv320B1Span2p40_0_5_valid
    · exact cap_adv320B1Span2p40_0_6_valid
    · exact cap_adv320B1Span2p40_0_7_valid
    · exact cap_adv320B1Span2p40_0_8_valid
    · exact cap_adv320B1Span2p40_0_9_valid
    · exact cap_adv320B1Span2p40_0_10_valid
  have hExtra : model_adv320B1Span2p40_0.extra.eval (chartPoint p X)≤model_adv320B1Span2p40_0.extra.bound := by
    simp only [model_adv320B1Span2p40_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p40_0.signs i (model_adv320B1Span2p40_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p40_0 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p40_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p40_0 valid_adv320B1Span2p40_0
private def cap_adv320B1Span2p40_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_1_0_valid : cap_adv320B1Span2p40_1_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_1_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_1_2_valid : cap_adv320B1Span2p40_1_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_1_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_1_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_1_4_valid : cap_adv320B1Span2p40_1_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_1_4) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_1_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_1_9_valid : cap_adv320B1Span2p40_1_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_1_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_1_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_1_14_valid : cap_adv320B1Span2p40_1_14.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_1_14) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_1_15 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(14375117/50000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_1_15_valid : cap_adv320B1Span2p40_1_15.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_1_15) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p40_1_16 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(2500907/5000000:ℚ),(35111969/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p40_1_16_valid : cap_adv320B1Span2p40_1_16.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p40_1_16) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span2p40_1 : ChartReplay 64 175 17 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 1856144693220632542240817201908882872282719445755522422327294803247275833634985888433641597917761117328759464349210465616582698168587728048605220056904271704989405330409374179790495433941979703296450094195620661314957107684458792273549219076587641951320744430494946010448445241192691049112298595833766325143806409880866930317999655420739970248005451701373890804419553765934056325106437497924898758364305221263979186484232454637903794749365838305273244097466714064288822377169889365134987827085631374902097556168958745611704787605413366048078203558018314824525060335666655726167844316513949272481497134256547127803803396778621190330159669045537440467307606897307413510929564803762012975650322362287457764679705469549882043196256721855438232000205791987977909831994081445288998318849229519158810233438172960576939558017890838666334505525591645914503138361211461534341703276289332765180287159133411268044155949478413023201724849130354161648143033214880697681838588269959115500150978810183340250795548107698713332022310276318264493792565959443376256249349280060504649382862537655617309021111721373523123084472387784627208352890743163797865721072511028678895201433425605697899633161299612131608579788295715151470026386007472766331892467734704890998991513195948277342205446606028392044095375130074212040096880768384800240392267204249046317689653449885345433890401459847098208144981539136230716772887814975206192753272196483203759234929008785506141117175056197722257338949670231712310198787006357127167109293470865638761952522931671827848744517810605270181730539606971475072192179322081369348327624871025775891787751607735701501748559477744924683863578787138499041008514697848886544035980998266504517201327928808679495564667414373077048219788984282365228436794924268615192217506201876884915734465608096634603414481665261257028542870590025942423490015847962095927710841057452297497206017402712561737173847094658103954860836729701385880401042013826273456547748575323468865641637619885572498812339790465096926016554270135210132502647675961836201465803867435552148549393199217786930202696194504356541178587039655553446038262753469275094324660901386124531532443585951274445142182982054962070088307926971462728637169903062148728090065801871562656805639153984786126730447156437474448630453588324664833737300805511472436173234377574334998910284604328509448333651724011367809250332204853474535018712284166505652642414356564731294317357395612765616944263790698679597415180929140736617440065185829120890663106106533125826083484033811406707389883924526603317309450077585098202363717816546152046601652484584903618812557004747047338867678101335253394220221193535601637272687163915597204393571989561441060491876692184798858462562207281001983234022159021685655944697449135973640698988281140064428304803786244793894419538280081777648277133041757332990102430872287633300368378668247226337933586966419564906442207866259952127953444723329306473783313650024006614848956339095729127662186189742695203066503626007322172575662956916122021346681595148083743520255877232312944485191641097853662725195603805750824339520293266029749380415439468455569712083960439093290635196714013039915694399026818065562735749021795503707603924043085271425494287909893608896575788458957581332163882041230874867928476364277432739693145029978215356183449705952946439449232045150883282669622204468799559400237026803440197810288861040126467409801638452146779901759259349363306963783705408335420172681102704675450928023733972710850499675728601586282347574719741179948749715805935054294392266495092259321135836304414034597880603418521043085150058777172118560946307449563378415398635636894063970712169877203308559480191858182588880567498094453149336762520571211217992798144556091395296617205448720024933765751097859952949249990233950228168026363924821927904092886180921472744895169243771151509979065912832372695405706861124210023054712102424507003499122213750446700596979974195426203539896679097612159445388463956203886541481022549227470231248684368138124873297960984465465903431197774443115503553236368862895131084663968179815449035126878193594967394843954210608499343951528465445907580795070711986955582094467446382770973105615641370804617068422331038226826575433219177528977601808246260694396587797184516752819684641254860562000080544507366501535538056450724795921871226517689398154587038515170347202117728212359680549293160488470204443068958811679485013309440882050256350933775371461261611134076717623579368478214671721149358006231345471903181851219212227066074754664051462372609890976 j.val
  caps := ![cap_adv320B1Span2p40_1_0,cap_adv320B1Span2p40_0_0,cap_adv320B1Span2p40_1_2,cap_adv320B1Span2p40_0_2,cap_adv320B1Span2p40_1_4,cap_adv320B1Span2p40_0_3,cap_adv320B1Span2p40_0_1,cap_adv320B1Span2p40_0_4,cap_adv320B1Span2p40_0_9,cap_adv320B1Span2p40_1_9,cap_adv320B1Span2p40_0_5,cap_adv320B1Span2p40_0_8,cap_adv320B1Span2p40_0_6,cap_adv320B1Span2p40_0_10,cap_adv320B1Span2p40_1_14,cap_adv320B1Span2p40_1_15,cap_adv320B1Span2p40_1_16]
  extra := asRow 0 0

private def leaf_adv320B1Span2p40_1_0 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3544112601180432864916530652588262801704430240641592964037484942086087933528022284099881823560964330114090169852682641869967162493059800083642704143248791714008583334467951981480533610954349675131682007773362863245776566107423658042903125385511168 (-2040996270449403579/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_1 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3474272156620557078995569423636575769342303863056773385373536460147713382506742728000045573060998525306777375766316063905356533477432380243623520072185189207253078685162166262380115474385053490941600361480350943302230877036801575981594630976647298 (-200077634428027047/50000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_2 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3525718544757226255268309307794246902193538714770681535793030634722590053095130041127352532821643006669615867749283187497555684981782893639618136292985469972461434561870201821906973779503722139163212516336750365697538320273811585033872859388412160 (-2030403447105268521/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_3 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3496182079935088655194415190987233773792985473779877778014512169081510497527582708549303921923744684015090823145995870884449641996075578902571921075740252573871890924146558351697968242401610487321520160984438752843362411735411766444238605289541760 (-40267877349556299/10000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_4 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3520050706442347273626573390895668871049162599976417988593421971810083128413761514013549186975736155736378197497053792031997882033805303246304458515852802941827798948148629361955475035270888831855230766903628984765653508127638276253980527293849862 (-50678486186652677781/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_5 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3479489956055080076205050986401022177037203085257878402043800685787200362306602614274607622522404479941188295696489239336555119547124046842451061338075550451977825667877611817563231283706809333555274648045602497492594482013555882367226927009464582 (-2003781148789916079/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_6 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3357354931085127958466386051365410287177821953963337762467390632591806285021227703471384151689407237964056873014479479691080409625532195444816179315622611978499401550498827591250475149488787816220936429637833912223644953194946670235488387750940802 (-966722805671639697/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_7 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3446826817590275010947560604673544774754772028704715432804279227679673705134048389722222323490148896712204375020881847378759136917097188198197002736914482089908276837337974082119586038787190126296546775850597012199168805884205785674761780135690505 (-496242745841632233/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_8 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3459231720753118730851232689170334083118447037101332831247514511875081444241374373350040098131814313424163107861765184981964742998474936934029493922855122428539314308686957709932210578758681983468397049150597263089839058787029527686075174860587273 (-1992114785962981797/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_9 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3493197075552188246049279013378416535409038146681691805837805870351900508529434187418097089256042096765061048470956404900168839801619282565609888867043316624542194424379668126463995248037406618564410648239199031462960084418354393885155366864650505 (-402334976901433197/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_10 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3459153371583531873528495582478840503228757927436772436045917927395210753937063520597556615085192934933735547126940601540391004823603786923006596822730524037157279746238225520130686598812419574107034936373850741364614622260557549603622578487017600 (-498017412068226369/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_11 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3448650076739834590070355432595630772543200573790900471216791605056196872245813160408511704026820952960462451798146331243106540444404536106209931960496466923553555962023518306898303604675090488813354492183804243549072459945687518639031742496026893 (-1986021001288459267791/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_12 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3376976110539436722768919362495319555662928313396615985575738211107072023822887273480371321411172006123577196096221350249762980182520266625511079944354229375240638365684369028517056671317985686366062963108178621965205500097535447045307708492824845 (-486186279674811843303/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_13 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3517918973484473016145220280606096518894545078106274633444191430906192443295010452350502201501832090114438753748687943218147623243192440872676021831911328441904273839667651464237204969974021052685163016657816513735134920913893346806894914779185414 (-2025911798833753671/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_14 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3440280624655452291209208490001108114266447487828902519012588758997758185127567659793688409836292286071136950375509533743652164264669575859556108207693990875345735008618731915303213104605810439495911074164661581846239144349058228128852280562655361 (-619125362233941/156250000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_15 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3471027594566471466302874695670394701436662898346287278838211127890965024239625348528582439041042104623837524547668948872468532323737394543714820622315123208502838988161518359157653177939410458929113362782896429964819199458303990039542502982914177 (-999453921396764481/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_16 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3051094695186564615339367263560504710866106631104694074033820563374695784731968902919180832446974687345844134699091621329389836072770653753477499995761894959673153317223959323321918861509897734642590262746535851374382348807617205491975329465729289 (-2021601592773230703/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_17 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3469735406300786991420980112256243558980493038773843508201518779114030287417395474066009149130769849453557191150627185903683905741001142561853283017068302972571480950203075287764675395749155338707381450547065070033774796209674044819685722705592582 (-399632743324585318227/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_18 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3434245055763372359715401727481382030440158292164846145343939091686538312671568978072532665365709109644359827897141006991013522141171092761531646486894712599606788600569967727368542149103716956693752838034487923756431446019393156347000410373832833 (-1977725387882200062387/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_19 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3546202138109473981071000863446862776145481861316595125251316670571995142868141081496228959663228663614647847604269098093985047942725191937548470331551390744496580821220266538126564590262119689944995040074825685492261967639370908922983188367868035 (-2042199595234526391/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_20 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3379832964019954896199689598521610261240215967506349964038074105369795642597217474832627768196968184253875629852328004074679945526084631478012860269944808619711599491788022171523760577554904638545347180040864582297679484893295999054087864368009345 (-1000248673011544767/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_21 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 2613079078354218212059985650934464010679259665436556312014840580069448157658168380700180802790770913123160466657227407694167254688153339193549324129043986611473148882488964013700511353962822619512990957549704275963718138028310331183871104439501072 (-507399292669839452097/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_22 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 2449105987529132436070609368265329119755159786179706390249476203615003109093987017339162339394051031615658869840599453856042232741043015636323517891495071524430879338711844004776950225484057455006190779510752211130259331091988634363101869464838413 (-126162014100462642393/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_23 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 2740234597253500452549356843001372715300435374760911441616608500142267060193358501446443133030716655182680540957577828543449502908874506924992666611135149771135147688377571233427275231354186133612541555583856644184926136597157067806449667723206925 (-50613383769304498977/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_24 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 2404850636207422843445591052374709802688568254206079671875319202523096628723666327017946824163195832538699404860789307933398964325369433534044359940767198802701513146177242573937812816639716673802802063796157202084357114301623288155652433876300045 (-50496529172321650167/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_25 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 2781318161647395633302841017962543853497752510375829773961478648633909445866661263388538278957245571509424868248385747381535678929065912253740405760280477558028610799730256714507385521808011019407769023237231171253884586668677210206890606040858753 (-2030926579397281647/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_26 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 2621094943345137696809148143937953179518059027174824130213429551479315894452795680950325862393855137655576357675974549970364431002324043940920656228026249727259481430099906326806265044037395110749650632000774079904057930131258280988889974116970768 (-81658227629504644197/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_27 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 3156246157161315143778568705250687038456366800396221042675487666544504214628117865825117249294018802483383500373263152496161675083604161686515563737155328729013758105238423692911946710338206649781053351381238866174307608421410379612276433969373453 (-201717086637344674203/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_28 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 2341972822921248271769567483622876543930546560130314075328796386099620404043090121794641730713965747097931802670892568504279981236703811364962646421434802206010565324424314706489945436736275689547271285186187377952343746923652496407956257505509645 (-102140360409381754749/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_29 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 2188477995838805660717470620089909022421836749104351893757103078329035483409890429053264914152802934374244700762262766512778515920158207718444192155556293121944378592295965271279275341569149490649536261477455013612261461236839100797503203585483021 (-2026071664732470678111/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p40_1_30 : ReplayLeaf 175 17 := (decodeReplayLeaf 16 2188477995838805660717459052928734153562969245554534223601374791183412729298097657183224199919201970505534750350721961088095003223397528583190675240779166668582398324875476310652685941766975672155334338839991972300185814125659687189619541174046989 (-10130357942313679203/2500000000000000000:ℚ) true)

private def tree_adv320B1Span2p40_1 : ChartTree 175 17 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 true
                (.split 1 false
                  (.split 0 false
                    (.split 2 false
                      (.split 1 true
                        (.leaf leaf_adv320B1Span2p40_1_0)
                        (.leaf leaf_adv320B1Span2p40_1_1))
                      (.leaf leaf_adv320B1Span2p40_1_2))
                    (.leaf leaf_adv320B1Span2p40_1_3))
                  (.leaf leaf_adv320B1Span2p40_1_4))
                (.leaf leaf_adv320B1Span2p40_1_5))
              (.leaf leaf_adv320B1Span2p40_1_6))
            (.leaf leaf_adv320B1Span2p40_1_7))
          (.leaf leaf_adv320B1Span2p40_1_8))
        (.leaf leaf_adv320B1Span2p40_1_9))
      (.split 0 true
        (.leaf leaf_adv320B1Span2p40_1_10)
        (.split 2 true
          (.leaf leaf_adv320B1Span2p40_1_11)
          (.leaf leaf_adv320B1Span2p40_1_12))))
    (.split 0 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.leaf leaf_adv320B1Span2p40_1_13)
            (.leaf leaf_adv320B1Span2p40_1_14))
          (.split 1 false
            (.leaf leaf_adv320B1Span2p40_1_15)
            (.leaf leaf_adv320B1Span2p40_1_16)))
        (.split 0 true
          (.leaf leaf_adv320B1Span2p40_1_17)
          (.leaf leaf_adv320B1Span2p40_1_18)))
      (.split 0 true
        (.leaf leaf_adv320B1Span2p40_1_19)
        (.split 2 true
          (.split 1 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_adv320B1Span2p40_1_20)
                (.leaf leaf_adv320B1Span2p40_1_21))
              (.leaf leaf_adv320B1Span2p40_1_22))
            (.split 1 true
              (.leaf leaf_adv320B1Span2p40_1_23)
              (.leaf leaf_adv320B1Span2p40_1_24)))
          (.split 1 true
            (.split 1 false
              (.split 0 false
                (.leaf leaf_adv320B1Span2p40_1_25)
                (.leaf leaf_adv320B1Span2p40_1_26))
              (.split 2 false
                (.leaf leaf_adv320B1Span2p40_1_27)
                (.leaf leaf_adv320B1Span2p40_1_28)))
            (.split 1 false
              (.leaf leaf_adv320B1Span2p40_1_29)
              (.leaf leaf_adv320B1Span2p40_1_30))))))

private def supportIndex_adv320B1Span2p40_1 {n : ℕ} (start : ℕ) (h : start+n≤175)
    (j : Fin n) : Fin 175 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B1Span2p40_1_through64 : ∀ j : Fin 64, ((model_adv320B1Span2p40_1.support (supportIndex_adv320B1Span2p40_1 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span2p40_1_through128 : ∀ j : Fin 64, ((model_adv320B1Span2p40_1.support (supportIndex_adv320B1Span2p40_1 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span2p40_1_through175 : ∀ j : Fin 47, ((model_adv320B1Span2p40_1.support (supportIndex_adv320B1Span2p40_1 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span2p40_1 : ∀ j, ((model_adv320B1Span2p40_1.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B1Span2p40_1 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B1Span2p40_1_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B1Span2p40_1 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B1Span2p40_1_through128 a
    rwa [hEq] at hValid
  by_cases ht175 : j.val<175
  · let a : Fin 47 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B1Span2p40_1 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B1Span2p40_1_through175 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B1Span2p40_1_0_valid : leaf_adv320B1Span2p40_1_0.Valid model_adv320B1Span2p40_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) leaf_adv320B1Span2p40_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_1_valid : leaf_adv320B1Span2p40_1_1.Valid model_adv320B1Span2p40_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span2p40_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_2_valid : leaf_adv320B1Span2p40_1_2.Valid model_adv320B1Span2p40_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span2p40_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_3_valid : leaf_adv320B1Span2p40_1_3.Valid model_adv320B1Span2p40_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span2p40_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_4_valid : leaf_adv320B1Span2p40_1_4.Valid model_adv320B1Span2p40_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span2p40_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_5_valid : leaf_adv320B1Span2p40_1_5.Valid model_adv320B1Span2p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span2p40_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_6_valid : leaf_adv320B1Span2p40_1_6.Valid model_adv320B1Span2p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span2p40_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_7_valid : leaf_adv320B1Span2p40_1_7.Valid model_adv320B1Span2p40_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span2p40_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_8_valid : leaf_adv320B1Span2p40_1_8.Valid model_adv320B1Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span2p40_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_9_valid : leaf_adv320B1Span2p40_1_9.Valid model_adv320B1Span2p40_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span2p40_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_10_valid : leaf_adv320B1Span2p40_1_10.Valid model_adv320B1Span2p40_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span2p40_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_11_valid : leaf_adv320B1Span2p40_1_11.Valid model_adv320B1Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv320B1Span2p40_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_12_valid : leaf_adv320B1Span2p40_1_12.Valid model_adv320B1Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv320B1Span2p40_1_12 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_13_valid : leaf_adv320B1Span2p40_1_13.Valid model_adv320B1Span2p40_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span2p40_1_13 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_14_valid : leaf_adv320B1Span2p40_1_14.Valid model_adv320B1Span2p40_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span2p40_1_14 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_15_valid : leaf_adv320B1Span2p40_1_15.Valid model_adv320B1Span2p40_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false) leaf_adv320B1Span2p40_1_15 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_16_valid : leaf_adv320B1Span2p40_1_16.Valid model_adv320B1Span2p40_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true) leaf_adv320B1Span2p40_1_16 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_17_valid : leaf_adv320B1Span2p40_1_17.Valid model_adv320B1Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_adv320B1Span2p40_1_17 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_18_valid : leaf_adv320B1Span2p40_1_18.Valid model_adv320B1Span2p40_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv320B1Span2p40_1_18 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_19_valid : leaf_adv320B1Span2p40_1_19.Valid model_adv320B1Span2p40_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span2p40_1_19 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_20_valid : leaf_adv320B1Span2p40_1_20.Valid model_adv320B1Span2p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv320B1Span2p40_1_20 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_21_valid : leaf_adv320B1Span2p40_1_21.Valid model_adv320B1Span2p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span2p40_1_21 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_22_valid : leaf_adv320B1Span2p40_1_22.Valid model_adv320B1Span2p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span2p40_1_22 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_23_valid : leaf_adv320B1Span2p40_1_23.Valid model_adv320B1Span2p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span2p40_1_23 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_24_valid : leaf_adv320B1Span2p40_1_24.Valid model_adv320B1Span2p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_adv320B1Span2p40_1_24 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_25_valid : leaf_adv320B1Span2p40_1_25.Valid model_adv320B1Span2p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span2p40_1_25 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_26_valid : leaf_adv320B1Span2p40_1_26.Valid model_adv320B1Span2p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span2p40_1_26 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_27_valid : leaf_adv320B1Span2p40_1_27.Valid model_adv320B1Span2p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B1Span2p40_1_27 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_28_valid : leaf_adv320B1Span2p40_1_28.Valid model_adv320B1Span2p40_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_adv320B1Span2p40_1_28 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_29_valid : leaf_adv320B1Span2p40_1_29.Valid model_adv320B1Span2p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false false) leaf_adv320B1Span2p40_1_29 (by decide +kernel)
private theorem leaf_adv320B1Span2p40_1_30_valid : leaf_adv320B1Span2p40_1_30.Valid model_adv320B1Span2p40_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p40_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 1 false true) leaf_adv320B1Span2p40_1_30 (by decide +kernel)

private theorem valid_adv320B1Span2p40_1 : tree_adv320B1Span2p40_1.Valid model_adv320B1Span2p40_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p40_1_0_valid,leaf_adv320B1Span2p40_1_1_valid⟩,leaf_adv320B1Span2p40_1_2_valid⟩,leaf_adv320B1Span2p40_1_3_valid⟩,leaf_adv320B1Span2p40_1_4_valid⟩,leaf_adv320B1Span2p40_1_5_valid⟩,leaf_adv320B1Span2p40_1_6_valid⟩,leaf_adv320B1Span2p40_1_7_valid⟩,leaf_adv320B1Span2p40_1_8_valid⟩,leaf_adv320B1Span2p40_1_9_valid⟩,⟨leaf_adv320B1Span2p40_1_10_valid,⟨leaf_adv320B1Span2p40_1_11_valid,leaf_adv320B1Span2p40_1_12_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv320B1Span2p40_1_13_valid,leaf_adv320B1Span2p40_1_14_valid⟩,⟨leaf_adv320B1Span2p40_1_15_valid,leaf_adv320B1Span2p40_1_16_valid⟩⟩,⟨leaf_adv320B1Span2p40_1_17_valid,leaf_adv320B1Span2p40_1_18_valid⟩⟩,⟨leaf_adv320B1Span2p40_1_19_valid,⟨⟨⟨⟨leaf_adv320B1Span2p40_1_20_valid,leaf_adv320B1Span2p40_1_21_valid⟩,leaf_adv320B1Span2p40_1_22_valid⟩,⟨leaf_adv320B1Span2p40_1_23_valid,leaf_adv320B1Span2p40_1_24_valid⟩⟩,⟨⟨⟨leaf_adv320B1Span2p40_1_25_valid,leaf_adv320B1Span2p40_1_26_valid⟩,⟨leaf_adv320B1Span2p40_1_27_valid,leaf_adv320B1Span2p40_1_28_valid⟩⟩,⟨leaf_adv320B1Span2p40_1_29_valid,leaf_adv320B1Span2p40_1_30_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span2p40_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p40_1.orders model_adv320B1Span2p40_1.signs := by
    simpa only [model_adv320B1Span2p40_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p40_1.orders model_adv320B1Span2p40_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p40_1.orders model_adv320B1Span2p40_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p40_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p40_1_0_valid
    · exact cap_adv320B1Span2p40_0_0_valid
    · exact cap_adv320B1Span2p40_1_2_valid
    · exact cap_adv320B1Span2p40_0_2_valid
    · exact cap_adv320B1Span2p40_1_4_valid
    · exact cap_adv320B1Span2p40_0_3_valid
    · exact cap_adv320B1Span2p40_0_1_valid
    · exact cap_adv320B1Span2p40_0_4_valid
    · exact cap_adv320B1Span2p40_0_9_valid
    · exact cap_adv320B1Span2p40_1_9_valid
    · exact cap_adv320B1Span2p40_0_5_valid
    · exact cap_adv320B1Span2p40_0_8_valid
    · exact cap_adv320B1Span2p40_0_6_valid
    · exact cap_adv320B1Span2p40_0_10_valid
    · exact cap_adv320B1Span2p40_1_14_valid
    · exact cap_adv320B1Span2p40_1_15_valid
    · exact cap_adv320B1Span2p40_1_16_valid
  have hExtra : model_adv320B1Span2p40_1.extra.eval (chartPoint p X)≤model_adv320B1Span2p40_1.extra.bound := by
    simp only [model_adv320B1Span2p40_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p40_1.signs i (model_adv320B1Span2p40_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p40_1 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p40_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p40_1 valid_adv320B1Span2p40_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(131/40 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,false,true],![true,true,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span2p40_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span2p40_1 p ha hb X h

#print axioms solution
