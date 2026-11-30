-- Prove2me | solution 1 for Hlawka320.advB1Span2p36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:21:25.333443+00:00
-- url     : https://prove2.me/submissions/b4eff6a1-52ad-4ec9-894d-c5ca2b7d292e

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
private def cap_adv320B1Span2p36_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_0_valid : cap_adv320B1Span2p36_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p36_0_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_1_valid : cap_adv320B1Span2p36_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p36_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_2_valid : cap_adv320B1Span2p36_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p36_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_3_valid : cap_adv320B1Span2p36_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p36_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_4_valid : cap_adv320B1Span2p36_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p36_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_5_valid : cap_adv320B1Span2p36_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p36_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_6_valid : cap_adv320B1Span2p36_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p36_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_7_valid : cap_adv320B1Span2p36_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p36_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_8_valid : cap_adv320B1Span2p36_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p36_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_9_valid : cap_adv320B1Span2p36_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p36_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_10_valid : cap_adv320B1Span2p36_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p36_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1758297070713/2000000000000:ℚ),(7604103/25000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_11_valid : cap_adv320B1Span2p36_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p36_0_12 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1431815290713/2000000000000:ℚ),(6522733/12500000:ℚ),(5014197/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p36_0_12_valid : cap_adv320B1Span2p36_0_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p36_0_12) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span2p36_0 : ChartReplay 64 81 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 48437322217218823797307098411069706803042315233176750686458982948501003588565095407506304738071199888979178966913481895946970782447310540528772913639706206868368000994825092787801459394550259361044162082516677233743016641738784105855161158402644348042633248820881033356198446665914659438308413530044433154034732070289518115912052662060110927507467445808549791415740584316365957326911800925887872119583428039566447251983720408946934541113163565996396181742392721510848401781915359887060087721869826245410037500299223370146796951357197989801873229292023569383198412414970314504375555156832486189652929290013028816844076820100355281883052923978697568226452225439247799115258379544598623709199040719137628185787709620742510676777455195539892188359456965568881590785907130689411077729784242174468171665284277992828877256608669626334803816287300331316105692060617224834475709294363208454220868425130338099435190088836270750898892076811054295042883701345654763795398387439868080109999842381704516168577056079325011575698519397841337234751865859269273703949238650926445845449372100763981342274601527841861507659551777683708679778247139225219390010856340222185158054532369319143902138992688505335449549256823799174051870592507018314418037372321336362484490921026120887347309646734941912930357450672676439311408220788236480543902496272777833242261513161047033908743793292274888338588493256151627875868336815309947417030615325068703736472687389540274709654304695756626702625617937864870871922209050915590431383024897446800281647123521258574762052151565481267615469568611040053218329152391041863084601659877059752386815240332858742848508810830691606430422927163642540067958164194569904155720159054223526197549823927711755266655601363462624952538029418289337248564714580143793173588616688282661581355161829467747464677222045366016538404910552989888548488622264706334446856904596079166114522064824488022886623130932079786100287440809099180413809469644662527335487574485930566933072926793800998260394119651988458039223909646051637352588805863041354565652589689628844642890690551699671542528657794761256588579494 j.val
  caps := ![cap_adv320B1Span2p36_0_0,cap_adv320B1Span2p36_0_1,cap_adv320B1Span2p36_0_2,cap_adv320B1Span2p36_0_3,cap_adv320B1Span2p36_0_4,cap_adv320B1Span2p36_0_5,cap_adv320B1Span2p36_0_6,cap_adv320B1Span2p36_0_7,cap_adv320B1Span2p36_0_8,cap_adv320B1Span2p36_0_9,cap_adv320B1Span2p36_0_10,cap_adv320B1Span2p36_0_11,cap_adv320B1Span2p36_0_12]
  extra := asRow 0 0

private def leaf_adv320B1Span2p36_0_0 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 3547479401483478443971057523490928734099393849117603928972795939955965791124905403059746668694584046806575543638788040812889200696694338113290385424245778148303595607501956908524863659025472355124028893738355330701306708253597610347665282022015106 (-2042935211223113421/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_1 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 3534892169800985905319943197661384021089251297223089797807755971979214245063724074994991384495223503177202374323206554080250700295464561092470876952325710477191317235634244453232313114127712408106821273858794444630501681487516427416141718993244290 (-81427454698572419859/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_2 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 3544955167316662433309206673154540237422952677435691523692675494839729167633841936186405446796721037266383305295510881723342481497937838054814981467091584521846177789784630410924021683526837053116058191054359070489417584035935018311088911940751488 (-2041481510697783201/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_3 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 3433517799392354504992742397073481562928167096808024597605793675508806671303361845043550627789377060068326544023924615710055733546429211126367701256623791553831090380031357957625752113066345874350724418453538592385252378922335555586781130280378498 (-1977306568679535471/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_4 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 3437952341553396643892086845802659767293895308911032349010492592656447037254173476841288195213810993589462208905488873559590200101097238803878973815277163519687603560766356302762307930834080898383962087712710857955365498358794511979132860099666050 (-1979860350807698541/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_5 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 3255390753962363469821683992985252830505080781931843915565125674842717584969442348235533405998941214127832553199325213578951268216501203178183540216107138434202290865311396675607874990745932703559974946781481987953391067319784790600722001047441538 (-937363048761838281/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_6 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 3533616547383658265584604314487074778245803701731275514882386595728608624109847305850024322823656926367457392385503009622157442575023426283570034478418448720489222359921015190924355309467039184712513503955231114692018294408833603822388107542757639 (-2034951783952160529/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_7 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 3531972308793463210635648411353612116466341434422642126473757282883518498408492394750631177251954419156600176998871101727957285708349216592583897007320324736849456672930604562672027735864094668847598385791557178792243810055534248786258091658023041 (-2034004857092381403/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_8 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 3510519483077692709199900861777847582566631949048901627327920673972895129550097389975403428553192804463132728310076083334308276745576951898753200994448937754522208353535584250408740198838715356603323200012150300472095108100932667605528455434928258 (-505412633541066483/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_9 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 3460260626636429508293591713612148842781791871399655315137298957263254633191784813483259732751509443980870339347264455925163579827365487590001314193597162241300709674806724744168352528587674760131774647457254496800816353290540967856555824126480513 (-996353648643548311959/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_10 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 3492428638982661401730716633638841786878712979805022375305757066092614888493197853738702836082876503889652299513320659238001226459843957862763290069500134667729831885883728109749300746389058147710837307849211383009255074669702443310818531785891969 (-502808086738971369/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_11 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 3193147339736842720591190817210776514312827135263715083831092409092224824486395668594823411795119374888130448373518053285442861614894142473639760973740890450371030582680828129013590098899679805047920303468515128925121863477460084348052056507121932 (-406989704679526167/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_12 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 2930723099564795780526494725545523200343132890411514721297148341877084247856030672161289248949477420889569780652219169279519264392094536366888222151013127679691817239233306447281020659573368893184629020810797400514276823112200120589872315779744008 (-1995557180852386371/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_13 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 2905293766976272806742106472794463248251074238966921679408154672407991832291585916850060220261475890911839485296355026022708818561666880450140232178965556278959408265716515017252003610256118082888375449153996882887417822362226480833462770782667018 (-497584560028069881/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p36_0_14 : ReplayLeaf 81 13 := (decodeReplayLeaf 16 2248318398316146083019730339791040212816959911080475781790421857291253604310533503893731176739299121761751435624389819049941520475817223105550354831837307744136205619639721593632150266558726203251406077669963243411224240196164003730358107562541322 (-3988486284184798203/1000000000000000000:ℚ) true)

private def tree_adv320B1Span2p36_0 : ChartTree 81 13 :=
  .split 0 false
    (.split 1 true
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.split 0 true
              (.split 0 false
                (.split 1 false
                  (.leaf leaf_adv320B1Span2p36_0_0)
                  (.leaf leaf_adv320B1Span2p36_0_1))
                (.leaf leaf_adv320B1Span2p36_0_2))
              (.leaf leaf_adv320B1Span2p36_0_3))
            (.leaf leaf_adv320B1Span2p36_0_4))
          (.leaf leaf_adv320B1Span2p36_0_5))
        (.leaf leaf_adv320B1Span2p36_0_6))
      (.leaf leaf_adv320B1Span2p36_0_7))
    (.split 1 false
      (.split 0 true
        (.leaf leaf_adv320B1Span2p36_0_8)
        (.leaf leaf_adv320B1Span2p36_0_9))
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_adv320B1Span2p36_0_10)
            (.leaf leaf_adv320B1Span2p36_0_11))
          (.leaf leaf_adv320B1Span2p36_0_12))
        (.split 1 true
          (.leaf leaf_adv320B1Span2p36_0_13)
          (.leaf leaf_adv320B1Span2p36_0_14))))

private theorem support_adv320B1Span2p36_0 : ∀ j, ((model_adv320B1Span2p36_0.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span2p36_0_0_valid : leaf_adv320B1Span2p36_0_0.Valid model_adv320B1Span2p36_0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span2p36_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_1_valid : leaf_adv320B1Span2p36_0_1.Valid model_adv320B1Span2p36_0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span2p36_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_2_valid : leaf_adv320B1Span2p36_0_2.Valid model_adv320B1Span2p36_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span2p36_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_3_valid : leaf_adv320B1Span2p36_0_3.Valid model_adv320B1Span2p36_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span2p36_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_4_valid : leaf_adv320B1Span2p36_0_4.Valid model_adv320B1Span2p36_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span2p36_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_5_valid : leaf_adv320B1Span2p36_0_5.Valid model_adv320B1Span2p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span2p36_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_6_valid : leaf_adv320B1Span2p36_0_6.Valid model_adv320B1Span2p36_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span2p36_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_7_valid : leaf_adv320B1Span2p36_0_7.Valid model_adv320B1Span2p36_0 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span2p36_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_8_valid : leaf_adv320B1Span2p36_0_8.Valid model_adv320B1Span2p36_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv320B1Span2p36_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_9_valid : leaf_adv320B1Span2p36_0_9.Valid model_adv320B1Span2p36_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span2p36_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_10_valid : leaf_adv320B1Span2p36_0_10.Valid model_adv320B1Span2p36_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv320B1Span2p36_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_11_valid : leaf_adv320B1Span2p36_0_11.Valid model_adv320B1Span2p36_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span2p36_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_12_valid : leaf_adv320B1Span2p36_0_12.Valid model_adv320B1Span2p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span2p36_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_13_valid : leaf_adv320B1Span2p36_0_13.Valid model_adv320B1Span2p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_adv320B1Span2p36_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span2p36_0_14_valid : leaf_adv320B1Span2p36_0_14.Valid model_adv320B1Span2p36_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_adv320B1Span2p36_0_14 (by decide +kernel)

private theorem valid_adv320B1Span2p36_0 : tree_adv320B1Span2p36_0.Valid model_adv320B1Span2p36_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p36_0_0_valid,leaf_adv320B1Span2p36_0_1_valid⟩,leaf_adv320B1Span2p36_0_2_valid⟩,leaf_adv320B1Span2p36_0_3_valid⟩,leaf_adv320B1Span2p36_0_4_valid⟩,leaf_adv320B1Span2p36_0_5_valid⟩,leaf_adv320B1Span2p36_0_6_valid⟩,leaf_adv320B1Span2p36_0_7_valid⟩,⟨⟨leaf_adv320B1Span2p36_0_8_valid,leaf_adv320B1Span2p36_0_9_valid⟩,⟨⟨⟨leaf_adv320B1Span2p36_0_10_valid,leaf_adv320B1Span2p36_0_11_valid⟩,leaf_adv320B1Span2p36_0_12_valid⟩,⟨leaf_adv320B1Span2p36_0_13_valid,leaf_adv320B1Span2p36_0_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span2p36_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p36_0.orders model_adv320B1Span2p36_0.signs := by
    simpa only [model_adv320B1Span2p36_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p36_0.orders model_adv320B1Span2p36_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p36_0.orders model_adv320B1Span2p36_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p36_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p36_0_0_valid
    · exact cap_adv320B1Span2p36_0_1_valid
    · exact cap_adv320B1Span2p36_0_2_valid
    · exact cap_adv320B1Span2p36_0_3_valid
    · exact cap_adv320B1Span2p36_0_4_valid
    · exact cap_adv320B1Span2p36_0_5_valid
    · exact cap_adv320B1Span2p36_0_6_valid
    · exact cap_adv320B1Span2p36_0_7_valid
    · exact cap_adv320B1Span2p36_0_8_valid
    · exact cap_adv320B1Span2p36_0_9_valid
    · exact cap_adv320B1Span2p36_0_10_valid
    · exact cap_adv320B1Span2p36_0_11_valid
    · exact cap_adv320B1Span2p36_0_12_valid
  have hExtra : model_adv320B1Span2p36_0.extra.eval (chartPoint p X)≤model_adv320B1Span2p36_0.extra.bound := by
    simp only [model_adv320B1Span2p36_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p36_0.signs i (model_adv320B1Span2p36_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p36_0 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p36_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p36_0 valid_adv320B1Span2p36_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(131/40 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span2p36_0 p ha hb X h

#print axioms solution
