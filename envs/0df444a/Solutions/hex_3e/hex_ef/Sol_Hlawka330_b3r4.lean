-- Prove2me | solution 1 for Hlawka330.b3r4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:48:20.248132+00:00
-- url     : https://prove2.me/submissions/e962ab0b-9bc7-4bfb-a3c5-133977ca5f33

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

def gridExponentsRelative277d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220396657283, 10220396657286), (10442174609604, 10442174609607), (10665321387936, 10665321387939),
  (10889824820823, 10889824820826), (11115673022997, 11115673023000), (11342854384579, 11342854384582), (11571357560846, 11571357560849),
  (11801171462517, 11801171462520), (12032285246518, 12032285246521), (12264688307213, 12264688307216), (12498370268053, 12498370268056),
  (12733320973632, 12733320973635), (12969530482118, 12969530482121), (13206989058042, 13206989058045), (13445687165407, 13445687165410),
  (13685615461133, 13685615461136), (13926764788775, 13926764788778), (14169126172537, 14169126172540), (14412690811539, 14412690811542),
  (14657450074341, 14657450074344), (14903395493691, 14903395493694), (15150518761507, 15150518761510), (15398811724064, 15398811724067),
  (15648266377379, 15648266377382), (15898874862786, 15898874862789), (16150629462692, 16150629462695), (16403522596503, 16403522596506),
  (16657546816707, 16657546816710), (16912694805113, 16912694805116), (17168959369238, 17168959369241), (17426333438832, 17426333438835),
  (17684810062527, 17684810062530), (17944382404623, 17944382404626), (18205043741985, 18205043741988), (18466787461062, 18466787461065),
  (18729607055002, 18729607055005), (18993496120886, 18993496120889), (19258448357048, 19258448357051), (19524457560498, 19524457560501),
  (19791517624431, 19791517624434), (20059622535821, 20059622535824), (20328766373102, 20328766373105), (20598943303927, 20598943303930),
  (20870147582996, 20870147582999), (21142373549965, 21142373549968), (21415615627421, 21415615627424), (21689868318919, 21689868318922),
  (21965126207089, 21965126207092), (22241383951802, 22241383951805), (22518636288390, 22518636288393), (22796878025929, 22796878025932),
  (23076104045573, 23076104045576), (23356309298937, 23356309298940), (23637488806532, 23637488806535), (23919637656251, 23919637656254),
  (24202751001895, 24202751001898), (24486824061745, 24486824061748), (24771852117180, 24771852117183), (25057830511332, 25057830511335),
  (25344754647782, 25344754647785), (25632619989291, 25632619989294), (25921422056572, 25921422056575), (26211156427097, 26211156427100),
  (26501818733930, 26501818733933)
]

def supportGridRelative277d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative277d80n64[i.val]!⟩

theorem supportGridValidRelative277d80n64 : supportGridRelative277d80n64.Valid (277/197:ℚ) (277/197:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0040_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0040_0_valid : cap_relativeHlawka330Band3Box0040_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0040_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0040_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0040_1_valid : cap_relativeHlawka330Band3Box0040_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0040_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0040_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(967413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0040_2_valid : cap_relativeHlawka330Band3Box0040_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0040_2) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0040_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(967937/100000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0040_3_valid : cap_relativeHlawka330Band3Box0040_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0040_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0040_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(44381/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0040_4_valid : cap_relativeHlawka330Band3Box0040_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0040_4) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0040_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9960506778503/10000000000000:ℚ),(1757301/100000000:ℚ),(1757301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0040_5_valid : cap_relativeHlawka330Band3Box0040_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0040_5) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0040_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(967413/100000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0040_6_valid : cap_relativeHlawka330Band3Box0040_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0040_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0040 : ChartReplay 64 82 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative277d80n64 (by decide) (277/197:ℚ) 39120124706810601169107165506201972862441770769126970664703932482059115677774956819029069153702674611798302404083734030703579687121199463545251967530245635728689093238110521942493509559212159952843514233214574096461816682543374328786580927421729996398901675649358322686566651201161928240801123239443132726553019419218242488390639043486432531004549710670127430443152048418818514316670226996727916093447909032593079004507974077653098529274219144921618314141018887920622726227642286396500598499804915153846855384860454985837636961895676599384511168830795037048342569509825792633405381210974049236002101197295255450182453741212985581542471414024662157795332834450251909534469220511893933417481876856361471945819344898841560078458263258456570720847419210834864847360888877775932827219093830069131482796777905241112230756206699402513545679089778367235803621665905279367670376350539272367176298322184378118079261143096018773954457632411967771519167535722816654058911303646430277852875060640975630979638884745671602751342787458660805337139124704312709856199657960359462483006395696488348254351011923496737576126437135373017076079228278133881053592426508414991587006820569890059466838812374628278316298033976810334324616479701906738450115586978285899958405847434902540517814093460080313937505960937360484964398545313736293623947494383532689600756849791014009960326655859897697371807900901883853532762459156015384915265556663464150816667380606852486537586870412378490989053320567314743398409404499142703892573344809012036296225231601682231668579934801983874040443949002993036760803446059914668075941147975307402480289150379552480711728411793256309069525379394175244596430473990998447883360030548364349459875151284897671502273522116012631116040867750100378837872896697232706898622641106465276441157035271551330629980616939248483006938828778605102607925788095132935973258374112433983544862113929294410730682690668434610840710172159355539944481061574211335700340110321453755327058479536163260939470096316940483058584339728062783383722749906233021982813839637896472434511996642048666418047625690976311156964788006498886955476149281603982 j.val
  caps := ![cap_relativeHlawka330Band3Box0040_0,cap_relativeHlawka330Band3Box0040_1,cap_relativeHlawka330Band3Box0040_2,cap_relativeHlawka330Band3Box0040_3,cap_relativeHlawka330Band3Box0040_4,cap_relativeHlawka330Band3Box0040_5,cap_relativeHlawka330Band3Box0040_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0040_0 : ReplayLeaf 82 7 := (decodeReplayLeaf 16 3918750590160385270968657619714207496083094754856732462030795191864890592142668610521573408653432618494240630288528090284061836613341482860849988665909840072151811337819771455366557744499999491029607824609713569913934542309824000046798981760516352 (-90269768085683319/20000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0040_1 : ReplayLeaf 82 7 := (decodeReplayLeaf 16 3930415760472080345169986351650024539468003406123477712815887733807970245969114025103077761885256126991003133045476465454362815402502247811166355436000952048536093588180504517957576033639045654665614235018745673548524812702763720251037402302218496 (-2263461933749911539/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0040_2 : ReplayLeaf 82 7 := (decodeReplayLeaf 16 3929772140797719240614003971927609594552986854991841402219016893484643952172784739968054822669779126987116888927530895722315550309014967009286501524802814688581684170595890787880741009432907476671541114935527591733608958044379333318344524109414656 (-22630912778287197/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0040_3 : ReplayLeaf 82 7 := (decodeReplayLeaf 16 3930107078288314400590040912647740191315864904932993136323826245919088786752420315082547634084947616720922827415857737242847256069805705367031088826513059700344993494156225890105938990368955291277343972196774308982918835068955516890431077174837379 (-1131642070695341703/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0040_4 : ReplayLeaf 82 7 := (decodeReplayLeaf 16 3929485311989380156119874641328154114570891044253402434893395966211720858059033318381981393276222664845853655155921259745435725252935082806391368787128508091163506238561996116305226639077764902888517186171404849264701065208187130312237491191513347 (-565731524928153609/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0040_5 : ReplayLeaf 82 7 := (decodeReplayLeaf 16 3929330410888472680835799164269801978600677648095088093127979414642809131590973557068578991095797042940038881661911847899498620309244158234158334873246222788674876377488374125276320891250992749490779474483583191458483771674807309844730644874993795 (-2262836880679100337/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0040_6 : ReplayLeaf 82 7 := (decodeReplayLeaf 16 3929149176339941560623303326258990288040848677329766394455297635849271901862818938824476672171744633507352200468652094047030383840360698794355393726944035150135711872486609714025937161637564201130845315955080649870890903619640224635749478356832387 (-565683142514870457/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0040_7 : ReplayLeaf 82 7 := (decodeReplayLeaf 16 3930410290616491008348585453072363017971832500638568881075436808718995563844339401665966418378424873649177353675329699587721449748701712550014629734866894389919689683387798693519548004028348557572813652728650036528675863229589305197016824824168710 (-4526917535745741/1000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0040_8 : ReplayLeaf 82 7 := (decodeReplayLeaf 16 3929709523974685342366332977215405166161471922765727346124443963204926678515579101915339745379446453660115368092212674760117681436067790580635664306432256203895349830663017216091292500561008702631779759617395867073833060826278149597998275353346310 (-2263055212890631059/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0040_9 : ReplayLeaf 82 7 := (decodeReplayLeaf 16 3929645448523494400219527799648795844565490451532370662187568592557980733471909909224522935540257761128078696037974086414032618748814594817529209556240619311178299929142429333140193060500608734784993914351491832347509446313784825595011790323810566 (-2263018314394260141/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0040_10 : ReplayLeaf 82 7 := (decodeReplayLeaf 16 3929417225310756957325634118544557670454677031528215387803134079854116091368955007033148922533121491089849254106878169839410887759571779641390680107777217047605851472814446171111594124112219764421169919557717195686257415407148955500351132273705222 (-2262886891354526109/500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0040 : ChartTree 82 7 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band3Box0040_0)
      (.leaf leaf_relativeHlawka330Band3Box0040_1))
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band3Box0040_2)
      (.split 0 true
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0040_3)
            (.leaf leaf_relativeHlawka330Band3Box0040_4))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0040_5)
            (.leaf leaf_relativeHlawka330Band3Box0040_6)))
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0040_7)
            (.leaf leaf_relativeHlawka330Band3Box0040_8))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0040_9)
            (.leaf leaf_relativeHlawka330Band3Box0040_10)))))

private def supportIndex_relativeHlawka330Band3Box0040 {n : ℕ} (start : ℕ) (h : start+n≤82)
    (j : Fin n) : Fin 82 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0040_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0040.support (supportIndex_relativeHlawka330Band3Box0040 0 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0040_through82 : ∀ j : Fin 18, ((model_relativeHlawka330Band3Box0040.support (supportIndex_relativeHlawka330Band3Box0040 64 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0040 : ∀ j, ((model_relativeHlawka330Band3Box0040.support j).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0040 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0040_through64 a
    rwa [hEq] at hValid
  by_cases ht82 : j.val<82
  · let a : Fin 18 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0040 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0040_through82 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0040_0_valid : leaf_relativeHlawka330Band3Box0040_0.Valid model_relativeHlawka330Band3Box0040 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0040) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0040_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0040_1_valid : leaf_relativeHlawka330Band3Box0040_1.Valid model_relativeHlawka330Band3Box0040 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0040) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0040_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0040_2_valid : leaf_relativeHlawka330Band3Box0040_2.Valid model_relativeHlawka330Band3Box0040 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0040) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0040_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0040_3_valid : leaf_relativeHlawka330Band3Box0040_3.Valid model_relativeHlawka330Band3Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0040_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0040_4_valid : leaf_relativeHlawka330Band3Box0040_4.Valid model_relativeHlawka330Band3Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0040_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0040_5_valid : leaf_relativeHlawka330Band3Box0040_5.Valid model_relativeHlawka330Band3Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0040_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0040_6_valid : leaf_relativeHlawka330Band3Box0040_6.Valid model_relativeHlawka330Band3Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0040_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0040_7_valid : leaf_relativeHlawka330Band3Box0040_7.Valid model_relativeHlawka330Band3Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0040_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0040_8_valid : leaf_relativeHlawka330Band3Box0040_8.Valid model_relativeHlawka330Band3Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0040_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0040_9_valid : leaf_relativeHlawka330Band3Box0040_9.Valid model_relativeHlawka330Band3Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0040_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0040_10_valid : leaf_relativeHlawka330Band3Box0040_10.Valid model_relativeHlawka330Band3Box0040 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0040) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0040_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0040 : tree_relativeHlawka330Band3Box0040.Valid model_relativeHlawka330Band3Box0040 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band3Box0040_0_valid,leaf_relativeHlawka330Band3Box0040_1_valid⟩,⟨leaf_relativeHlawka330Band3Box0040_2_valid,⟨⟨⟨leaf_relativeHlawka330Band3Box0040_3_valid,leaf_relativeHlawka330Band3Box0040_4_valid⟩,⟨leaf_relativeHlawka330Band3Box0040_5_valid,leaf_relativeHlawka330Band3Box0040_6_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0040_7_valid,leaf_relativeHlawka330Band3Box0040_8_valid⟩,⟨leaf_relativeHlawka330Band3Box0040_9_valid,leaf_relativeHlawka330Band3Box0040_10_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0040 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(277/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0040.orders model_relativeHlawka330Band3Box0040.signs := by
    simpa only [model_relativeHlawka330Band3Box0040,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0040.orders model_relativeHlawka330Band3Box0040.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0040.orders model_relativeHlawka330Band3Box0040.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0040.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0040_0_valid
    · exact cap_relativeHlawka330Band3Box0040_1_valid
    · exact cap_relativeHlawka330Band3Box0040_2_valid
    · exact cap_relativeHlawka330Band3Box0040_3_valid
    · exact cap_relativeHlawka330Band3Box0040_4_valid
    · exact cap_relativeHlawka330Band3Box0040_5_valid
    · exact cap_relativeHlawka330Band3Box0040_6_valid
  have hExtra : model_relativeHlawka330Band3Box0040.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0040.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0040,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0040.signs i (model_relativeHlawka330Band3Box0040.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0040 p (69/20 : ℝ) (277/80:ℚ) (277/197:ℚ) supportGridRelative277d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative277d80n64,support_relativeHlawka330Band3Box0040,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0040 valid_relativeHlawka330Band3Box0040
private def cap_relativeHlawka330Band3Box0041_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0041_3_valid : cap_relativeHlawka330Band3Box0041_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0041_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0041_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(44381/25000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0041_4_valid : cap_relativeHlawka330Band3Box0041_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0041_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0041 : ChartReplay 64 65 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative277d80n64 (by decide) (277/197:ℚ) 159671130399105533078815127982539203933616725282894942046224168952937510015513818544617933016649796929650117852815820903483315580822311032156107419101306403782861222576526662790907583089247748040434557288898700437635973064308741387074055988947300582585829598811903867188440751588791602181961211347316269580372017004123587471844298483447711822984569171890333765724061220051327654459315329322255073396751370072742346601457377623286606251751336392963678013984848734570420448616828890574979618639414874651063435337762120315017807653578599967473757043815691751787522904947794096308554636674872494454079361906012665976786704613054303146678886124751332410775109804691039506534067805877089193176847076938287702385150441961001130109715741226139911571505548894906276946549604439128615882323446319446879515542267670413498729418400355686176671901992328449600356168031944815071060136508211675708888419839912541595164572261449776404918296598343566629468677221347701980620224087893501137759663430403465201844887068905489518471163203377931793038363141384212052059042848408511638599006838775863682264619660269410290053052732540435625578166087110943717589150294881701347017728640948521757246094800232056189561594006277041715546233402754771240943938402277873146802168574011232439242347011945387276865932944413167782209224948283389116241758105983217919534886196379154890826153199189502966700606318430044003267962330416233984006012667786595064928371877254378503942048123592151522528252539665309375430498263919609083202029070837037046808263596715995354918852825999304040096964696050068292109534794043238784225774763695541648124955506999467783447139485321388371066834376656966195035695094362027861305627244 j.val
  caps := ![cap_relativeHlawka330Band3Box0040_1,cap_relativeHlawka330Band3Box0040_0,cap_relativeHlawka330Band3Box0040_4,cap_relativeHlawka330Band3Box0041_3,cap_relativeHlawka330Band3Box0041_4,cap_relativeHlawka330Band3Box0040_5,cap_relativeHlawka330Band3Box0040_3,cap_relativeHlawka330Band3Box0040_2,cap_relativeHlawka330Band3Box0040_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0041_0 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3928856278596591160059308778602430656109291816133903346595123331334417947713707040990360040020733987103347756821651793462261587906884544497499677801146638865471562833690294645362899139767286667326534211046707737397176196135873450307819751546273921 (-2262563839641035331/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0041_1 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3930109526699864353390924952168825825175891768303639058723792067541206394251465001900509699731278725600560723604617584535866480982704625552689265583218113206972665000428292217268969867322851745265814967042752170034017769394977994471305178726236418 (-565821408568546023/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0041_2 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3929898650743424460987778883555361100377850589148097086699327346055969667758806072012691066963510376722894352742812780360345717002138310759001034059750148366354128366087560123576432323664800069552275036269945347337280409024886806934838734985593090 (-282895515987633567/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0041_3 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3925071919936617660212695862930166759080546991525943834233745266169274791275349944166020791853753618063007941354489613466161729959986556776571318443778514415021032822695390776826650810328314273597380936323462415905359538724059725212053185355546882 (-141274028976710517/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0041_4 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3930531070237293093900943730815804270799573993524024541022366123098424095716605646022309871617828693361668710782340262904988339324180973827587829586168774938030942409191379876903842696978780880962635366692636318074048547784624698298703561186087042 (-2263528365631477341/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0041_5 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3930060428234216181803436341727602791747924860939894741186948532580710541402381351703221880796411946764447051416082346110496378812642885951212763662879490979246732934822230072724825154218271902079377993335710742622685291081040766495349887239946503 (-1131628656835685457/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0041_6 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3929991924804690605504074903277520384133284897381277383508491028194994322281882191557660021717718067947737284927519901493166571504456430201208639289750386746025151826973950038680443479079740007900365126018721194337645974533318935360587091403571458 (-1131608910098098407/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0041_7 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3929307776105104445736633213623004711445158306135326700614191136848989463374082127086642740066500183980924416004812911421274830729599856700364706012172316584049512018695006348851350506653900023512642274833196058888172522778982929057446168755048578 (-1131411924043653621/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0041_8 : ReplayLeaf 65 9 := (decodeReplayLeaf 16 3927953830565121756606293319896411625214881040781253922659509970613759553539921387816574483186396683389857145641628931670947324665365888653876156201132368993372625811983397931852966324709341223937582461762782514067656352852538431218985943314694407 (-45240883502973321/10000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0041 : ChartTree 65 9 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band3Box0041_0)
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0041_1)
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0041_2)
              (.leaf leaf_relativeHlawka330Band3Box0041_3)))
          (.leaf leaf_relativeHlawka330Band3Box0041_4))
        (.leaf leaf_relativeHlawka330Band3Box0041_5))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0041_6)
          (.leaf leaf_relativeHlawka330Band3Box0041_7))
        (.leaf leaf_relativeHlawka330Band3Box0041_8)))

private def supportIndex_relativeHlawka330Band3Box0041 {n : ℕ} (start : ℕ) (h : start+n≤65)
    (j : Fin n) : Fin 65 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0041_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0041.support (supportIndex_relativeHlawka330Band3Box0041 0 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0041_through65 : ∀ j : Fin 1, ((model_relativeHlawka330Band3Box0041.support (supportIndex_relativeHlawka330Band3Box0041 64 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0041 : ∀ j, ((model_relativeHlawka330Band3Box0041.support j).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0041 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0041_through64 a
    rwa [hEq] at hValid
  by_cases ht65 : j.val<65
  · let a : Fin 1 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0041 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0041_through65 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0041_0_valid : leaf_relativeHlawka330Band3Box0041_0.Valid model_relativeHlawka330Band3Box0041 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0041) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band3Box0041_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0041_1_valid : leaf_relativeHlawka330Band3Box0041_1.Valid model_relativeHlawka330Band3Box0041 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0041) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0041_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0041_2_valid : leaf_relativeHlawka330Band3Box0041_2.Valid model_relativeHlawka330Band3Box0041 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0041_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0041_3_valid : leaf_relativeHlawka330Band3Box0041_3.Valid model_relativeHlawka330Band3Box0041 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0041) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0041_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0041_4_valid : leaf_relativeHlawka330Band3Box0041_4.Valid model_relativeHlawka330Band3Box0041 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0041_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0041_5_valid : leaf_relativeHlawka330Band3Box0041_5.Valid model_relativeHlawka330Band3Box0041 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0041_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0041_6_valid : leaf_relativeHlawka330Band3Box0041_6.Valid model_relativeHlawka330Band3Box0041 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0041_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0041_7_valid : leaf_relativeHlawka330Band3Box0041_7.Valid model_relativeHlawka330Band3Box0041 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0041) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0041_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0041_8_valid : leaf_relativeHlawka330Band3Box0041_8.Valid model_relativeHlawka330Band3Box0041 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0041) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0041_8 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0041 : tree_relativeHlawka330Band3Box0041.Valid model_relativeHlawka330Band3Box0041 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0041_0_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0041_1_valid,⟨leaf_relativeHlawka330Band3Box0041_2_valid,leaf_relativeHlawka330Band3Box0041_3_valid⟩⟩,leaf_relativeHlawka330Band3Box0041_4_valid⟩,leaf_relativeHlawka330Band3Box0041_5_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0041_6_valid,leaf_relativeHlawka330Band3Box0041_7_valid⟩,leaf_relativeHlawka330Band3Box0041_8_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0041 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(277/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0041.orders model_relativeHlawka330Band3Box0041.signs := by
    simpa only [model_relativeHlawka330Band3Box0041,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0041.orders model_relativeHlawka330Band3Box0041.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0041.orders model_relativeHlawka330Band3Box0041.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0041.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0040_1_valid
    · exact cap_relativeHlawka330Band3Box0040_0_valid
    · exact cap_relativeHlawka330Band3Box0040_4_valid
    · exact cap_relativeHlawka330Band3Box0041_3_valid
    · exact cap_relativeHlawka330Band3Box0041_4_valid
    · exact cap_relativeHlawka330Band3Box0040_5_valid
    · exact cap_relativeHlawka330Band3Box0040_3_valid
    · exact cap_relativeHlawka330Band3Box0040_2_valid
    · exact cap_relativeHlawka330Band3Box0040_6_valid
  have hExtra : model_relativeHlawka330Band3Box0041.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0041.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0041,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0041.signs i (model_relativeHlawka330Band3Box0041.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0041 p (69/20 : ℝ) (277/80:ℚ) (277/197:ℚ) supportGridRelative277d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative277d80n64,support_relativeHlawka330Band3Box0041,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0041 valid_relativeHlawka330Band3Box0041
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(277/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0040 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0041 p ha hb X h he ht

#print axioms solution
