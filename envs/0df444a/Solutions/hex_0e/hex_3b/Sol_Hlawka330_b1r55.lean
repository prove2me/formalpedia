-- Prove2me | solution 1 for Hlawka330.b1r55
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:50:42.508963+00:00
-- url     : https://prove2.me/submissions/166bca39-e48d-4cb9-8859-a5e49f8c1f46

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

def gridExponentsRelative271d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222418285679, 10222418285682), (10446274466941, 10446274466944), (10671555841398, 10671555841401),
  (10898250007401, 10898250007404), (11126344852597, 11126344852600), (11355828543061, 11355828543064), (11586689513006, 11586689513009),
  (11818916455000, 11818916455003), (12052498310677, 12052498310680), (12287424261904, 12287424261907), (12523683722377, 12523683722380),
  (12761266329617, 12761266329620), (13000161937351, 13000161937354), (13240360608238, 13240360608241), (13481852606939, 13481852606942),
  (13724628393501, 13724628393504), (13968678617029, 13968678617032), (14213994109652, 14213994109655), (14460565880741, 14460565880744),
  (14708385111387, 14708385111390), (14957443149108, 14957443149111), (15207731502783, 15207731502786), (15459241837798, 15459241837801),
  (15711965971387, 15711965971390), (15965895868171, 15965895868174), (16221023635873, 16221023635876), (16477341521202, 16477341521205),
  (16734841905901, 16734841905904), (16993517302951, 16993517302954), (17253360352920, 17253360352923), (17514363820452, 17514363820455),
  (17776520590885, 17776520590888), (18039823667003, 18039823667006), (18304266165900, 18304266165903), (18569841315965, 18569841315968),
  (18836542453972, 18836542453975), (19104363022279, 19104363022282), (19373296566121, 19373296566124), (19643336731003, 19643336731006),
  (19914477260181, 19914477260184), (20186711992231, 20186711992234), (20460034858703, 20460034858706), (20734439881847, 20734439881850),
  (21009921172429, 21009921172432), (21286472927602, 21286472927605), (21564089428864, 21564089428867), (21842765040071, 21842765040074),
  (22122494205517, 22122494205520), (22403271448081, 22403271448084), (22685091367424, 22685091367427), (22967948638251, 22967948638254),
  (23251838008620, 23251838008623), (23536754298311, 23536754298314), (23822692397236, 23822692397239), (24109647263905, 24109647263908),
  (24397613923935, 24397613923938), (24686587468604, 24686587468607), (24976563053448, 24976563053451), (25267535896897, 25267535896900),
  (25559501278957, 25559501278960), (25852454539921, 25852454539924), (26146391079126, 26146391079129), (26441306353741, 26441306353744),
  (26737195877585, 26737195877588)
]

def supportGridRelative271d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative271d80n64[i.val]!⟩

theorem supportGridValidRelative271d80n64 : supportGridRelative271d80n64.Valid (271/191:ℚ) (271/191:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (27/8 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (455975716821/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (78377701891/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2455975716821/2000000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2455975716821/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(27/8:ℚ)) ⟨2455975716821, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (553897304877/400000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(553897304877/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(27/8:ℚ)) ⟨553897304877, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (27/8 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(13864681/11306250:ℚ),(54502873/25125000:ℚ),(720403/1000000:ℚ),(455975716821/2000000000000:ℚ),(78377701891/500000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0550_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(212203/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0550_0_valid : cap_relativeHlawka330Band1Box0550_0.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0550_0) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0550_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(212069/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0550_1_valid : cap_relativeHlawka330Band1Box0550_1.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0550_1) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0550_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(247859/12500000:ℚ),(212069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0550_2_valid : cap_relativeHlawka330Band1Box0550_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0550_2) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0550_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(212203/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0550_3_valid : cap_relativeHlawka330Band1Box0550_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0550_3) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0550_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0550_4_valid : cap_relativeHlawka330Band1Box0550_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0550_4) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0550_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(1096849/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0550_5_valid : cap_relativeHlawka330Band1Box0550_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0550_5) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0550_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0550_6_valid : cap_relativeHlawka330Band1Box0550_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0550_6) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0550_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9955762673881/10000000000000:ℚ),(1981629/100000000:ℚ),(1981629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0550_7_valid : cap_relativeHlawka330Band1Box0550_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0550_7) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0550_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(247859/12500000:ℚ),(1096849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0550_8_valid : cap_relativeHlawka330Band1Box0550_8.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0550_8) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0550 : ChartReplay 64 84 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n64 (by decide) (271/191:ℚ) 243129343816655862729582110598548125936397729114928428265567232394005764165998306724562638436655762257129682560864412442453297967242504817659682465281401736317907917418876953093408067083772166415940937820544250948127695726053267796925122713254178247754588891424617053129246837358643423440983252333071000348609925716194200394039639276254885102249370058348155614441107011789468507425042423355434140284651206758414528468237117110123495170897997532573084889115751050621047996188058315932329932220934131754296564866113946119215086340668008038639428786095845661186586243527586445531047124603085388754132047206933703080604613402153258539318809672696397680250421393384084315190105067390506344858741383371125243021018600910056361547453508616792624898502815572576223183344448410307752347915522781618354205496804889247513677550444482595649530780321905488818689675034336941695433963977989330422125071853087531500004623640948107256027452503863761869378360599609270046107519988626423864970341697921634191319389315546551791188617371747948523338041797324834428740030613513882941209916786151110460723788986234771135976908227215456283632075424011073761791293774836226180536603868228029281738468414964101580598083549956648598614410954472414217567582817533789221262937254574763270267069356752051127686584400085809930766995581886185442039513900525112990056138543379122360755781400238384569875110391345071627540253337057882467379388947116570639125130561253259266614498265552194989730154312075829925308935567733256637069069861844261752332948061279912686993650409254845302027956459368161438350118858310596101230517565632143489122279529664871158776506104605921012584768397327279726036563106483988379300403868907419650425071256538300175399046956113439974198734760981230662410141204871984817767286486851138056091674950180254642298991761976836776718160692294450063695882084915695732345740492187440801532217764781458984532734689090507175140050164860400617949613441684612665796281744095120726166293535536822784675990001994587796577600641709996692087148235116362983082731873466689045685503203080365056288009491058711989924593647327592440373576275971708351683064403623132282151943285575570276292373087913407 j.val
  caps := ![cap_relativeHlawka330Band1Box0550_0,cap_relativeHlawka330Band1Box0550_1,cap_relativeHlawka330Band1Box0550_2,cap_relativeHlawka330Band1Box0550_3,cap_relativeHlawka330Band1Box0550_4,cap_relativeHlawka330Band1Box0550_5,cap_relativeHlawka330Band1Box0550_6,cap_relativeHlawka330Band1Box0550_7,cap_relativeHlawka330Band1Box0550_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0550_0 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3782148005531731704451353081307615060295151347042993529494819212898319032759247185864966205464123123238542756288582070457407241353639438559987642996789122431237575266192842154429288806001394620458392600276346735019007681861036223319300175727898880 (-437793476625114122996803/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_1 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3782147745062417920081987664257541083111810944012194541686418220643651762200105680631770444418210633618159812089916576402862836747849998310715189124169908583959829404199936972396757311460385566398250727727347451606354189605012955421223075527995648 (-437793449319144905371489/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_2 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3783362808364290224540464417350353190109360693126900331941708308366680382301592535359836112229177111668032585092670029204470931996107771935583354116664678370807801144411489823159102661073192598136489973150365376233524515063704541232526499232510080 (-109483525435010658922207/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_3 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3782634327787497985912089201879474971282880813765240793837110159384944075651088670256814023618434990140900592395537409939680781244534638088054363834645209884614140452343081513873814435722574913172573905158294501044259151937842192221349503181467908 (-218924885299073450448227/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_4 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3782882164339563537981997778301641015055562990963156027914360884562508404294283740173494682546974097382056347002999449009420324707636467293964855450649420225515747629401380475532259376921219136473572376650113425686768682328543158310071676781932800 (-437878459045760352968809/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_5 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3782488438924847499088397327977522789256246216789169919085621633683815658998651864463294374307138725249457318918651138337709630456426989906409930413814728709536480616777812328465269046842307810476758983033756737756744907839783192222669903849255040 (-87566576891513350838699/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_6 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3766643986379618556314504928048663758569193959157521465899711620448956149063518668632434850012120390696316911240147508038356622847191012785495191520199290493959010988516359819662373716090129372847370682443287738969055144667059894543760083239669890 (-435998847158847808223227/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_7 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3782167488636402354512513332112303125572907775334917259065414887986893225964917803176891577292307754191269716507953742873487992759921376412838006497147650815724871416244022305593891822324421674746548558080227301638313608049351623429765204916252928 (-437795734842436429771489/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_8 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3781581328492662000996525796320693469884063004451923180275035653810918116680090106054366860687209694746359197973146525959976499800680534950226344562490635643741844768264434019635059386602054783758030257692733007741384690420820700437301816679583872 (-3419749060800389809421/785156250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_9 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3780984280731605064539358771479391485709775794935648799364034256152079489580437035850433869240343996828230298979457321235800339699818816741655916354591106458203271188039794460746702557206953230197938788306193700565241906686048213382901308822335748 (-437658770442910173553801/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_10 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3782808008725929710486208010595444303750378945027612418678940080175516569144208127216045371490065329823028201813288867479763104765733460989974704352495519145949126704986909836690955725964616296380495281940469999775696262418325677180408681043800320 (-437869876225277227448683/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_11 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3782487188672141533828634796473314743640381513096226332543645229612738679440871628948084484473550823699444622574960918954509704488086633518215471493663523651022677970139325332134028421331501893529531470976588026402520965652643658567045359150248194 (-437832735708562701590287/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_12 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3782713614646613673142965044482735393637700598468733777342216186273617424662845740564349357430454463490727193800576280909414092421855087859942521695539585300130554607092104393496191375632010480327558477544883750642213309282074927509304870545338628 (-87571789533508892716199/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_13 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3782923162209553418063135354602815076931340986185446299205199190207375401355285182886499955604901949186378339324766762015036191905870372147727256243713149479875584127842140537664201474810915183273942813211425397822228310891543138987373588821520644 (-87576639754376394338699/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_14 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3782961190729366194815532311635028382067935126079016506120300454880584001531414200403325191033256268498768077799742563956228466017510815848067553589834390748678983667787489700434138522390713592299468385169225205261143103260183435038941990712979712 (-218943800606256514441541/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_15 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3782728409303636793284659586529683102056672573513685300016905060400701702870409044460879255247721053873440536384264388671188401477522309085365134204598995599327104738755099356602173010800597060612527207378514423326809453114555468493643358160761090 (-218930329953096412398731/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0550_16 : ReplayLeaf 84 9 := (decodeReplayLeaf 16 3781051950659326533676483579495762006840785242927759156425052164407538399789628795113662218861289805358187547868288558458859014216260051225357187656838517298039696951446568673001126234155005738614300841162046594290501409196895357441254504820457602 (-218833300354410603704981/50250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0550 : ChartTree 84 9 :=
  .split 2 false
    (.split 0 true
      (.split 1 true
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band1Box0550_0)
              (.leaf leaf_relativeHlawka330Band1Box0550_1))
            (.leaf leaf_relativeHlawka330Band1Box0550_2))
          (.leaf leaf_relativeHlawka330Band1Box0550_3))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band1Box0550_4)
          (.leaf leaf_relativeHlawka330Band1Box0550_5)))
      (.leaf leaf_relativeHlawka330Band1Box0550_6))
    (.split 0 true
      (.split 1 false
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0550_7)
              (.leaf leaf_relativeHlawka330Band1Box0550_8))
            (.leaf leaf_relativeHlawka330Band1Box0550_9))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0550_10)
              (.leaf leaf_relativeHlawka330Band1Box0550_11))
            (.leaf leaf_relativeHlawka330Band1Box0550_12)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0550_13)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0550_14)
            (.leaf leaf_relativeHlawka330Band1Box0550_15))))
      (.leaf leaf_relativeHlawka330Band1Box0550_16))

private def supportIndex_relativeHlawka330Band1Box0550 {n : ℕ} (start : ℕ) (h : start+n≤84)
    (j : Fin n) : Fin 84 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0550_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0550.support (supportIndex_relativeHlawka330Band1Box0550 0 (by decide) j)).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0550_through84 : ∀ j : Fin 20, ((model_relativeHlawka330Band1Box0550.support (supportIndex_relativeHlawka330Band1Box0550 64 (by decide) j)).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0550 : ∀ j, ((model_relativeHlawka330Band1Box0550.support j).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0550 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0550_through64 a
    rwa [hEq] at hValid
  by_cases ht84 : j.val<84
  · let a : Fin 20 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0550 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0550_through84 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0550_0_valid : leaf_relativeHlawka330Band1Box0550_0.Valid model_relativeHlawka330Band1Box0550 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0550_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_1_valid : leaf_relativeHlawka330Band1Box0550_1.Valid model_relativeHlawka330Band1Box0550 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0550_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_2_valid : leaf_relativeHlawka330Band1Box0550_2.Valid model_relativeHlawka330Band1Box0550 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0550_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_3_valid : leaf_relativeHlawka330Band1Box0550_3.Valid model_relativeHlawka330Band1Box0550 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0550_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_4_valid : leaf_relativeHlawka330Band1Box0550_4.Valid model_relativeHlawka330Band1Box0550 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0550_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_5_valid : leaf_relativeHlawka330Band1Box0550_5.Valid model_relativeHlawka330Band1Box0550 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0550_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_6_valid : leaf_relativeHlawka330Band1Box0550_6.Valid model_relativeHlawka330Band1Box0550 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0550_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_7_valid : leaf_relativeHlawka330Band1Box0550_7.Valid model_relativeHlawka330Band1Box0550 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0550_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_8_valid : leaf_relativeHlawka330Band1Box0550_8.Valid model_relativeHlawka330Band1Box0550 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0550_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_9_valid : leaf_relativeHlawka330Band1Box0550_9.Valid model_relativeHlawka330Band1Box0550 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0550_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_10_valid : leaf_relativeHlawka330Band1Box0550_10.Valid model_relativeHlawka330Band1Box0550 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0550_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_11_valid : leaf_relativeHlawka330Band1Box0550_11.Valid model_relativeHlawka330Band1Box0550 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0550_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_12_valid : leaf_relativeHlawka330Band1Box0550_12.Valid model_relativeHlawka330Band1Box0550 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band1Box0550_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_13_valid : leaf_relativeHlawka330Band1Box0550_13.Valid model_relativeHlawka330Band1Box0550 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0550_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_14_valid : leaf_relativeHlawka330Band1Box0550_14.Valid model_relativeHlawka330Band1Box0550 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0550_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_15_valid : leaf_relativeHlawka330Band1Box0550_15.Valid model_relativeHlawka330Band1Box0550 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0550_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0550_16_valid : leaf_relativeHlawka330Band1Box0550_16.Valid model_relativeHlawka330Band1Box0550 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0550) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0550_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0550 : tree_relativeHlawka330Band1Box0550.Valid model_relativeHlawka330Band1Box0550 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0550_0_valid,leaf_relativeHlawka330Band1Box0550_1_valid⟩,leaf_relativeHlawka330Band1Box0550_2_valid⟩,leaf_relativeHlawka330Band1Box0550_3_valid⟩,⟨leaf_relativeHlawka330Band1Box0550_4_valid,leaf_relativeHlawka330Band1Box0550_5_valid⟩⟩,leaf_relativeHlawka330Band1Box0550_6_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0550_7_valid,leaf_relativeHlawka330Band1Box0550_8_valid⟩,leaf_relativeHlawka330Band1Box0550_9_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0550_10_valid,leaf_relativeHlawka330Band1Box0550_11_valid⟩,leaf_relativeHlawka330Band1Box0550_12_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0550_13_valid,⟨leaf_relativeHlawka330Band1Box0550_14_valid,leaf_relativeHlawka330Band1Box0550_15_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0550_16_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0550 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0550.orders model_relativeHlawka330Band1Box0550.signs := by
    simpa only [model_relativeHlawka330Band1Box0550,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0550.orders model_relativeHlawka330Band1Box0550.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0550.orders model_relativeHlawka330Band1Box0550.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0550.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0550_0_valid
    · exact cap_relativeHlawka330Band1Box0550_1_valid
    · exact cap_relativeHlawka330Band1Box0550_2_valid
    · exact cap_relativeHlawka330Band1Box0550_3_valid
    · exact cap_relativeHlawka330Band1Box0550_4_valid
    · exact cap_relativeHlawka330Band1Box0550_5_valid
    · exact cap_relativeHlawka330Band1Box0550_6_valid
    · exact cap_relativeHlawka330Band1Box0550_7_valid
    · exact cap_relativeHlawka330Band1Box0550_8_valid
  have hExtra : model_relativeHlawka330Band1Box0550.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0550.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0550,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0550.signs i (model_relativeHlawka330Band1Box0550.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0550 p (27/8 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n64,support_relativeHlawka330Band1Box0550,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0550 valid_relativeHlawka330Band1Box0550
private def model_relativeHlawka330Band1Box0551 : ChartReplay 64 98 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n64 (by decide) (271/191:ℚ) 70569578517562912251125303367955083293306444090986067709023407247623035571333326697482348980143179704112378633338293133484680918050882810036331460002565777411791118355470135656488442332345838929651079723237088825888872372830022074288140975065379124376642041953164562061791543944562924666482980723927403597727535037208916921635678706187721486514904406684750673042066264834780897269292451945479622264122590031447897517280156479760159260632199563797522554642159717921793666496295062767250479045855250287126370259877116685720761891852095027303560497112194459292113851869682190216208905927353798798189035190694318351113621892961773056527249844734129281226018697234661247224929518360588929252034536081159348902197038179528802855561548077703490506524162247366714857812143593546241662469908099222992189103123056517366032802449219779682921302218458429993809157898527266400244704591879692071032906604970396978117016214465661416314871635927536667631110712873275025720861464789327265200578235504777088006375317688517693166202542784277963148713269563388898167539652613113871548900023736032121089656002907121079547960521124427442187661207646221069534958592260146599993914825270057777115096267790442386150361308103929949863053562900308250216420194382481902178622871669990943574324923164987596186317452473613897469962461619147246824780662254675599004192897715377226527079433096128969298904585426654500467547745417525071293676565887683236306023895462916901411276733637509982385865394876804230675166515609355154579342753857390813948222165047684286436659944312255670161804191945065029267361021786117006893063923653197503293238326344192809200951345401945929561731580666623064788862793236598910982801237575409772742763870378648802007651736764956034012749657283454752314379081604434025734736694870674596273484414444727557357217598279222249648308486843779054335777799485833567819800321466451832145336217732379745162095509817508689362884436820933664281099467843704333599824208427192499802652686201857234679403689862579015496976583574601019979893245648000905040854038770041438069699392456865662091158203635654795199148521722998694798243566221114976459509852051694191581155377881912621995919059615038204648964250502636688821750072275013340764661442521397891199269243817354075683061551045934967148619913628854639594658620292220714656156682120499536136617390069067453764678513131142994807504957882708361312555576387569774382153946417165879221136036098709315036540012619370616087308530842396901914450629270103822671489376896915580895445303186833553170033346815655373 j.val
  caps := ![cap_relativeHlawka330Band1Box0550_0,cap_relativeHlawka330Band1Box0550_1,cap_relativeHlawka330Band1Box0550_3,cap_relativeHlawka330Band1Box0550_2,cap_relativeHlawka330Band1Box0550_4,cap_relativeHlawka330Band1Box0550_8,cap_relativeHlawka330Band1Box0550_6,cap_relativeHlawka330Band1Box0550_5,cap_relativeHlawka330Band1Box0550_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0551_0 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3781807650279409348452322741028697867015787733541802181188360097137594165345439995667127904213258173459836219382611812680483974643238816248475969941781107683414632944993296668524648517734402315478317952268261253928471726242507631830154811620413571 (-218877041844859342390601/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_1 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3781807363763164185441629044313671715654165143311432633541250341881844671958703375080395731240156053725071218696342801281544465370063357928549764871220739395462354662186923179149803861489538358214746465144295713572285850762499399141272482113462401 (-218877025340701162690601/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_2 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3783492209519378538078894934857849556857244156556592051019772837375781318448364591163203583742269805418676406860822610403048313071838621684879105386284058749491286968735656552259577631192472425170938773755041122174984751369582596644700176906555521 (-109487268531625989472207/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_3 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3783286490855351588334524065038245038695154459826941615413654754309202369292594790101374278693326661573295025711154906718513391162158322054497967999533448725583562822624927752932848205918586620225594073551880162510343031212141910872322130640429185 (-437925260007685518136741/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_4 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3783371143382331462835323123771500799168508745103237583881720635976605615200866239737380265557075456268639210335828570003295578261745740646516938438466732157038178953188553192456189984617347079956964357674979939682242865849183114586992350371258497 (-218967530522808679872791/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_5 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3783170842480030815575197910326940930466654317958497655612697167909710083761585019900007102027718592508089738305313730874889200371397333229611822774356217698195447372551902619557981376778182225693932522828789977175186161478902956055375085674430593 (-87582374941405592318699/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_6 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3774477522850889914827000121397297021406347416014728135028660050820501536671208619980577341209929993046613549148145650897103483300433844385647395799079965200227362578413113821295334848967695459764266367125291699855117270074556512245603859696713857 (-54613199630003419650401/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_7 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3781852372860586014101796052125622804914821161145629504046807073176417741141218830477893824792467883131502163583393486047821880897634736446791704523253052357794367287177697764200997810850416538281259831996639254392436428564921812317972496581742723 (-13679976879441518340809/3140625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_8 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3781805514431036044353974719313241474681840906366194599876309533649340699802949121135183399359319112229842230881794040958708349824355901207067728003266701593852227308193340117040698334049176127048752874801753325157756010929841627471061053631082627 (-218876917353669157740287/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_9 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3781690360947411947667831976313760596281326756924125249591729621501940134321367629789967903507159590073665946677432895116940170540489157593450457912647441975690985884149273988663077342656112552481457563914604517209135448344185534041803837190660227 (-437740518847660779853801/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_10 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3782246488979273139798387348400764580859419112892208790031645319883282131847186222601856362329611794170136706450044085447743846572444567701419872844790603055850234222597239486226895592517684997359912160049727877058668996483314683897683426135191816 (-437804877514748767467481/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_11 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3782207184159823459044391856053899843845115853581680169785424352478958967882834422710216079593659567135802902178980396785698232708210355587913452482472607047121378550009259523806517067515853590272501426979889618200430327853507502614083074541433096 (-218900166517951747816541/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_12 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3782575539863376926934230352855723929653611774421507442340819837595552413254010978346370899492553823558083466554404322730947563241250509352410439516824376643185559435016413496739191777470885231770466258256290662101228145778770130910219107369955592 (-87568594365786822496199/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_13 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3783446236685495357690793850302589842851593486960839794609566355178765088808038452863176912937522901156932233201906093424267190295678986898518526815641224905360060548628764256795727979050074993649545339675443586126095121258823101001742472157945987 (-87588749997705065648699/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_14 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3782620835477044113693922236616971102708117040149992731226775103817391246877877104311791686428353235937703273769105734127236542052283656171893724969301644689203076209860594408997024045578535516528045579214066608647870637928395046220935376687018248 (-437848209587586387763063/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_15 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3782576946397671561354099741119255335501599469861506748784020699655070336801556578525780379090948268443035967710456087489063153686806427454510010696470361828357009029146414756021041037204320584435064806258332562302143489353540418977394317814345992 (-437843130296969391137749/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0551_16 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3781239045767418243005191577674076078502919349688876500385554391596837783234118194274306148154063467834292094690034853925504482845743389917168019517042507783397110358777774796819293770519619344945644021971168306025398435550577485483976218333622533 (-218844136341935318804981/50250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0551 : ChartTree 98 9 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band1Box0551_0)
              (.leaf leaf_relativeHlawka330Band1Box0551_1))
            (.leaf leaf_relativeHlawka330Band1Box0551_2))
          (.leaf leaf_relativeHlawka330Band1Box0551_3))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band1Box0551_4)
          (.leaf leaf_relativeHlawka330Band1Box0551_5)))
      (.leaf leaf_relativeHlawka330Band1Box0551_6))
    (.split 2 true
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0551_7)
              (.leaf leaf_relativeHlawka330Band1Box0551_8))
            (.leaf leaf_relativeHlawka330Band1Box0551_9))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0551_10)
              (.leaf leaf_relativeHlawka330Band1Box0551_11))
            (.leaf leaf_relativeHlawka330Band1Box0551_12)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0551_13)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0551_14)
            (.leaf leaf_relativeHlawka330Band1Box0551_15))))
      (.leaf leaf_relativeHlawka330Band1Box0551_16))

private def supportIndex_relativeHlawka330Band1Box0551 {n : ℕ} (start : ℕ) (h : start+n≤98)
    (j : Fin n) : Fin 98 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0551_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0551.support (supportIndex_relativeHlawka330Band1Box0551 0 (by decide) j)).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0551_through98 : ∀ j : Fin 34, ((model_relativeHlawka330Band1Box0551.support (supportIndex_relativeHlawka330Band1Box0551 64 (by decide) j)).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0551 : ∀ j, ((model_relativeHlawka330Band1Box0551.support j).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0551 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0551_through64 a
    rwa [hEq] at hValid
  by_cases ht98 : j.val<98
  · let a : Fin 34 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0551 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0551_through98 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0551_0_valid : leaf_relativeHlawka330Band1Box0551_0.Valid model_relativeHlawka330Band1Box0551 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0551_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_1_valid : leaf_relativeHlawka330Band1Box0551_1.Valid model_relativeHlawka330Band1Box0551 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0551_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_2_valid : leaf_relativeHlawka330Band1Box0551_2.Valid model_relativeHlawka330Band1Box0551 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0551_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_3_valid : leaf_relativeHlawka330Band1Box0551_3.Valid model_relativeHlawka330Band1Box0551 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0551_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_4_valid : leaf_relativeHlawka330Band1Box0551_4.Valid model_relativeHlawka330Band1Box0551 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0551_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_5_valid : leaf_relativeHlawka330Band1Box0551_5.Valid model_relativeHlawka330Band1Box0551 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0551_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_6_valid : leaf_relativeHlawka330Band1Box0551_6.Valid model_relativeHlawka330Band1Box0551 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0551_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_7_valid : leaf_relativeHlawka330Band1Box0551_7.Valid model_relativeHlawka330Band1Box0551 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0551_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_8_valid : leaf_relativeHlawka330Band1Box0551_8.Valid model_relativeHlawka330Band1Box0551 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0551_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_9_valid : leaf_relativeHlawka330Band1Box0551_9.Valid model_relativeHlawka330Band1Box0551 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0551_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_10_valid : leaf_relativeHlawka330Band1Box0551_10.Valid model_relativeHlawka330Band1Box0551 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0551_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_11_valid : leaf_relativeHlawka330Band1Box0551_11.Valid model_relativeHlawka330Band1Box0551 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0551_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_12_valid : leaf_relativeHlawka330Band1Box0551_12.Valid model_relativeHlawka330Band1Box0551 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band1Box0551_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_13_valid : leaf_relativeHlawka330Band1Box0551_13.Valid model_relativeHlawka330Band1Box0551 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0551_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_14_valid : leaf_relativeHlawka330Band1Box0551_14.Valid model_relativeHlawka330Band1Box0551 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0551_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_15_valid : leaf_relativeHlawka330Band1Box0551_15.Valid model_relativeHlawka330Band1Box0551 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0551_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0551_16_valid : leaf_relativeHlawka330Band1Box0551_16.Valid model_relativeHlawka330Band1Box0551 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0551) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0551_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0551 : tree_relativeHlawka330Band1Box0551.Valid model_relativeHlawka330Band1Box0551 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0551_0_valid,leaf_relativeHlawka330Band1Box0551_1_valid⟩,leaf_relativeHlawka330Band1Box0551_2_valid⟩,leaf_relativeHlawka330Band1Box0551_3_valid⟩,⟨leaf_relativeHlawka330Band1Box0551_4_valid,leaf_relativeHlawka330Band1Box0551_5_valid⟩⟩,leaf_relativeHlawka330Band1Box0551_6_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0551_7_valid,leaf_relativeHlawka330Band1Box0551_8_valid⟩,leaf_relativeHlawka330Band1Box0551_9_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0551_10_valid,leaf_relativeHlawka330Band1Box0551_11_valid⟩,leaf_relativeHlawka330Band1Box0551_12_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0551_13_valid,⟨leaf_relativeHlawka330Band1Box0551_14_valid,leaf_relativeHlawka330Band1Box0551_15_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0551_16_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0551 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0551.orders model_relativeHlawka330Band1Box0551.signs := by
    simpa only [model_relativeHlawka330Band1Box0551,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0551.orders model_relativeHlawka330Band1Box0551.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0551.orders model_relativeHlawka330Band1Box0551.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0551.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0550_0_valid
    · exact cap_relativeHlawka330Band1Box0550_1_valid
    · exact cap_relativeHlawka330Band1Box0550_3_valid
    · exact cap_relativeHlawka330Band1Box0550_2_valid
    · exact cap_relativeHlawka330Band1Box0550_4_valid
    · exact cap_relativeHlawka330Band1Box0550_8_valid
    · exact cap_relativeHlawka330Band1Box0550_6_valid
    · exact cap_relativeHlawka330Band1Box0550_5_valid
    · exact cap_relativeHlawka330Band1Box0550_7_valid
  have hExtra : model_relativeHlawka330Band1Box0551.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0551.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0551,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0551.signs i (model_relativeHlawka330Band1Box0551.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0551 p (27/8 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n64,support_relativeHlawka330Band1Box0551,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0551 valid_relativeHlawka330Band1Box0551
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (27/8 : ℝ)≤p) (hb : p≤(271/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0550 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0551 p ha hb X h he ht

#print axioms solution
