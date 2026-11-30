-- Prove2me | solution 1 for Hlawka320.b0r56p76
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:56:31.205908+00:00
-- url     : https://prove2.me/submissions/dad4c0f1-2a6b-478c-ad35-f63c5a6b5d9b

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

def gridExponentsRelative413d128n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113411054028, 10113411054031), (10227217648048, 10227217648051), (10341418103018, 10341418103021),
  (10456010759812, 10456010759815), (10570993978830, 10570993978833), (10686366139624, 10686366139627), (10802125640532, 10802125640535),
  (10918270898324, 10918270898327), (11034800347855, 11034800347858), (11151712441726, 11151712441729), (11269005649959, 11269005649962),
  (11386678459672, 11386678459675), (11504729374772, 11504729374775), (11623156915647, 11623156915650), (11741959618872, 11741959618875),
  (11861136036916, 11861136036919), (11980684737867, 11980684737870), (12100604305148, 12100604305151), (12220893337257, 12220893337260),
  (12341550447497, 12341550447500), (12462574263729, 12462574263732), (12583963428113, 12583963428116), (12705716596874, 12705716596877),
  (12827832440056, 12827832440059), (12950309641294, 12950309641297), (13073146897589, 13073146897592), (13196342919078, 13196342919081),
  (13319896428828, 13319896428831), (13443806162617, 13443806162620), (13568070868729, 13568070868732), (13692689307752, 13692689307755),
  (13817660252383, 13817660252386), (13942982487230, 13942982487233), (14068654808626, 14068654808629), (14194676024441, 14194676024444),
  (14321044953908, 14321044953911), (14447760427437, 14447760427440), (14574821286450, 14574821286453), (14702226383206, 14702226383209),
  (14829974580638, 14829974580641), (14958064752189, 14958064752192), (15086495781655, 15086495781658), (15215266563029, 15215266563032),
  (15344376000348, 15344376000351), (15473823007543, 15473823007546), (15603606508295, 15603606508298), (15733725435891, 15733725435894),
  (15864178733083, 15864178733086), (15994965351952, 15994965351955), (16126084253772, 16126084253775), (16257534408880, 16257534408883),
  (16389314796544, 16389314796547), (16521424404838, 16521424404841), (16653862230519, 16653862230522), (16786627278902, 16786627278905),
  (16919718563742, 16919718563745), (17053135107119, 17053135107122), (17186875939320, 17186875939323), (17320940098725, 17320940098728),
  (17455326631703, 17455326631706), (17590034592498, 17590034592501), (17725063043122, 17725063043125), (17860411053254, 17860411053257),
  (17996077700137, 17996077700140), (18132062068474, 18132062068477), (18268363250334, 18268363250337), (18404980345051, 18404980345054),
  (18541912459132, 18541912459135), (18679158706160, 18679158706163), (18816718206707, 18816718206710), (18954590088240, 18954590088243),
  (19092773485032, 19092773485035), (19231267538080, 19231267538083), (19370071395015, 19370071395018), (19509184210018, 19509184210021),
  (19648605143741, 19648605143744), (19788333363224, 19788333363227), (19928368041814, 19928368041817), (20068708359091, 20068708359094),
  (20209353500787, 20209353500790), (20350302658711, 20350302658714), (20491555030676, 20491555030679), (20633109820428, 20633109820431),
  (20774966237568, 20774966237571), (20917123497490, 20917123497493), (21059580821302, 21059580821305), (21202337435766, 21202337435769),
  (21345392573227, 21345392573230), (21488745471546, 21488745471549), (21632395374039, 21632395374042), (21776341529409, 21776341529412),
  (21920583191685, 21920583191688), (22065119620162, 22065119620165), (22209950079335, 22209950079338), (22355073838845, 22355073838848),
  (22500490173417, 22500490173420), (22646198362803, 22646198362806), (22792197691723, 22792197691726), (22938487449811, 22938487449814),
  (23085066931561, 23085066931564), (23231935436267, 23231935436270), (23379092267977, 23379092267980), (23526536735434, 23526536735437),
  (23674268152027, 23674268152030), (23822285835740, 23822285835743), (23970589109100, 23970589109103), (24119177299129, 24119177299132),
  (24268049737295, 24268049737298), (24417205759463, 24417205759466), (24566644705848, 24566644705851), (24716365920969, 24716365920972),
  (24866368753602, 24866368753605), (25016652556734, 25016652556737), (25167216687522, 25167216687525), (25318060507246, 25318060507249),
  (25469183381265, 25469183381268), (25620584678975, 25620584678978), (25772263773771, 25772263773774), (25924220042998, 25924220043001),
  (26076452867917, 26076452867920), (26228961633660, 26228961633663), (26381745729193, 26381745729196), (26534804547276, 26534804547279),
  (26688137484424, 26688137484427), (26841743940870, 26841743940873), (26995623320526, 26995623320529), (27149775030948, 27149775030951),
  (27304198483297, 27304198483300)
]

def supportGridRelative413d128n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative413d128n128[i.val]!⟩

theorem supportGridValidRelative413d128n128 : supportGridRelative413d128n128.Valid (413/285:ℚ) (413/285:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (129/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2397743141239/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1660937809217/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12397743141239/10000000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12397743141239/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(129/40:ℚ)) ⟨12397743141239, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (1757335118807/1250000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1757335118807/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(129/40:ℚ)) ⟨1757335118807, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (129/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2519243/2150000:ℚ),(6154277/2687500:ℚ),(709413/1000000:ℚ),(2397743141239/10000000000000:ℚ),(1660937809217/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560760_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32453/50000000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560760_0_valid : cap_relativeHlawka320Band0BoxCap560760_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560760_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560760_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560760_1_valid : cap_relativeHlawka320Band0BoxCap560760_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560760_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560760_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997019732763/10000000000000:ℚ),(541749/100000000:ℚ),(3033/1000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560760_2_valid : cap_relativeHlawka320Band0BoxCap560760_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560760_2) (p:=(129/40:ℚ)) (caps:=![⟨(40884913/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560760_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(499850986603/500000000000:ℚ),(541749/100000000:ℚ),(649/1000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560760_3_valid : cap_relativeHlawka320Band0BoxCap560760_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560760_3) (p:=(129/40:ℚ)) (caps:=![⟨(40884913/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(40884913/312500000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(40884913/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560760_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9994040039013/10000000000000:ℚ),(5417/1000000:ℚ),(5417/1000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560760_4_valid : cap_relativeHlawka320Band0BoxCap560760_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560760_4) (p:=(129/40:ℚ)) (caps:=![⟨(40884913/312500000000:ℚ),(40884913/312500000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(40884913/312500000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560760_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(9471/3125000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560760_5_valid : cap_relativeHlawka320Band0BoxCap560760_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560760_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560760_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560760_6_valid : cap_relativeHlawka320Band0BoxCap560760_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560760_6) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560760_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(630731/25000000:ℚ),(9471/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560760_7_valid : cap_relativeHlawka320Band0BoxCap560760_7.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560760_7) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560760_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560760_8_valid : cap_relativeHlawka320Band0BoxCap560760_8.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560760_8) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560760_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(630731/25000000:ℚ),(1411941/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560760_9_valid : cap_relativeHlawka320Band0BoxCap560760_9.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560760_9) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560760_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560760_10_valid : cap_relativeHlawka320Band0BoxCap560760_10.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560760_10) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560760_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(1411941/100000000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560760_11_valid : cap_relativeHlawka320Band0BoxCap560760_11.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560760_11) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560760 : ChartReplay 128 102 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative413d128n128 (by decide) (413/285:ℚ) 1043368795723086806220564490805874818122349206775271489290090130368790334806354392360185907944131733876129275121218240571031548130044050539874899583704332555294677344381697763052802745379212126270006913215348102455653974839652136808068856539634653342058421498960884556992606153632464664970492565972138220377754869650300805567307357554167735521270027271148349701753910644685261395588981721978617360565932721449396582715836977125078385117000815692284149102300178080246689770917333920882941734938249033300974358157871585641329102672462712490923645170417372036614412472438870116260510769014071015814361498043060613452790342718004191653953297630115416230889926608893297478311693449681483205187990201516521773471843328179851041358492968056535899098254017583836056320967233126608858240014177654170250425200140140979255097944819898573834565118258483538771959783954419953996722124292979111203528487685139880441508864592137432310895061362455624546708908432997969414089567392344071519268746835121334332221116622644049576527423820715372907919991746044456003734362807418611639832539188545030906569858478477189726485327690785366132137978465822419237285253708905380923179383300386038908039918272861584135209470124266199063018959463087772868361752442163416961438023364235015993337812830101796255178619284617528920076573941803758490762272573055963395425522348008413670053840346115365088951098905370446742256980739173695439626264439702755030175112231633046122277163629146049472682383738704255948953367915139458425947504411683001633090731867483348665752892823424532399482225480338469954575291608594727125728975862427802020917111251019921908525722753177709922355337502726847344577956496902789916014947953990258040186281195053746947947696347745267537974910147479760383623688781049301582915789512673851107682192013133290777769371732983393723422769804144380059243917968270948814729842991350083400561496382758953370646750947697886120041478805004807289161293851713870269969264408049149525799904991505143548631798370033450632359952173216383895147484164263002857491461915974488203520579238907505404527246483545710682956964243459409777486514349722356435093356587083346363151517764570695354176075865985572946676636907723678217294330319862504600538979463483268864129164659423903293221165340184247758224500695018045054498902446624396448385427643476352435984460492584028845828510566810743519868298090287781173676657613047524195151057478047159984431631446292047948833981866198608380738315911760865515149582328837465397133779564291317633865652909516242721609756544747548926545780370224142761057921592766796443235105537161820694477185289447629265900157399710483982860659651128 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560760_0,cap_relativeHlawka320Band0BoxCap560760_1,cap_relativeHlawka320Band0BoxCap560760_2,cap_relativeHlawka320Band0BoxCap560760_3,cap_relativeHlawka320Band0BoxCap560760_4,cap_relativeHlawka320Band0BoxCap560760_5,cap_relativeHlawka320Band0BoxCap560760_6,cap_relativeHlawka320Band0BoxCap560760_7,cap_relativeHlawka320Band0BoxCap560760_8,cap_relativeHlawka320Band0BoxCap560760_9,cap_relativeHlawka320Band0BoxCap560760_10,cap_relativeHlawka320Band0BoxCap560760_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560760_0 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3499135906141128645873634177269653075848294679902336685356431760571242146627444019225241570021278064721160800218122743521976431123543902616773750585467570579353966515889086478212933630168602173965061595597368126677047887440896067135611206815961217 (-108311354244461619/26875000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_1 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3499191281917239743744583782849564063864134029986036908899332069880201608526959539467679165100057526113357773587013796473420477280889954315303105208532853469743941278494745292407592270077360084690432605096901240208877150592532878217870807165513857 (-43325226929281016592003/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_2 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3499263536104883213763364507337929637809471768370978499235314637600216251490137285205855137284101276141455663409263045597064009679280051308238498488465092709798448553941603238398084080625510708484755237408467242734730762140273507193362432923062530 (-86652243312264475389717/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_3 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3499048544733285706853389336935407314318687040220639998762883309513361065052211848567108818104677041578552186981117051123049774855538345163943151156829711055793874314782381924903764646049278184856322310862111852174492419472284506062458675676876931 (-86646919106494737855711/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_4 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3499272001357580990353596899138674952342511518281185154668036970504614925663453609817082178374553812627418864617982888801362496920874406202284285231985269463995769964467632249346219361507627225570004326233371717121318944799031195641094833756754180 (-21663113226648259071573/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_5 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3499071804643006580890470843610536411236413670840978510771670186089900396520686036454854543988144636036387101795172850255019619856755970854848007990744971039660567765540101100638860459478856598861792153044728840659735503141951024184181128278044803 (-4332374793084750655809/1075000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_6 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3499277809823278388487548642511840258292287910083949303471609117038214830409260011970950738866958388121894756575727432703217573715648192655606385108785274179153028099953496167964975276128705874928852076828940173695717007604251687378236341340131588 (-43326298638800487376143/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_7 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3499118923541869939399814456943797993383122970234717745929679925639553816853074470390466777958258545477478410744107573157109911682238706675487814981237317422467987601378136286279458512647089426019086956922422338580148609478859194854751678409277571 (-86648661569945670644289/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_8 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3499065162675505353221222680491058422900015527224998793382799420583787574982284640906967842583939325990395112453696628891070145938220577478210925706136695652130647663255885814631768165082369393857528620959237919328124992828113073539553509965615364 (-86647330985986574528109/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_9 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3499169584823400973901745997106887987811906299788166002743452726661045581931220215544318876318810472924198460939274037663240577210584509073206889217890839963897964052744231753983156413496976482223531281587257184153195091350840749525875087797178628 (-86649916507847957163039/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_10 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3490429198389258454148086501653621969512308198814537390510211337602688153769255068687205726359280190755670849173455039010042951774616915530993459930035124785734075914078218704144177335764946518797596142183782814164610832532144413969090944611700993 (-86433479757927744642003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_11 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3494182378872371761517063751331371840251222266648404997918644619432324049698042780124481143857317592748100796186307483250227940071022353958646881703782178654344273405159649726371861487824924847434740310603313149470292741177278755558148130462814465 (-86526418393585050361677/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_12 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3498742493289589170431065084232965866530352442352740355168094561392236556402091227843965720013759783978831248782656570183433944130482449001702983383174836531849928646762841004233402372153491398319065518794439063487016810196991638444136253974765696 (-1732786837236950217/430000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_13 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3490599831836719230464027123607365923109118900129866687030106546814959216804560244749533315792937195144857426884277985556579707939965064462069742335777334233463566921878103483322984419049108078594047670553240483923695614220215708606715920517484807 (-86437704468007152857997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_14 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3497620834283639357300425081252147578678249907150087316067398934753445317855742231416952933545603018015225474502860820483950529699910587571184740716954349442747082911937538867946214483487371117578160118114265663491711036377825933689094499122598152 (-86611564473310620707997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_15 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3498474157802528192059366885385837162825397730294419196650079567803050015479323490674135893168138374846001737991475180893913630376116159161193423093529133253075557183066403780222830279030273289442231266703924710766478043081298170694020204955226376 (-86632695198086570405487/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_16 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3498387108957861412699121981100344654267695361833175815091362441711965776525464105109619773661255623591945546700965185698282824698268216267376004700153368322694616750442259348694977913075371515320774624072125178569229928395565879988811309540999298 (-21657635324571585928371/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_17 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3492155068062393688614415808788259414765337839075588694710241148657062897116650134940654894332355251366311025115312601223507768062856775600653929734588639625642908794228050041907580078442823796241510215524060446204124342318110769028259097832587394 (-86476218098210457678519/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_18 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3494193683240589818621638165437991016971491408584192019942851898597422331539994063107317655528665048436877624829996923518216596842846506219839599960312428478039087188196377265111872665576484109346584371268875052197505952560830445352388389397311618 (-1730533958979047181/430000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560760_19 : ReplayLeaf 102 12 := (decodeReplayLeaf 16 3493822853078555008581010251707005059961402426761340464965533037177440881779933212539485316515727172560721640716806897437121093769918611351094064403802357583782876897368200437968211813321268769570390792834325059678626424063962094733506910933094530 (-86517516607704329142003/21500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560760 : ChartTree 102 12 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 2 true
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560760_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560760_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560760_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560760_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560760_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560760_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560760_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560760_7)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560760_8)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560760_9))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560760_10))
            (.leaf leaf_relativeHlawka320Band0BoxCap560760_11))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560760_12)
            (.leaf leaf_relativeHlawka320Band0BoxCap560760_13)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560760_14))
      (.leaf leaf_relativeHlawka320Band0BoxCap560760_15))
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560760_16)
          (.leaf leaf_relativeHlawka320Band0BoxCap560760_17))
        (.leaf leaf_relativeHlawka320Band0BoxCap560760_18))
      (.leaf leaf_relativeHlawka320Band0BoxCap560760_19))

private def supportIndex_relativeHlawka320Band0BoxCap560760 {n : ℕ} (start : ℕ) (h : start+n≤102)
    (j : Fin n) : Fin 102 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560760_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560760.support (supportIndex_relativeHlawka320Band0BoxCap560760 0 (by decide) j)).witness).Valid supportGridRelative413d128n128 (413/285:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560760_through102 : ∀ j : Fin 38, ((model_relativeHlawka320Band0BoxCap560760.support (supportIndex_relativeHlawka320Band0BoxCap560760 64 (by decide) j)).witness).Valid supportGridRelative413d128n128 (413/285:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560760 : ∀ j, ((model_relativeHlawka320Band0BoxCap560760.support j).witness).Valid supportGridRelative413d128n128 (413/285:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560760 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560760_through64 a
    rwa [hEq] at hValid
  by_cases ht102 : j.val<102
  · let a : Fin 38 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560760 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560760_through102 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560760_0_valid : leaf_relativeHlawka320Band0BoxCap560760_0.Valid model_relativeHlawka320Band0BoxCap560760 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560760_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_1_valid : leaf_relativeHlawka320Band0BoxCap560760_1.Valid model_relativeHlawka320Band0BoxCap560760 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560760_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_2_valid : leaf_relativeHlawka320Band0BoxCap560760_2.Valid model_relativeHlawka320Band0BoxCap560760 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560760_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_3_valid : leaf_relativeHlawka320Band0BoxCap560760_3.Valid model_relativeHlawka320Band0BoxCap560760 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560760_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_4_valid : leaf_relativeHlawka320Band0BoxCap560760_4.Valid model_relativeHlawka320Band0BoxCap560760 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560760_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_5_valid : leaf_relativeHlawka320Band0BoxCap560760_5.Valid model_relativeHlawka320Band0BoxCap560760 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560760_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_6_valid : leaf_relativeHlawka320Band0BoxCap560760_6.Valid model_relativeHlawka320Band0BoxCap560760 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560760_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_7_valid : leaf_relativeHlawka320Band0BoxCap560760_7.Valid model_relativeHlawka320Band0BoxCap560760 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560760_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_8_valid : leaf_relativeHlawka320Band0BoxCap560760_8.Valid model_relativeHlawka320Band0BoxCap560760 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560760_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_9_valid : leaf_relativeHlawka320Band0BoxCap560760_9.Valid model_relativeHlawka320Band0BoxCap560760 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560760_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_10_valid : leaf_relativeHlawka320Band0BoxCap560760_10.Valid model_relativeHlawka320Band0BoxCap560760 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560760_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_11_valid : leaf_relativeHlawka320Band0BoxCap560760_11.Valid model_relativeHlawka320Band0BoxCap560760 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560760_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_12_valid : leaf_relativeHlawka320Band0BoxCap560760_12.Valid model_relativeHlawka320Band0BoxCap560760 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560760_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_13_valid : leaf_relativeHlawka320Band0BoxCap560760_13.Valid model_relativeHlawka320Band0BoxCap560760 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560760_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_14_valid : leaf_relativeHlawka320Band0BoxCap560760_14.Valid model_relativeHlawka320Band0BoxCap560760 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560760_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_15_valid : leaf_relativeHlawka320Band0BoxCap560760_15.Valid model_relativeHlawka320Band0BoxCap560760 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560760_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_16_valid : leaf_relativeHlawka320Band0BoxCap560760_16.Valid model_relativeHlawka320Band0BoxCap560760 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560760_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_17_valid : leaf_relativeHlawka320Band0BoxCap560760_17.Valid model_relativeHlawka320Band0BoxCap560760 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560760_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_18_valid : leaf_relativeHlawka320Band0BoxCap560760_18.Valid model_relativeHlawka320Band0BoxCap560760 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560760_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560760_19_valid : leaf_relativeHlawka320Band0BoxCap560760_19.Valid model_relativeHlawka320Band0BoxCap560760 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560760) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560760_19 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560760 : tree_relativeHlawka320Band0BoxCap560760.Valid model_relativeHlawka320Band0BoxCap560760 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560760_0_valid,leaf_relativeHlawka320Band0BoxCap560760_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560760_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560760_3_valid,leaf_relativeHlawka320Band0BoxCap560760_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560760_5_valid,leaf_relativeHlawka320Band0BoxCap560760_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560760_7_valid,⟨leaf_relativeHlawka320Band0BoxCap560760_8_valid,leaf_relativeHlawka320Band0BoxCap560760_9_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560760_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560760_11_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560760_12_valid,leaf_relativeHlawka320Band0BoxCap560760_13_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560760_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560760_15_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560760_16_valid,leaf_relativeHlawka320Band0BoxCap560760_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560760_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560760_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560760 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(413/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560760.orders model_relativeHlawka320Band0BoxCap560760.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560760,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560760.orders model_relativeHlawka320Band0BoxCap560760.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560760.orders model_relativeHlawka320Band0BoxCap560760.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560760.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560760_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560760.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560760.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560760,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560760.signs i (model_relativeHlawka320Band0BoxCap560760.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560760 p (129/40 : ℝ) (413/128:ℚ) (413/285:ℚ) supportGridRelative413d128n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative413d128n128,support_relativeHlawka320Band0BoxCap560760,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560760 valid_relativeHlawka320Band0BoxCap560760
private def model_relativeHlawka320Band0BoxCap560761 : ChartReplay 128 171 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative413d128n128 (by decide) (413/285:ℚ) 48894366107856725554958543162635385283224415226497458425334290201070381109193320226122187591637923195211794796870934532241831277385452072649741198593830205239031724433547251395330576961335807505192880729850886571365229270487607195337417098224320941685252519355463925778934841312275983010361441541364649134844397962192934901450084126865778671748035979326266686536095891016367178803347599399873174487213193067384812668029828149625947048607857005181966062595755845251558251942127535130648495605744416405821984896503967374291969949881301381086243662561860233539717309555049927188049611804770309825989658715319930858097825524965205479231804541371923211010361475482323262290798131983906465251222609818782364948208286378934237672020772103170002380625595765842570451045646755842082497433753506307575056684938688398814043360117494781343287696382496885221424227623105187012938540712785028102213985896600040167091036505084599793015856092608877535216368230547468402689477178057222140028879408767117131601161385533529748284208262280256613433924549938649729823351659893115270267558504602358679034674202273008167729745530457212578157304637385711182001478863723308533314607153701199839473118596250486370606162954183266553434076824132359242930908035078961095657245829765977967655535164005072008390606718109830900871472257932646852029135550404188964314165389070382005159714902994311824971003123520687917004722035311391495619254386166359673693873773658594016540152813294178452543164662911462118672716769756225747484283935460199268449345405122215141752213458077791531034219479060114025832347276726180084996915694436895353924363936496807807626470363243505556065948352671097379200516082768042255383060391738633899842468528082948406315337891861715117636802034543732519449384558695106614862789073806479444820834953091736851727609054010007466393005766703351879764843695868113059773802952428935821859065954303902079374737122320865722539121449258645498337341329964262276105014017635852486666506581869804010988205725320670913977192314125598930398349066366085089907462803527926654219160337219540159278656911196549811146880691925429664085640873098696373265641784521636861629441240869742736212689373582157694920066069599292742672478375923823800550857056496391537285101534803993219939670626139462001130383152238593816059385796367070634830015021498874587360543991171822159533190084392941984838857873809993342066929069603180260906572831721827329159411357982316163923494058176877209739725778155543117580190274594926853102223382207778242497839811268838708030311488692655850742631452121424398999195470915612773772089253067454781926270560531408409242907420600215706179623140573629181719773012521525248618598031490977628072048907624682098730296103268941305778085594184008620422677157634070614669948296422339106403750121417643968338073957425688494474040441043648471408190918437568195315610689489585675965321027805534294237894119239652292776946264159924546100063442021200494335531824008067100812930063961458747826045903849991933502449254797731168548176266923704290999614648978541497294662006614806252388869165834421912167843057200989763672181636182301076730237072672410531762361939763486529588832174350487016962684506142370372193163587179278248505090321558082390764480666858669261793320707129966249977919241987019678560883451750561540585776536572785153986836296082853293172004119029154366842412138838571747913007731523910507708951003936368003263395135411986673153641324723271096023250438437406925732771003348460976883464980442718478937980577581168440812434868631704522826977847147598227240315107011365377918486179493598373659393974529476429039650634122414650732433815700513274378013638570769169659173556569808561259519580326760380014688181740434265480972508048501025796758349453518910861245392187914170642528077836976041012751057988481751719543620154005811262646123095849214888172199720598234954089482642419707485285924879203711352877229672844091810578656278554850295672401819341767496871131291793788147732530045467228356977481263831283278711478939528397755242659757027141311938620088282913141282553697249833353816467096720098288999853295778172828585686076370497594045780600246348049513925511415579727728922728947106554692757997835015311575574729664678924504084928897679441325186470910085568946313163006258398111013672212615660481617467475541686797242649827367499408956988020909573866100975237266158259246772557401911792485527990912961623540538040828751191175831203665 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560760_0,cap_relativeHlawka320Band0BoxCap560760_1,cap_relativeHlawka320Band0BoxCap560760_2,cap_relativeHlawka320Band0BoxCap560760_3,cap_relativeHlawka320Band0BoxCap560760_4,cap_relativeHlawka320Band0BoxCap560760_7,cap_relativeHlawka320Band0BoxCap560760_8,cap_relativeHlawka320Band0BoxCap560760_11,cap_relativeHlawka320Band0BoxCap560760_10,cap_relativeHlawka320Band0BoxCap560760_6,cap_relativeHlawka320Band0BoxCap560760_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560761_0 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499195527567053877442671374033826317235223117751000311309712758049430825376008219720794718763205764064247307861442256996090649796671715002036540699609677004236253943532321248068610027996637370587261287796401525697399223535269656063490674694897793 (-43325279496434299832997/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_1 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499201518361271556998740034444070156474935124627242819712639130202736450697940603513258839805467877882410095142931842878586287022483394223309552440530760061151205900184427429095838215570322369374218045387581701224939143695231206081966914451845249 (-173301416444501889/43000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_2 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499272965094041872827868820708592182320762877470971365667014830804203879018973867637515806662533484780016981101812077153887556742881735049416320990913535930019498851783232696296671274671233463781505592289124833759053351091898120389023189564838017 (-43326238984643341123857/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_3 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499281847097641893986066484925087765256610262661460685066278936101943065638159992067713866785765990295670310831508432300230947242741305186087013983029181745052262936020277617488210483901003229613217864270280676795271600789759948927571202539835650 (-43326348830247494326143/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_4 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499099909281963948390480235555515776414646894726486906799811768966182214807300718779716826328276705901042795720572562300365639996825689372290841941690462720952598045434832872617067772139307939570848457572851795910993733790390306237640477035131011 (-43324095574984391734233/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_5 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499294115202321699303139643588720006858471327539091738973417702750674768382437587043802200279267121288486110498858460392447162625623408566879108435205368522785238100775931757787194138984398973538637336618785002561498986120491678480096172690428164 (-866529994710091419/215000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_6 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499175341195236233961350781833470522002158911583387386343383607201873333471486509786286457925099469992919981428585545752059451117289900619607335213789113851083003779734302541637047439828248645960531723571214146703815467253780526960056933261357187 (-86650060818217444541817/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_7 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499109520599642331515597567178340102065582919224551922618235847959836479411067894326771903785596948250344957646330297567944226704726549753460394190759172589465470132140835903360741976135315901600496403815492122828447779241287748577179445428015364 (-43324214914622440930569/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_8 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499153722242191854854485024545582201395715600734098310456250847226220075320797779146313424125261774466869423860218120813760850802546546162551372239042362209281453001829982460291168862545421687267056111713569646487886259187474923381809270467383556 (-86649524578885785342003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_9 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499070971141202075540908342599295970255595325899078027223705746842146012703008402370502257452392316787225577510293437729641382963103920992217064939920549990538531569508142884521757904358800887254542140408923180852019473122841109842032704097874051 (-86647474864551752360469/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_10 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499218214444284388906917037145044914396736107797513419967283785621775682539365086631990841806701436870945935419675379715595766671878757539757105269665056576741586594363682443913042491733174160164891471442180204526609316371919348427251913703501955 (-86651120359392218895399/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_11 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499140646682640125160158052528479086355959009343470105003399684224774037685757195382711028274611090884047455298522454393314384376542611673644822053377747234317150166321131251768127295623691245729725422234349331740557585249887003264823126257397891 (-43324600046585646761961/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_12 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499191516339621726009816074508032332480976086270546499991499621672461197902431706997182226479244602471635191335905413581833571690036146850553025020278620264890753727220719115738490758136582234601351064585913852194916519388869917209961748648743172 (-86650459943565961694289/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_13 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499308388920717070855491724900945540838262736028093606024646494745504914845629969171154859935141076009760930615756076032688102905545121166675464477078924641055343482676835375846108315091528099515151225982020560996625411987807765200775295563780356 (-86653356403138397270781/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_14 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3499248897729448767240547360872815232407860024151648088961707278253587376535104406766597609944518883690395623128859173301069511969558385805660184340201627229329305927425593437847233518404422927709470703398289111605535478981082824404680592187511044 (-86651881338525297836961/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_15 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3496620736306433240138148419062279012171317718320105588358870351125205925273321153132324052945332222491474344140688821142323905722114303690233066760283764500964815958492488176356271796673690896837645631556338490431986661086103985096915131708002561 (-43293401028688172343843/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_16 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3498500855907191265560898404273828289509468462190355104444179283714864827107909116773087148376074942579300646502409475810597490535397604919454960456860529290054738484046284046068457683112024624470817151964193352922033216753373209318139730177872129 (-86633357170286212007997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_17 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3494731474232760737880933441529284172274406943231326088102146127474407898195620570005795166002001045904933835216191362509790222065672924696222453871413809419042321677702168386186209653770265907541099670645478707316482892233372956406601524819841281 (-135218775207310044537/33593750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_18 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3498636456231947531524580884999820326905703327962896100309256559129826330407581850020539819815915824536787430405010144164439812820299448434103851053027277105807672041540697562716285939975487587928681540990135700567461564125322036457764535036072064 (-86636714789439219145683/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_19 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3497452909717042682969839825649262903379583962290975940246023008367814459313166054025244202219546854828027242050312265748225165314479380704062702963604374892947484554299303795757165212499711515631108645665435961530729392963187587859464097642762368 (-86607406160221938650637/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_20 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3497551341070721381272145770329030460810146078121753949247089319441326618298947225490980261947363876839990009024180878987270799818365045966085564489124707610328184557507149955202234754132863184014348794384544467516700108483230288726858162328883461 (-86609846161390837195683/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_21 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3498117054373330130357132317837056656769358610263225867224169734646695741102219838848234860189891398259204406013845483038323420933185799797324556842286416285055051641406208701039727386325032975020436976327711337283563105581558492737937007741030657 (-86623852416814760544513/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_22 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3497861013037879566820895024725768861610014157818799439700471721258672161157817655528732529546456581895066239151390932757346885185452366235522927886372821048618074278076711592148944418437572544290216173973179067665351979808988589179093579109552389 (-21654378017809380095709/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_23 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3497739582243793476435078421030062652953965839283637364592302808004665979758028424364681219296868692259513935549879765925432278391866149154453981942977375758290696483283462083883697660994740089570419867272202478945201303738415645629992881630793990 (-86614505424829055471481/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_24 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3498732673596459387944436283406869674937229438330732331979664514148967344839246387220318959979066423792225121147367173592455188373423093056474806891572154225909592842781808941474373035785809739618554258557545859689510097733014378734415167645802626 (-86639099248982748857997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_25 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3497336063182878614662282277438643459308584650196081911944346672306840582618333448607201649820067503497101576647477135122001601609114297420525142793287649730927676780451264277780696226409983897714424193500785075466978317356695322957365347045527682 (-1732090262970897057/430000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_26 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3495228215261078596313965100628410941021128509492221574107125914169763281289579796400801117624492241744508099157457819957840530656649022939919145155809282502457965397017803036086289613707077320720592786117234039224619827873362842043507279146791042 (-21638078807626504284129/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560761_27 : ReplayLeaf 171 11 := (decodeReplayLeaf 16 3494072356634229195480965700588386430704109567951886486225633937733118398304679701859366145651300407283123867245494850169801973085522502469116211507303043076663110872880242753595017782783223963084144945226259767226387757589655027663830791171997826 (-86523693451835869542003/21500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560761 : ChartTree 171 11 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560761_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560761_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560761_2)))
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560761_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560761_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560761_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560761_6)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560761_7)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560761_8)))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560761_9)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560761_10)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560761_11)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560761_12)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560761_13)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560761_14)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560761_15))
            (.split 1 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560761_16)
              (.leaf leaf_relativeHlawka320Band0BoxCap560761_17)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560761_18)
              (.leaf leaf_relativeHlawka320Band0BoxCap560761_19))
            (.leaf leaf_relativeHlawka320Band0BoxCap560761_20)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560761_21)
          (.leaf leaf_relativeHlawka320Band0BoxCap560761_22)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560761_23))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560761_24)
          (.leaf leaf_relativeHlawka320Band0BoxCap560761_25))
        (.leaf leaf_relativeHlawka320Band0BoxCap560761_26))
      (.leaf leaf_relativeHlawka320Band0BoxCap560761_27))

private def supportIndex_relativeHlawka320Band0BoxCap560761 {n : ℕ} (start : ℕ) (h : start+n≤171)
    (j : Fin n) : Fin 171 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560761_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560761.support (supportIndex_relativeHlawka320Band0BoxCap560761 0 (by decide) j)).witness).Valid supportGridRelative413d128n128 (413/285:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560761_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560761.support (supportIndex_relativeHlawka320Band0BoxCap560761 64 (by decide) j)).witness).Valid supportGridRelative413d128n128 (413/285:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560761_through171 : ∀ j : Fin 43, ((model_relativeHlawka320Band0BoxCap560761.support (supportIndex_relativeHlawka320Band0BoxCap560761 128 (by decide) j)).witness).Valid supportGridRelative413d128n128 (413/285:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560761 : ∀ j, ((model_relativeHlawka320Band0BoxCap560761.support j).witness).Valid supportGridRelative413d128n128 (413/285:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560761 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560761_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560761 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560761_through128 a
    rwa [hEq] at hValid
  by_cases ht171 : j.val<171
  · let a : Fin 43 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560761 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560761_through171 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560761_0_valid : leaf_relativeHlawka320Band0BoxCap560761_0.Valid model_relativeHlawka320Band0BoxCap560761 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560761_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_1_valid : leaf_relativeHlawka320Band0BoxCap560761_1.Valid model_relativeHlawka320Band0BoxCap560761 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560761_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_2_valid : leaf_relativeHlawka320Band0BoxCap560761_2.Valid model_relativeHlawka320Band0BoxCap560761 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560761_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_3_valid : leaf_relativeHlawka320Band0BoxCap560761_3.Valid model_relativeHlawka320Band0BoxCap560761 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560761_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_4_valid : leaf_relativeHlawka320Band0BoxCap560761_4.Valid model_relativeHlawka320Band0BoxCap560761 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560761_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_5_valid : leaf_relativeHlawka320Band0BoxCap560761_5.Valid model_relativeHlawka320Band0BoxCap560761 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560761_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_6_valid : leaf_relativeHlawka320Band0BoxCap560761_6.Valid model_relativeHlawka320Band0BoxCap560761 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560761_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_7_valid : leaf_relativeHlawka320Band0BoxCap560761_7.Valid model_relativeHlawka320Band0BoxCap560761 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560761_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_8_valid : leaf_relativeHlawka320Band0BoxCap560761_8.Valid model_relativeHlawka320Band0BoxCap560761 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560761_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_9_valid : leaf_relativeHlawka320Band0BoxCap560761_9.Valid model_relativeHlawka320Band0BoxCap560761 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560761_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_10_valid : leaf_relativeHlawka320Band0BoxCap560761_10.Valid model_relativeHlawka320Band0BoxCap560761 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560761_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_11_valid : leaf_relativeHlawka320Band0BoxCap560761_11.Valid model_relativeHlawka320Band0BoxCap560761 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560761_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_12_valid : leaf_relativeHlawka320Band0BoxCap560761_12.Valid model_relativeHlawka320Band0BoxCap560761 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560761_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_13_valid : leaf_relativeHlawka320Band0BoxCap560761_13.Valid model_relativeHlawka320Band0BoxCap560761 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560761_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_14_valid : leaf_relativeHlawka320Band0BoxCap560761_14.Valid model_relativeHlawka320Band0BoxCap560761 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560761_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_15_valid : leaf_relativeHlawka320Band0BoxCap560761_15.Valid model_relativeHlawka320Band0BoxCap560761 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560761_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_16_valid : leaf_relativeHlawka320Band0BoxCap560761_16.Valid model_relativeHlawka320Band0BoxCap560761 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560761_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_17_valid : leaf_relativeHlawka320Band0BoxCap560761_17.Valid model_relativeHlawka320Band0BoxCap560761 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560761_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_18_valid : leaf_relativeHlawka320Band0BoxCap560761_18.Valid model_relativeHlawka320Band0BoxCap560761 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560761_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_19_valid : leaf_relativeHlawka320Band0BoxCap560761_19.Valid model_relativeHlawka320Band0BoxCap560761 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560761_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_20_valid : leaf_relativeHlawka320Band0BoxCap560761_20.Valid model_relativeHlawka320Band0BoxCap560761 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560761_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_21_valid : leaf_relativeHlawka320Band0BoxCap560761_21.Valid model_relativeHlawka320Band0BoxCap560761 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560761_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_22_valid : leaf_relativeHlawka320Band0BoxCap560761_22.Valid model_relativeHlawka320Band0BoxCap560761 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560761_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_23_valid : leaf_relativeHlawka320Band0BoxCap560761_23.Valid model_relativeHlawka320Band0BoxCap560761 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560761_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_24_valid : leaf_relativeHlawka320Band0BoxCap560761_24.Valid model_relativeHlawka320Band0BoxCap560761 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560761_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_25_valid : leaf_relativeHlawka320Band0BoxCap560761_25.Valid model_relativeHlawka320Band0BoxCap560761 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560761_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_26_valid : leaf_relativeHlawka320Band0BoxCap560761_26.Valid model_relativeHlawka320Band0BoxCap560761 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560761_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560761_27_valid : leaf_relativeHlawka320Band0BoxCap560761_27.Valid model_relativeHlawka320Band0BoxCap560761 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560761) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560761_27 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560761 : tree_relativeHlawka320Band0BoxCap560761.Valid model_relativeHlawka320Band0BoxCap560761 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560761_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560761_1_valid,leaf_relativeHlawka320Band0BoxCap560761_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560761_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560761_4_valid,leaf_relativeHlawka320Band0BoxCap560761_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560761_6_valid,⟨leaf_relativeHlawka320Band0BoxCap560761_7_valid,leaf_relativeHlawka320Band0BoxCap560761_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560761_9_valid,⟨leaf_relativeHlawka320Band0BoxCap560761_10_valid,leaf_relativeHlawka320Band0BoxCap560761_11_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560761_12_valid,⟨leaf_relativeHlawka320Band0BoxCap560761_13_valid,leaf_relativeHlawka320Band0BoxCap560761_14_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560761_15_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560761_16_valid,leaf_relativeHlawka320Band0BoxCap560761_17_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560761_18_valid,leaf_relativeHlawka320Band0BoxCap560761_19_valid⟩,leaf_relativeHlawka320Band0BoxCap560761_20_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560761_21_valid,leaf_relativeHlawka320Band0BoxCap560761_22_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560761_23_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560761_24_valid,leaf_relativeHlawka320Band0BoxCap560761_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560761_26_valid⟩,leaf_relativeHlawka320Band0BoxCap560761_27_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560761 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(413/128 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560761.orders model_relativeHlawka320Band0BoxCap560761.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560761,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560761.orders model_relativeHlawka320Band0BoxCap560761.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560761.orders model_relativeHlawka320Band0BoxCap560761.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560761.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560760_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560760_9_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560761.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560761.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560761,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560761.signs i (model_relativeHlawka320Band0BoxCap560761.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560761 p (129/40 : ℝ) (413/128:ℚ) (413/285:ℚ) supportGridRelative413d128n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative413d128n128,support_relativeHlawka320Band0BoxCap560761,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560761 valid_relativeHlawka320Band0BoxCap560761
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(413/128 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560760 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560761 p ha hb X h he ht

#print axioms solution
