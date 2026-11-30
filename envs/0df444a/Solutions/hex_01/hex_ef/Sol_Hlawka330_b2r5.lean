-- Prove2me | solution 1 for Hlawka330.b2r5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:38:52.109609+00:00
-- url     : https://prove2.me/submissions/79b667f1-5a08-4a1a-8775-eec0520bbf17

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

def gridExponentsRelative273d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221730398324, 10221730398327), (10444879343477, 10444879343480), (10669434210821, 10669434210824),
  (10895382675428, 10895382675431), (11122712700653, 11122712700656), (11351412527295, 11351412527298), (11581470663317, 11581470663320),
  (11812875874086, 11812875874089), (12045617173106, 12045617173109), (12279683813197, 12279683813200), (12515065278118, 12515065278121),
  (12751751274571, 12751751274574), (12989731724606, 12989731724609), (13228996758361, 13228996758364), (13469536707153, 13469536707156),
  (13711342096867, 13711342096870), (13954403641659, 13954403641662), (14198712237925, 14198712237928), (14444258958543, 14444258958546),
  (14691035047358, 14691035047361), (14939031913909, 14939031913912), (15188241128375, 15188241128378), (15438654416732, 15438654416735),
  (15690263656115, 15690263656118), (15943060870362, 15943060870365), (16197038225744, 16197038225747), (16452188026864, 16452188026867),
  (16708502712715, 16708502712718), (16965974852897, 16965974852900), (17224597143975, 17224597143978), (17484362405983, 17484362405986),
  (17745263579049, 17745263579052), (18007293720162, 18007293720165), (18270446000042, 18270446000045), (18534713700140, 18534713700143),
  (18800090209734, 18800090209737), (19066569023138, 19066569023141), (19334143737010, 19334143737013), (19602808047746, 19602808047749),
  (19872555748976, 19872555748979), (20143380729141, 20143380729144), (20415276969152, 20415276969155), (20688238540131, 20688238540134),
  (20962259601228, 20962259601231), (21237334397507, 21237334397510), (21513457257906, 21513457257909), (21790622593260, 21790622593263),
  (22068824894393, 22068824894396), (22348058730264, 22348058730267), (22628318746177, 22628318746180), (22909599662049, 22909599662052),
  (23191896270725, 23191896270728), (23475203436354, 23475203436357), (23759516092806, 23759516092809), (24044829242146, 24044829242149),
  (24331137953144, 24331137953147), (24618437359844, 24618437359847), (24906722660155, 24906722660158), (25195989114508, 25195989114511),
  (25486232044528, 25486232044531), (25777446831765, 25777446831768), (26069628916444, 26069628916447), (26362773796268, 26362773796271),
  (26656877025239, 26656877025242)
]

def supportGridRelative273d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative273d80n64[i.val]!⟩

theorem supportGridValidRelative273d80n64 : supportGridRelative273d80n64.Valid (273/193:ℚ) (273/193:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (17/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (11306742163/50000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1552980119343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (61306742163/50000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(61306742163/50000000000:ℚ)) (y:=(2:ℚ)) (p:=(17/5:ℚ)) ⟨61306742163, 50000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13814328551943/10000000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13814328551943/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(17/5:ℚ)) ⟨13814328551943, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (17/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(12359/10000:ℚ),(2150439/1000000:ℚ),(361943/500000:ℚ),(11306742163/50000000000:ℚ),(1552980119343/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0050_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0050_0_valid : cap_relativeHlawka330Band2Box0050_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0050_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0050_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0050_1_valid : cap_relativeHlawka330Band2Box0050_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0050_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0050_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(39971/20000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0050_2_valid : cap_relativeHlawka330Band2Box0050_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0050_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0050_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(525917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0050_3_valid : cap_relativeHlawka330Band2Box0050_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0050_3) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0050_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0050_4_valid : cap_relativeHlawka330Band2Box0050_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0050_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0050_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(9469/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0050_5_valid : cap_relativeHlawka330Band2Box0050_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0050_5) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0050_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9985648981647/10000000000000:ℚ),(1186077/100000000:ℚ),(180917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0050_6_valid : cap_relativeHlawka330Band2Box0050_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0050_6) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0050_7 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4979349676341/5000000000000:ℚ),(524721/20000000:ℚ),(361191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0050_7_valid : cap_relativeHlawka330Band2Box0050_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0050_7) (p:=(17/5:ℚ)) (caps:=![⟨(33744603149/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0050_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(39971/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0050_8_valid : cap_relativeHlawka330Band2Box0050_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0050_8) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0050_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9957402570101/10000000000000:ℚ),(475953/25000000:ℚ),(475953/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0050_9_valid : cap_relativeHlawka330Band2Box0050_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0050_9) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0050 : ChartReplay 64 102 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n64 (by decide) (273/193:ℚ) 2437742950546888465893964468732145802258876076655156484350319594718124848555365820281624138694198260865689657558149180168914143544807833005048188137431128535546821202461776677435006731977858748038158590097392279752914024876907375403830530074171971120326616245556615189490111607283072798303784146501209296043176260760949567094104712303294917590017785078809167978353812965484282261032476073803138534901234545025531527800325054264461896555822787758721790126144650445779927822773994179978500247886739356589328146174886624660960119984202219114493542426245117501729344577480936690967382425232934791947055717153706797097950900269434300069718533081183725446914834032376196529235765591699364074737132654247082901385478097946055116109338714660253752179675847547039008859744875139080890397792765658423253354697159276693655149520224968691710147126020371744787012143049352490929305926721043559168111340356740856814982802033137855818406412334894064448033174433461946823708956469256731857712129906615704944609003360876823027703018141599562654559085008756784665229665533700859802488561775696442357389573256321555818366460916454538102881884886285989187005010423367602415688345468496536481694687828938571436244472731855570451845127294131156270409970318246449927504266844978329131394925646168082669615217477813644874504133552109176299533583811166968391232261536203775479593850622926605048869121232306227846539122361359621990404199983151450679862775688678699368334445822198646165735092350216364868132677574037914088925010043475046083444719879244947535092419990931523586435064468800700521688743771195755554757214428961659214443577803492469498657817240522471157552225453765048650130291848774395145908499282903049859972482771240255351991550817540739480822112586093472082563504994794097963421383913113917744995206575425086112381691725605396497860638208466481633506663814890937908843087137348050204188134274144742636423525540918164988985352125597923193111124050080933040610665202258102513984682093314214096361090906715260021498726915864916898997656688762919096573245285142895731054698388235566578143266316263451256369617310455184172834458556092718928294498627068321367829037765313531183327090424960085516936650040800331248381371683398791312465447381200461376715154483128797916189647972111353828329503804138835437433974913220008925270390628613484844919412813023039487724293691770719254860349893246152357049432177304695549622282346723435969884900294054696090105597740877894711606138418946026090452055723999833251795310260250157127354009980164965830335714752247944534522770379734208521283595747989447644544120265331625979085225513019206888281219411310366887292943348324 j.val
  caps := ![cap_relativeHlawka330Band2Box0050_0,cap_relativeHlawka330Band2Box0050_1,cap_relativeHlawka330Band2Box0050_2,cap_relativeHlawka330Band2Box0050_3,cap_relativeHlawka330Band2Box0050_4,cap_relativeHlawka330Band2Box0050_5,cap_relativeHlawka330Band2Box0050_6,cap_relativeHlawka330Band2Box0050_7,cap_relativeHlawka330Band2Box0050_8,cap_relativeHlawka330Band2Box0050_9]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0050_0 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3832348178236598582418582791834855631710427804111736701878319699147484991675507241426648125043019820775081224981230986147894700533221967776721272517487458408139091300312222346841015030268606438324809010166679024649721340496966575228066089936552192 (-55174661211720777/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_1 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3829796099900139825895015272211063191220894784324547225483452408423080760717379051719670690296669322755979917119635907932213160084771458890371939316013822606795594632736816628292216301403329241229813438814502124868463365904285979090917357300154624 (-220551670827283599/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_2 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3824172359040084157261796684066116159499737550362231559860068308194386409386735950958387667361759468152495594456028839964529342715267083035064332998659010745334156949123589846540844165783247792816623460301228145593533526798337536046297804096520320 (-27528476387112357/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_3 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3832376387063281924139646195467270115838461266539745529092084344636997680835596778544306061398254511712680178758982365668073891596064350860494374083583091763758598039528726186257912968787826687402568826810436285593160469052464977500905563638661380 (-689688333537471/156250000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_4 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3833442852621640234564950058421026591266562196178950376401873516149204577266487828943966790630992305632755385718304660119108014847980553804871479759751400829787337315123867967847207158586138018725632473408958632614575088095279397347914570584752385 (-110380843374551877/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_5 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3833587048433751062075049715877529667365144791322856103969398761857360933456425795246274179871068389944622920884336185505944683634758795508343375427101208810218696533318680636232599336265861594623666813925410146742315980713432079724485559962763521 (-110384994931551237/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_6 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3831944581034889773559727617027240002333169570360201674708299291018446827696729804830420230192526471359045621546155014371670863591782444571864178162445827627745764533875441203115774367704060511603626211817381303823746669311802121589036532222066945 (-110337699184770073/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_7 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3828952309558135103652668709974264898992546224527185739767296848556562596476106274851457040394056854467066859755606264590063838196500671936535556707113850011724248418275868846481168759649552220039834828284093813593852159490505820024317354141053058 (-220503076637426017/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_8 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3833311159336590651203728462951100711173525691162302178535709187228963469862924596646687241698569767874991495538956987506382645630742050349333073443234801132992696990956443109965385901485947451998771822775955539534318200674118022947858816035127553 (-220754097361901829/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_9 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3828670429666757916808492415331064263043921492136822308348525234721737796336585692432775406305393790892492651598101983762679632393049473890599556519163220346340972357360705395201029125674333088164656783617367475711630906230808959611020639733362818 (-11024342218297857/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_10 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3832768705943703919480892909936480428758399126469464378762921288234018416292844100638885833772350723830206697109271849328261187390332389313955870461220021939853419316413944844732670286879116733969722118705237076307707221885280749093469668190388481 (-220722858864915377/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_11 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3832173455420911719480905856487181620559827348628850132527762888917794481615190299971043683903457333722459783492806022747665991189591291784408057494232240397307544085278226081812114218903573206840154377389845040667220055533937646524276481205928193 (-220688580190689667/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_12 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3830476888545577721357206681602368972598067776120457521988817061114584745244970335154023446842349660115377276675733859688017106882294021610441865845845968281128518379529094507229127545050156825002531821445534776680615610054706108280201186084450434 (-27573860018176141/6250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_13 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3833541857007809788483888396887738160756872224680361727689125090204108543137552358238057585362503164844188721327816849715097202396039585688295267672407617206772747580434072700013960186235811453811575124462176693620342824116226439496609903114772608 (-55191847575535319/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_14 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3832489066088424744998464492800331824139584485866508636801062088557287886368692438630502450382116189032054583896744005441566819844201705343782995115996891521605368568947918610990302369623479142517670277261322738278947257243496543679941688034660480 (-44141351610946557/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_15 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3833311185383522028995975060155362614693708726826939159348950925414662627618843343850393570846410616790345674988716330113113004261270149325239398911225136226618647588654384251447717299995348885910246281734568815652363348486735583032303366901793025 (-22075409962265319/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_16 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3833311211430453482392077766300986583961902628918285023644797293471620737009511962470821610084870113366676169017487343813821962272777715299287976585289236401124025049578241216891255080378283884269738202737668489763493861326946005423712011543838977 (-110377051479095959/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_17 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3830671198653660323234684424807052122235921725740437867250533873988301872077047058800131164974995389347516662265820849735653655933413045674112362882086426576971825631678958833907666175792311960651374258933178548560149781303265208116933845474263170 (-352963311045063/80000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_18 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3832173429373980650780140174326847091502907887609500848714940876443796308655865951373805766182866114080857197253810820952412372929187878722849968006091054764983695293063311204596082145272126095249233800293464064441285693951916868076035272147927297 (-44137715249635047/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_19 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3832173429373980650780145957907434525931057426517820733116132304958435471183390729573013785423459779740659049701667296423811254440382964273930146769743308355436140113474207923897684765569519537342375266592371548489147311024203160196230544683892993 (-110344288693443631/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_20 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3830396403527618418562348685597441543010176705459283419355839196150906907166628649917792415689023636084267988059895991380559923216397628915423151401922525435894467865480638150334270284468927015499000398425612423733079193848144956204492032728711298 (-44117248479770499/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_21 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3833574598000552028940538518219142885571708341938838281821409616584048286409796278827967143827763351854554557911432716771958378681138605163207276990541326671077942853428433755282812898565611354186322942814146227649176742009295609946535651770736768 (-689903962354269/156250000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0050_22 : ReplayLeaf 102 10 := (decodeReplayLeaf 16 3832546187008937711211366595707771850311600888614422321538749083595421611051403922912695286039498148338693494467588217250290398112668598792736420390663080408179442114650797231275322835616117519471703780704236849518084376912744255263050292751171712 (-55177510776170781/12500000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0050 : ChartTree 102 10 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band2Box0050_0)
          (.leaf leaf_relativeHlawka330Band2Box0050_1))
        (.leaf leaf_relativeHlawka330Band2Box0050_2))
      (.leaf leaf_relativeHlawka330Band2Box0050_3))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.split 0 true
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band2Box0050_4)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band2Box0050_5)
                  (.leaf leaf_relativeHlawka330Band2Box0050_6)))
              (.leaf leaf_relativeHlawka330Band2Box0050_7))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band2Box0050_8)
              (.leaf leaf_relativeHlawka330Band2Box0050_9)))
          (.split 0 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band2Box0050_10)
              (.leaf leaf_relativeHlawka330Band2Box0050_11))
            (.leaf leaf_relativeHlawka330Band2Box0050_12)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band2Box0050_13)
          (.leaf leaf_relativeHlawka330Band2Box0050_14)))
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band2Box0050_15)
              (.leaf leaf_relativeHlawka330Band2Box0050_16))
            (.leaf leaf_relativeHlawka330Band2Box0050_17))
          (.split 0 true
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band2Box0050_18)
              (.leaf leaf_relativeHlawka330Band2Box0050_19))
            (.leaf leaf_relativeHlawka330Band2Box0050_20)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band2Box0050_21)
          (.leaf leaf_relativeHlawka330Band2Box0050_22))))

private def supportIndex_relativeHlawka330Band2Box0050 {n : ℕ} (start : ℕ) (h : start+n≤102)
    (j : Fin n) : Fin 102 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0050_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0050.support (supportIndex_relativeHlawka330Band2Box0050 0 (by decide) j)).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0050_through102 : ∀ j : Fin 38, ((model_relativeHlawka330Band2Box0050.support (supportIndex_relativeHlawka330Band2Box0050 64 (by decide) j)).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0050 : ∀ j, ((model_relativeHlawka330Band2Box0050.support j).witness).Valid supportGridRelative273d80n64 (273/193:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0050 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0050_through64 a
    rwa [hEq] at hValid
  by_cases ht102 : j.val<102
  · let a : Fin 38 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0050 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0050_through102 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0050_0_valid : leaf_relativeHlawka330Band2Box0050_0.Valid model_relativeHlawka330Band2Box0050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0050_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_1_valid : leaf_relativeHlawka330Band2Box0050_1.Valid model_relativeHlawka330Band2Box0050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0050_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_2_valid : leaf_relativeHlawka330Band2Box0050_2.Valid model_relativeHlawka330Band2Box0050 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0050_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_3_valid : leaf_relativeHlawka330Band2Box0050_3.Valid model_relativeHlawka330Band2Box0050 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0050_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_4_valid : leaf_relativeHlawka330Band2Box0050_4.Valid model_relativeHlawka330Band2Box0050 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0050_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_5_valid : leaf_relativeHlawka330Band2Box0050_5.Valid model_relativeHlawka330Band2Box0050 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0050_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_6_valid : leaf_relativeHlawka330Band2Box0050_6.Valid model_relativeHlawka330Band2Box0050 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0050_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_7_valid : leaf_relativeHlawka330Band2Box0050_7.Valid model_relativeHlawka330Band2Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0050_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_8_valid : leaf_relativeHlawka330Band2Box0050_8.Valid model_relativeHlawka330Band2Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band2Box0050_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_9_valid : leaf_relativeHlawka330Band2Box0050_9.Valid model_relativeHlawka330Band2Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0050_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_10_valid : leaf_relativeHlawka330Band2Box0050_10.Valid model_relativeHlawka330Band2Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0050_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_11_valid : leaf_relativeHlawka330Band2Box0050_11.Valid model_relativeHlawka330Band2Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0050_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_12_valid : leaf_relativeHlawka330Band2Box0050_12.Valid model_relativeHlawka330Band2Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0050_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_13_valid : leaf_relativeHlawka330Band2Box0050_13.Valid model_relativeHlawka330Band2Box0050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band2Box0050_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_14_valid : leaf_relativeHlawka330Band2Box0050_14.Valid model_relativeHlawka330Band2Box0050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0050_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_15_valid : leaf_relativeHlawka330Band2Box0050_15.Valid model_relativeHlawka330Band2Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0050_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_16_valid : leaf_relativeHlawka330Band2Box0050_16.Valid model_relativeHlawka330Band2Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0050_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_17_valid : leaf_relativeHlawka330Band2Box0050_17.Valid model_relativeHlawka330Band2Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0050_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_18_valid : leaf_relativeHlawka330Band2Box0050_18.Valid model_relativeHlawka330Band2Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0050_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_19_valid : leaf_relativeHlawka330Band2Box0050_19.Valid model_relativeHlawka330Band2Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0050_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_20_valid : leaf_relativeHlawka330Band2Box0050_20.Valid model_relativeHlawka330Band2Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0050_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_21_valid : leaf_relativeHlawka330Band2Box0050_21.Valid model_relativeHlawka330Band2Box0050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band2Box0050_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0050_22_valid : leaf_relativeHlawka330Band2Box0050_22.Valid model_relativeHlawka330Band2Box0050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0050_22 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0050 : tree_relativeHlawka330Band2Box0050.Valid model_relativeHlawka330Band2Box0050 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0050_0_valid,leaf_relativeHlawka330Band2Box0050_1_valid⟩,leaf_relativeHlawka330Band2Box0050_2_valid⟩,leaf_relativeHlawka330Band2Box0050_3_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0050_4_valid,⟨leaf_relativeHlawka330Band2Box0050_5_valid,leaf_relativeHlawka330Band2Box0050_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0050_7_valid⟩,⟨leaf_relativeHlawka330Band2Box0050_8_valid,leaf_relativeHlawka330Band2Box0050_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0050_10_valid,leaf_relativeHlawka330Band2Box0050_11_valid⟩,leaf_relativeHlawka330Band2Box0050_12_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0050_13_valid,leaf_relativeHlawka330Band2Box0050_14_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0050_15_valid,leaf_relativeHlawka330Band2Box0050_16_valid⟩,leaf_relativeHlawka330Band2Box0050_17_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0050_18_valid,leaf_relativeHlawka330Band2Box0050_19_valid⟩,leaf_relativeHlawka330Band2Box0050_20_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0050_21_valid,leaf_relativeHlawka330Band2Box0050_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0050 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0050.orders model_relativeHlawka330Band2Box0050.signs := by
    simpa only [model_relativeHlawka330Band2Box0050,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0050.orders model_relativeHlawka330Band2Box0050.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0050.orders model_relativeHlawka330Band2Box0050.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0050.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0050_0_valid
    · exact cap_relativeHlawka330Band2Box0050_1_valid
    · exact cap_relativeHlawka330Band2Box0050_2_valid
    · exact cap_relativeHlawka330Band2Box0050_3_valid
    · exact cap_relativeHlawka330Band2Box0050_4_valid
    · exact cap_relativeHlawka330Band2Box0050_5_valid
    · exact cap_relativeHlawka330Band2Box0050_6_valid
    · exact cap_relativeHlawka330Band2Box0050_7_valid
    · exact cap_relativeHlawka330Band2Box0050_8_valid
    · exact cap_relativeHlawka330Band2Box0050_9_valid
  have hExtra : model_relativeHlawka330Band2Box0050.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0050.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0050,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0050.signs i (model_relativeHlawka330Band2Box0050.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0050 p (17/5 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n64,support_relativeHlawka330Band2Box0050,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0050 valid_relativeHlawka330Band2Box0050
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(273/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0050 p ha hb X h he ht

#print axioms solution
