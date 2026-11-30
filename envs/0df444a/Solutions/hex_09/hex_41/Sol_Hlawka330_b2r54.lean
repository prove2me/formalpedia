-- Prove2me | solution 1 for Hlawka330.b2r54
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:09:39.772288+00:00
-- url     : https://prove2.me/submissions/5c3c1224-c534-4042-8a63-d20275ed5a4f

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

def gridExponentsRelative2199d640n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221098368165, 10221098368168), (10443597587041, 10443597587044), (10667485104934, 10667485104937),
  (10892748668874, 10892748668877), (11119376313202, 11119376313205), (11347356348750, 11347356348753), (11576677352584, 11576677352587),
  (11807328158267, 11807328158270), (12039297846601, 12039297846604), (12272575736834, 12272575736837), (12507151378290, 12507151378293),
  (12743014542407, 12743014542410), (12980155215141, 12980155215144), (13218563589736, 13218563589739), (13458230059823, 13458230059826),
  (13699145212831, 13699145212834), (13941299823703, 13941299823706), (14184684848879, 14184684848882), (14429291420551, 14429291420554),
  (14675110841171, 14675110841174), (14922134578181, 14922134578184), (15170354258980, 15170354258983), (15419761666092, 15419761666095),
  (15670348732540, 15670348732543), (15922107537405, 15922107537408), (16175030301568, 16175030301571), (16429109383617, 16429109383620),
  (16684337275924, 16684337275927), (16940706600865, 16940706600868), (17198210107198, 17198210107201), (17456840666568, 17456840666571),
  (17716591270155, 17716591270158), (17977455025439, 17977455025442), (18239425153087, 18239425153090), (18502494983961, 18502494983964),
  (18766657956227, 18766657956230), (19031907612567, 19031907612570), (19298237597500, 19298237597503), (19565641654787, 19565641654790),
  (19834113624930, 19834113624933), (20103647442763, 20103647442766), (20374237135116, 20374237135119), (20645876818568, 20645876818571),
  (20918560697265, 20918560697268), (21192283060820, 21192283060823), (21467038282280, 21467038282283), (21742820816154, 21742820816157),
  (22019625196510, 22019625196513), (22297446035136, 22297446035139), (22576278019750, 22576278019753), (22856115912277, 22856115912280),
  (23136954547170, 23136954547173), (23418788829794, 23418788829797), (23701613734848, 23701613734851), (23985424304844, 23985424304847),
  (24270215648627, 24270215648630), (24555982939945, 24555982939948), (24842721416051, 24842721416054), (25130426376358, 25130426376361),
  (25419093181127, 25419093181130), (25708717250193, 25708717250196), (25999294061728, 25999294061731), (26290819151045, 26290819151048),
  (26583288109424, 26583288109427)
]

def supportGridRelative2199d640n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative2199d640n64[i.val]!⟩

theorem supportGridValidRelative2199d640n64 : supportGridRelative2199d640n64.Valid (2199/1559:ℚ) (2199/1559:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (549/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1119301889663/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (76756574799/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6119301889663/5000000000000 : ℝ) ^ (549/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6119301889663/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(549/160:ℚ)) ⟨6119301889663, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6886867637653/5000000000000 : ℝ) ^ (549/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6886867637653/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(549/160:ℚ)) ⟨6886867637653, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (549/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(38798849/31110000:ℚ),(2210005243/1037000000:ℚ),(361943/500000:ℚ),(1119301889663/5000000000000:ℚ),(76756574799/500000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0540_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18569/10000000:ℚ),(18569/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0540_0_valid : cap_relativeHlawka330Band2Box0540_0.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0540_0) (p:=(549/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0540_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34437/100000000:ℚ),(18569/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0540_1_valid : cap_relativeHlawka330Band2Box0540_1.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0540_1) (p:=(549/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(738521783/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0540_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999621866931/2000000000000:ℚ),(336943/100000000:ℚ),(2321/1250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0540_2_valid : cap_relativeHlawka330Band2Box0540_2.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0540_2) (p:=(549/160:ℚ)) (caps:=![⟨(738521783/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0540_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999621866931/2000000000000:ℚ),(336943/100000000:ℚ),(6887/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0540_3_valid : cap_relativeHlawka330Band2Box0540_3.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0540_3) (p:=(549/160:ℚ)) (caps:=![⟨(738521783/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(738521783/10000000000000:ℚ),(738521783/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(738521783/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0540_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996218883193/10000000000000:ℚ),(13477/4000000:ℚ),(13477/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0540_4_valid : cap_relativeHlawka330Band2Box0540_4.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0540_4) (p:=(549/160:ℚ)) (caps:=![⟨(738521783/10000000000000:ℚ),(738521783/10000000000000:ℚ)⟩,⟨(738521783/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(738521783/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0540_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(623729540309/625000000000:ℚ),(905939/50000000:ℚ),(37117/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0540_5_valid : cap_relativeHlawka330Band2Box0540_5.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0540_5) (p:=(549/160:ℚ)) (caps:=![⟨(3983295141/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(3983295141/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0540_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7803/781250:ℚ),(18569/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0540_6_valid : cap_relativeHlawka330Band2Box0540_6.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0540_6) (p:=(549/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(3983295141/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0540_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623729540309/625000000000:ℚ),(998223/100000000:ℚ),(905939/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0540_7_valid : cap_relativeHlawka330Band2Box0540_7.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0540_7) (p:=(549/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(859372901/100000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(859372901/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0540_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7803/781250:ℚ),(7803/781250:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0540_8_valid : cap_relativeHlawka330Band2Box0540_8.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0540_8) (p:=(549/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(859372901/100000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(859372901/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0540 : ChartReplay 64 109 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2199d640n64 (by decide) (2199/1559:ℚ) 19837755510242570205266939551656911148691034687852708145129011766220270500777014184010179093214130108258857022954843095162518248588467992854794070368168375513621828466580672896927349943718533067071021440784545761607715543277243747043182951645097449968651364819089597228651159059410769927375317530869235781122711781429942434554934202886580651999133973843963179846691033324408330771427273210124897519183256200221772123495608134769486405461125356246823773516218928864092196585111663934581107368699148475608838140592903692590705885557585237503433768820484248459704477666122510678528982213704945826611278556973499591939751956589428542630233545760855158268270681467777183200115474996692924722298567288791574115003372473017324229729451998846102077713418215297876756577638296478220755182024464396711784979735823207641061587431338993460970195901169623740057279120353013058232398474068803002194878955311493398830301756343934979424224988026832262557624648554870126519825813904761203459014412509138384071300363812423212753623779458324629870516089646921323923064878191618655811652939907573612625182119408432144585241489499633048899629348544561897121362330134044988832231998040585753010214601500282966878795561925708503031393936582399211434002415023878763684694636068672155459693632528727292982648336322061889262144509778900172014414859232015717414936241201038595659983352920965353961789274911793857580418935079647470162989463375833868948890001581488314523226843538881491078720892160182647951236884887150562796041899496950015723854225660980721466470307920870652076224072681059405358607176815718045398893148514257133831355465368722448956000119182228603783833339372118530129381225753474792597267996724403767249856950945167874517267464488996866270064615841042031672350233486500634352537705766683191365094875682072367627367941598993925061941108298537598796168972294533432742061892690942681234417914704798721956959678308557915140288043606594066026689943442039251680940531439247576918959088474665715561111234200721164783147792548239220186853101262453999533293151161604418073935451952787874464867312786855726757704360236304436051934842553814293809951176642110685787768743080606185128959875335072611500643990593134615371133520110270924696263474806411306822733359202841118020730885806619884599753480884411048643913309006449092662494074804604748529854422950848804588196172484266933007987672057072561849711748996626520096707763836273858028735002713018794835396739722406908924536579632579908011968166233056907038443152664161499380429704785057762853959341608718620770213851757628583058543341048263471949105030755256818398965876053675850766286855947445193978680583207100052385000412006340226722770122168625542268782828417881327217066569912295401462470785409943731974680794677563611256870305013170723834246714293596998345158949218004486913733263849955 j.val
  caps := ![cap_relativeHlawka330Band2Box0540_0,cap_relativeHlawka330Band2Box0540_1,cap_relativeHlawka330Band2Box0540_2,cap_relativeHlawka330Band2Box0540_3,cap_relativeHlawka330Band2Box0540_4,cap_relativeHlawka330Band2Box0540_5,cap_relativeHlawka330Band2Box0540_6,cap_relativeHlawka330Band2Box0540_7,cap_relativeHlawka330Band2Box0540_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0540_0 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3891071089217010094510404493512226633566972770196510779046898724497709109167419470784069886188523207545342560494055952344736028195371639093373410805295088401312639922151580981224908623792803566497892868894499392293197171759665556817230002624004352 (-7261605476307218328783/1620312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_1 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3890801529524175047905723204086604083716216351522025185449122407395652572321056047417584892459776351768242132413854308112225278478306958364435542254435155650151890067539916024174548736877837014355239239225875374171372569621787302035123322839236864 (-14522204898643111966941/3240625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_2 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3891255553585032437034399024021927312690486173306891782352848420611729114693427606001241181454294997724411473615653677436422873744026213124589093011150957274495472460184718603531849606199351458341948247810900115260993616071184482123863402926968961 (-29047798741718970136467/6481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_3 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3891648732014190071770828005487886754683453901878047686008844470890603264484693869994215490456340045223830267163653673860511457562358700390581296710195385000153994912520553478302559898413091603799852260580546922331581333281837447817681644610674819 (-5810146717175168352159/1296250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_4 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3892120285659864645335530372915711015332063392978264803412667717405621749514577858047687540865925549952101927602607969042018156351784684009750107375373603246989172490626375898802327229021449728021296698762082505226392521394646214086784681632727300 (-3631781771869319302617/810156250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_5 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3892072802103961846321890153036937253398755567792293781248314637621666219989919753553043491063142735811277098855441287746427889211822897150751607525469212672230558861160982931973052731865155229457633042758764938108332992988941625597887796916388096 (-29053899300394304503389/6481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_6 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3892042952320602264998586218242329322729490853575662103203473351759117232477129912937705902918091250154562751324001659442553863812469295591103167068437708516344551201503875710595323014560759110555965296799589092526589060651698514230232167739425024 (-46485882367690594173/10370000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_7 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3891895135985029461233472582611314663981432201679555954484546779713221293576620424156708014009405414301101304083718792835726735143043693738884751347096277244911472999398240309069924972170148344238554690476752637855527359505577601555470098200920320 (-29052573202428896507223/6481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_8 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3890932337213557026432743421052405848535299101340975676405640102415942592702546360952787540414431169148451903281915502831761694786192862398030177127813505298716867024881145856021508626745025756555058541836948043682556668768448042042935230324387968 (-453834155591528238873/101269531250000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_9 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3890624071780693523256773699168321034086570618365286573215143796925472647457210359173658497410518767416819681984349604354817019764947461206080539535570934435072677619165497811267166904942098546714013741590750316061536605605601036892219712791068800 (-1815192795847950211413/405078125000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_10 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3892082231093121577660818439043077397539190407009516019586406581885757932495259189182704657040685070721265089669051388904349249468152024222194964305786331964063068369841949736077864911603628483655883995612277156251004127401622178830545998559084672 (-14526984772487304242049/3240625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_11 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3891764614811892892704157031823686883380002427847195766236668843231214942979186033209149566588291976024122484196119700513280519194675424100854206520674292797880948138086952410085931901887152158258053090249877531955220473201566354252754333530615938 (-2905159909628409895149/648125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_12 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3891537824180380265120521158510094324008465292279246890504909285753319337767997467657522928382468021601420952279886941831706407442468312662047694650689864897313426250931917923049628535879758983408205807789195722947774509164126750380917160383897730 (-2904990546256102806351/648125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_13 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3890149939488812079429041774039522386551023811341723929815477763234936860911759852413141327178283367280492301807097688520608584803895692820919391260199508532613687454126563501302331280707131574018030219171828461900146607683507091214475975383449864 (-907485797262687004227/202539062500000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0540_14 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3892106845443274052244058132762532627301870791732242163656906522119517133759828662105581464785020446640416836191665571344404962043228765873891312286734745236298217311334491786719126272324559377035584943716842676488616203887343150394563556257431816 (-1452707663392673971887/324062500000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0540 : ChartTree 109 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band2Box0540_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band2Box0540_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band2Box0540_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band2Box0540_3)
                      (.leaf leaf_relativeHlawka330Band2Box0540_4)))))
              (.leaf leaf_relativeHlawka330Band2Box0540_5))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0540_6)
              (.leaf leaf_relativeHlawka330Band2Box0540_7)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0540_8)
              (.leaf leaf_relativeHlawka330Band2Box0540_9))
            (.leaf leaf_relativeHlawka330Band2Box0540_10)))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0540_11)
          (.leaf leaf_relativeHlawka330Band2Box0540_12)))
      (.leaf leaf_relativeHlawka330Band2Box0540_13))
    (.leaf leaf_relativeHlawka330Band2Box0540_14)

private def supportIndex_relativeHlawka330Band2Box0540 {n : ℕ} (start : ℕ) (h : start+n≤109)
    (j : Fin n) : Fin 109 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0540_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0540.support (supportIndex_relativeHlawka330Band2Box0540 0 (by decide) j)).witness).Valid supportGridRelative2199d640n64 (2199/1559:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0540_through109 : ∀ j : Fin 45, ((model_relativeHlawka330Band2Box0540.support (supportIndex_relativeHlawka330Band2Box0540 64 (by decide) j)).witness).Valid supportGridRelative2199d640n64 (2199/1559:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0540 : ∀ j, ((model_relativeHlawka330Band2Box0540.support j).witness).Valid supportGridRelative2199d640n64 (2199/1559:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0540 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0540_through64 a
    rwa [hEq] at hValid
  by_cases ht109 : j.val<109
  · let a : Fin 45 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0540 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0540_through109 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0540_0_valid : leaf_relativeHlawka330Band2Box0540_0.Valid model_relativeHlawka330Band2Box0540 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0540_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_1_valid : leaf_relativeHlawka330Band2Box0540_1.Valid model_relativeHlawka330Band2Box0540 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0540_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_2_valid : leaf_relativeHlawka330Band2Box0540_2.Valid model_relativeHlawka330Band2Box0540 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0540_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_3_valid : leaf_relativeHlawka330Band2Box0540_3.Valid model_relativeHlawka330Band2Box0540 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0540_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_4_valid : leaf_relativeHlawka330Band2Box0540_4.Valid model_relativeHlawka330Band2Box0540 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0540_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_5_valid : leaf_relativeHlawka330Band2Box0540_5.Valid model_relativeHlawka330Band2Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0540_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_6_valid : leaf_relativeHlawka330Band2Box0540_6.Valid model_relativeHlawka330Band2Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0540_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_7_valid : leaf_relativeHlawka330Band2Box0540_7.Valid model_relativeHlawka330Band2Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0540_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_8_valid : leaf_relativeHlawka330Band2Box0540_8.Valid model_relativeHlawka330Band2Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0540_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_9_valid : leaf_relativeHlawka330Band2Box0540_9.Valid model_relativeHlawka330Band2Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0540_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_10_valid : leaf_relativeHlawka330Band2Box0540_10.Valid model_relativeHlawka330Band2Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0540_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_11_valid : leaf_relativeHlawka330Band2Box0540_11.Valid model_relativeHlawka330Band2Box0540 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0540_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_12_valid : leaf_relativeHlawka330Band2Box0540_12.Valid model_relativeHlawka330Band2Box0540 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0540_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_13_valid : leaf_relativeHlawka330Band2Box0540_13.Valid model_relativeHlawka330Band2Box0540 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0540_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0540_14_valid : leaf_relativeHlawka330Band2Box0540_14.Valid model_relativeHlawka330Band2Box0540 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0540) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band2Box0540_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0540 : tree_relativeHlawka330Band2Box0540.Valid model_relativeHlawka330Band2Box0540 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0540_0_valid,⟨leaf_relativeHlawka330Band2Box0540_1_valid,⟨leaf_relativeHlawka330Band2Box0540_2_valid,⟨leaf_relativeHlawka330Band2Box0540_3_valid,leaf_relativeHlawka330Band2Box0540_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0540_5_valid⟩,⟨leaf_relativeHlawka330Band2Box0540_6_valid,leaf_relativeHlawka330Band2Box0540_7_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0540_8_valid,leaf_relativeHlawka330Band2Box0540_9_valid⟩,leaf_relativeHlawka330Band2Box0540_10_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0540_11_valid,leaf_relativeHlawka330Band2Box0540_12_valid⟩⟩,leaf_relativeHlawka330Band2Box0540_13_valid⟩,leaf_relativeHlawka330Band2Box0540_14_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0540 (p : ℝ) (hpa : (549/160 : ℝ)≤p) (hpb : p≤(2199/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (38798849/31110000 : ℝ) (2210005243/1037000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0540.orders model_relativeHlawka330Band2Box0540.signs := by
    simpa only [model_relativeHlawka330Band2Box0540,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0540.orders model_relativeHlawka330Band2Box0540.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0540.orders model_relativeHlawka330Band2Box0540.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0540.caps j).Valid (549/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0540_0_valid
    · exact cap_relativeHlawka330Band2Box0540_1_valid
    · exact cap_relativeHlawka330Band2Box0540_2_valid
    · exact cap_relativeHlawka330Band2Box0540_3_valid
    · exact cap_relativeHlawka330Band2Box0540_4_valid
    · exact cap_relativeHlawka330Band2Box0540_5_valid
    · exact cap_relativeHlawka330Band2Box0540_6_valid
    · exact cap_relativeHlawka330Band2Box0540_7_valid
    · exact cap_relativeHlawka330Band2Box0540_8_valid
  have hExtra : model_relativeHlawka330Band2Box0540.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0540.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0540,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0540.signs i (model_relativeHlawka330Band2Box0540.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0540 p (549/160 : ℝ) (2199/640:ℚ) (2199/1559:ℚ) supportGridRelative2199d640n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2199d640n64,support_relativeHlawka330Band2Box0540,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0540 valid_relativeHlawka330Band2Box0540
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (549/160 : ℝ)≤p) (hb : p≤(2199/640 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (38798849/31110000 : ℝ) (2210005243/1037000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0540 p ha hb X h he ht

#print axioms solution
