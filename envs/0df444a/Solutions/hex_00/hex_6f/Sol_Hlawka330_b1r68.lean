-- Prove2me | solution 1 for Hlawka330.b1r68
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:04:47.346167+00:00
-- url     : https://prove2.me/submissions/617649d2-36ee-4b69-8d82-b8c5071e4d9a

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

def gridExponentsRelative217d64n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222331510409, 10222331510412), (10446098470509, 10446098470512), (10671288187623, 10671288187626),
  (10897888269691, 10897888269694), (11125886613817, 11125886613820), (11355271395419, 11355271395422), (11586031057927, 11586031057930),
  (11818154303011, 11818154303014), (12051630081291, 12051630081294), (12286447583506, 12286447583509), (12522596232116, 12522596232119),
  (12760065673296, 12760065673299), (12998845769319, 12998845769322), (13238926591287, 13238926591290), (13480298412203, 13480298412206),
  (13722951700351, 13722951700354), (13966877112980, 13966877112983), (14212065490261, 14212065490264), (14458507849518, 14458507849521),
  (14706195379696, 14706195379699), (14955119436081, 14955119436084), (15205271535228, 15205271535231), (15456643350108, 15456643350111),
  (15709226705461, 15709226705464), (15963013573324, 15963013573327), (16217996068754, 16217996068757), (16474166445713, 16474166445716),
  (16731517093118, 16731517093121), (16990040531043, 16990040531046), (17249729407075, 17249729407078), (17510576492798, 17510576492801),
  (17772574680418, 17772574680421), (18035716979512, 18035716979515), (18299996513897, 18299996513900), (18565406518614, 18565406518617),
  (18831940337020, 18831940337023), (19099591417986, 19099591417989), (19368353313195, 19368353313198), (19638219674535, 19638219674538),
  (19909184251577, 19909184251580), (20181240889153, 20181240889156), (20454383525002, 20454383525005), (20728606187507, 20728606187510),
  (21003902993499, 21003902993502), (21280268146145, 21280268146148), (21557695932894, 21557695932897), (21836180723493, 21836180723496),
  (22115716968078, 22115716968081), (22396299195308, 22396299195311), (22677922010572, 22677922010575), (22960580094249, 22960580094252),
  (23244268200017, 23244268200020), (23528981153225, 23528981153228), (23814713849302, 23814713849305), (24101461252225, 24101461252228),
  (24389218393029, 24389218393032), (24677980368359, 24677980368362), (24967742339071, 24967742339074), (25258499528869, 25258499528872),
  (25550247222982, 25550247222985), (25842980766886, 25842980766889), (26136695565050, 26136695565053), (26431387079733, 26431387079736),
  (26727050829802, 26727050829805)
]

def supportGridRelative217d64n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative217d64n64[i.val]!⟩

theorem supportGridValidRelative217d64n64 : supportGridRelative217d64n64.Valid (217/153:ℚ) (217/153:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (271/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1135287911039/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1560233783101/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6135287911039/5000000000000 : ℝ) ^ (271/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6135287911039/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(271/80:ℚ)) ⟨6135287911039, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13830809605179/10000000000000 : ℝ) ^ (271/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13830809605179/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(271/80:ℚ)) ⟨13830809605179, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (271/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(139656613/113481250:ℚ),(4904442861/2269625000:ℚ),(720403/1000000:ℚ),(1135287911039/5000000000000:ℚ),(1560233783101/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0680_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(205997/100000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0680_0_valid : cap_relativeHlawka330Band1Box0680_0.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0680_0) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0680_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(20587/10000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0680_1_valid : cap_relativeHlawka330Band1Box0680_1.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0680_1) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0680_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(205997/100000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0680_2_valid : cap_relativeHlawka330Band1Box0680_2.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0680_2) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0680_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(20587/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0680_3_valid : cap_relativeHlawka330Band1Box0680_3.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0680_3) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0680_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0680_4_valid : cap_relativeHlawka330Band1Box0680_4.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0680_4) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0680_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(1074099/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0680_5_valid : cap_relativeHlawka330Band1Box0680_5.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0680_5) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0680_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0680_6_valid : cap_relativeHlawka330Band1Box0680_6.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0680_6) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0680_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(1074099/100000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0680_7_valid : cap_relativeHlawka330Band1Box0680_7.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0680_7) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0680 : ChartReplay 64 69 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative217d64n64 (by decide) (217/153:ℚ) 11264425272855112865767225326455178807753723965073474025794749576065780447336328991621510880195645185811430789415389374058487655144959064868195860767138051015946446533597274339332707336989968687901969163037221347031264007969840080918683364731161653872336095774175847287880663866421577898420311888820221166499654855647631896449462047473494330043918793353410559917662025249588590052148477422907430897710967021885106699233030289542231026358402041446332959596445191051926141770131493275072798098855949995631950427526748867054082526095431056361786931509913345902296723823566107151985339261902648762811917855068530746889915528845897793167978666217299721808569052840434127603597300993357547737295146565329045783858139431930905737022576362654585165028697737526722836615646962193385535200504044277051585445391666047981523382371753920707230345450773676625596300448079957393079303908686260771142294135278362824596971285972988952108361968057049697031220072212784506510451445640300319760162430231687180286232553190438752336113612650589010773457114699723255172590611343982207471030208090186636560379684192639270373146437936150057510446059920889893059444716041155491408729365771065026457221912758682059957504773947441476580054318876953883970826733704237163595800443651112673908481680006021268818535482013358860961014774360428290106075515857868033833084077153780518938982104121074421536903948598682823882013416019372009098048371101417034026759477195593892366645129430854707816198344799207819470106229218291202577930952188786172351801816159342662963194793096402736084957884663244227704609945693672337812664082317918065112684886104401989234671645228994888958180833435334419238138513635012955774818471032617745491003017928396421847254468741943491640802724048492084550061393984465619666619907492080404476808 j.val
  caps := ![cap_relativeHlawka330Band1Box0680_0,cap_relativeHlawka330Band1Box0680_1,cap_relativeHlawka330Band1Box0680_2,cap_relativeHlawka330Band1Box0680_3,cap_relativeHlawka330Band1Box0680_4,cap_relativeHlawka330Band1Box0680_5,cap_relativeHlawka330Band1Box0680_6,cap_relativeHlawka330Band1Box0680_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0680_0 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 3805980192381991189284035312031297651341359658865032855118859535759898987706870979857625072333141875116838407969789368473445354701050821351793053941974501370057586477404336439574567248249839461147131763891483229139571090448275729455243243844059392 (-9949135132026964276417737/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0680_1 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 3800982176954439619463933986749930318942109481436091819562041755575167148513655388380474944852536981623845208287471029320099177831490843230798564638278253760683118116506785276731175991025954328399175173465877503651216383755244356037067919171830016 (-9936070125118090498080651/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0680_2 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 3806187447814969588986652270821347238450427209932376372298984531375049241011407240991815349118838769440397588213125058290022524103315265980245856031736885842904137149857345429609953717523789493448015363146174805295101483967071458834927782601736448 (-1243709613815322859566939/283703125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0680_3 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 3806211150522523702311255779146500659841447404997882555001317447459698024054962178020159583690908675772064200689816367474445244495536359251059363710269571331817300347951376050465814319795619811235744510743053641109763188866486084125035187833987200 (-1243717361331321152466939/283703125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0680_4 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 3802040333541688486919872551832908800003093559163434966402798494495332183077272737530910127173434736188115472352982443809449877492268335631243503430150916368801164353807132569640174994550281938799421857697318296298085584834194006638707220438888576 (-15529431466348838019879/3546289062500000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0680_5 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 3806116522020825757000478626275410791055062876241411045416877730032776347358941319374917547612464296855315101918245947608438006346843909190882031694475046552945009546370191118965154746004233009174914064435393026480839809922063543242237584726606084 (-9949491796173504392840373/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0680_6 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 3802046871321464899494329511952102618092238643127734409452401498663323373200837392133781860599963745331830010251382166374423237231921548485265633100833306054911997747738412771758744913860448176236745343403910468027540534781361201415963884167938308 (-496942663002455249572119/113481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0680_7 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 3805874311605937559945300107344322720299957446729274990359781486574038007578159936605344288213303512759270263605044135029631512615220710703421495936406099882938340674532858104628030055392081631395081833345583630228867643514592807582230909682225282 (-9948858275357796004362933/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0680_8 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 3800759423597291558705303632326667267770129053112521800635814530673844014851865474180738773843284967352884370640418559694193010036029029887324199835866455671987887040382313307110329751777519086099139638960773617629342461279444884461512597807169666 (-9935487824652798598550433/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0680_9 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 3800674015709301418602821719612578852889388592630707744612366755810879777670009375435848551901556371725868323918110146825870454497727968635146565328742121301155193297586073885528160089399808331028285503938422957844467454761946510258430803182502018 (-248381607694184711646189/56740625000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0680 : ChartTree 69 8 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band1Box0680_0)
              (.leaf leaf_relativeHlawka330Band1Box0680_1))
            (.leaf leaf_relativeHlawka330Band1Box0680_2))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0680_3)
            (.leaf leaf_relativeHlawka330Band1Box0680_4)))
        (.leaf leaf_relativeHlawka330Band1Box0680_5))
      (.leaf leaf_relativeHlawka330Band1Box0680_6))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_relativeHlawka330Band1Box0680_7)
        (.leaf leaf_relativeHlawka330Band1Box0680_8))
      (.leaf leaf_relativeHlawka330Band1Box0680_9))

private def supportIndex_relativeHlawka330Band1Box0680 {n : ℕ} (start : ℕ) (h : start+n≤69)
    (j : Fin n) : Fin 69 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0680_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0680.support (supportIndex_relativeHlawka330Band1Box0680 0 (by decide) j)).witness).Valid supportGridRelative217d64n64 (217/153:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0680_through69 : ∀ j : Fin 5, ((model_relativeHlawka330Band1Box0680.support (supportIndex_relativeHlawka330Band1Box0680 64 (by decide) j)).witness).Valid supportGridRelative217d64n64 (217/153:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0680 : ∀ j, ((model_relativeHlawka330Band1Box0680.support j).witness).Valid supportGridRelative217d64n64 (217/153:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0680 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0680_through64 a
    rwa [hEq] at hValid
  by_cases ht69 : j.val<69
  · let a : Fin 5 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0680 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0680_through69 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0680_0_valid : leaf_relativeHlawka330Band1Box0680_0.Valid model_relativeHlawka330Band1Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0680_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0680_1_valid : leaf_relativeHlawka330Band1Box0680_1.Valid model_relativeHlawka330Band1Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0680_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0680_2_valid : leaf_relativeHlawka330Band1Box0680_2.Valid model_relativeHlawka330Band1Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0680_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0680_3_valid : leaf_relativeHlawka330Band1Box0680_3.Valid model_relativeHlawka330Band1Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band1Box0680_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0680_4_valid : leaf_relativeHlawka330Band1Box0680_4.Valid model_relativeHlawka330Band1Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band1Box0680_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0680_5_valid : leaf_relativeHlawka330Band1Box0680_5.Valid model_relativeHlawka330Band1Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0680_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0680_6_valid : leaf_relativeHlawka330Band1Box0680_6.Valid model_relativeHlawka330Band1Box0680 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0680) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0680_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0680_7_valid : leaf_relativeHlawka330Band1Box0680_7.Valid model_relativeHlawka330Band1Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0680_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0680_8_valid : leaf_relativeHlawka330Band1Box0680_8.Valid model_relativeHlawka330Band1Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0680_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0680_9_valid : leaf_relativeHlawka330Band1Box0680_9.Valid model_relativeHlawka330Band1Box0680 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0680) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0680_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0680 : tree_relativeHlawka330Band1Box0680.Valid model_relativeHlawka330Band1Box0680 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0680_0_valid,leaf_relativeHlawka330Band1Box0680_1_valid⟩,leaf_relativeHlawka330Band1Box0680_2_valid⟩,⟨leaf_relativeHlawka330Band1Box0680_3_valid,leaf_relativeHlawka330Band1Box0680_4_valid⟩⟩,leaf_relativeHlawka330Band1Box0680_5_valid⟩,leaf_relativeHlawka330Band1Box0680_6_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0680_7_valid,leaf_relativeHlawka330Band1Box0680_8_valid⟩,leaf_relativeHlawka330Band1Box0680_9_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0680 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(217/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0680.orders model_relativeHlawka330Band1Box0680.signs := by
    simpa only [model_relativeHlawka330Band1Box0680,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0680.orders model_relativeHlawka330Band1Box0680.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0680.orders model_relativeHlawka330Band1Box0680.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0680.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0680_0_valid
    · exact cap_relativeHlawka330Band1Box0680_1_valid
    · exact cap_relativeHlawka330Band1Box0680_2_valid
    · exact cap_relativeHlawka330Band1Box0680_3_valid
    · exact cap_relativeHlawka330Band1Box0680_4_valid
    · exact cap_relativeHlawka330Band1Box0680_5_valid
    · exact cap_relativeHlawka330Band1Box0680_6_valid
    · exact cap_relativeHlawka330Band1Box0680_7_valid
  have hExtra : model_relativeHlawka330Band1Box0680.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0680.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0680,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0680.signs i (model_relativeHlawka330Band1Box0680.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0680 p (271/80 : ℝ) (217/64:ℚ) (217/153:ℚ) supportGridRelative217d64n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative217d64n64,support_relativeHlawka330Band1Box0680,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0680 valid_relativeHlawka330Band1Box0680
private def cap_relativeHlawka330Band1Box0681_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1969/5000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0681_1_valid : cap_relativeHlawka330Band1Box0681_1.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0681_1) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(416882403/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(416882403/5000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0681_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(62486983103/62500000000:ℚ),(372613/100000000:ℚ),(6437/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0681_2_valid : cap_relativeHlawka330Band1Box0681_2.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0681_2) (p:=(271/80:ℚ)) (caps:=![⟨(416882403/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(416882403/5000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0681_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997917293867/10000000000000:ℚ),(372613/100000000:ℚ),(39377/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0681_3_valid : cap_relativeHlawka330Band1Box0681_3.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0681_3) (p:=(271/80:ℚ)) (caps:=![⟨(416882403/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(416882403/5000000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(416882403/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0681_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9995834830741/10000000000000:ℚ),(23287/6250000:ℚ),(23287/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0681_4_valid : cap_relativeHlawka330Band1Box0681_4.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0681_4) (p:=(271/80:ℚ)) (caps:=![⟨(416882403/5000000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(416882403/5000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0681 : ChartReplay 64 116 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative217d64n64 (by decide) (217/153:ℚ) 647292670319118316687944485764985333745978758725123133409636898534429662607345441815002747513647770610538840503373051107678243224524790333545571301841112951204607098188696133068209546168355293648828539836514409141715077011305499668991357946687786717739479431162657196710126907603690005691801338313398981745310428164616220550022326549100860964661730951763632193233097996476808358664961953747423555911836719639730005069402422268210345333792342031447238978873840315409758826784442977112651621881056115374894560837099448131614717397310924985416702094432217878842432299759435908690872148449055773370573591086509470341890754899951515521076732701633364755798897350535349159582764858339825290074506635662535917835697430929041220136944042686515264341899749028809345197132692208131676089390042693367560975404348904993485666511078061118351077059134688057307840452360878983480723126946080052070710130035615726453154027987643147964259382262214128947923469079686595064145373293654669580716786654122262391463049216893561451236257345304903793942713610388824587862466484013508685597887311018236752750473041536057394042968130532527642856941045988053465801739475576735062113637618590440965971455999451262567916385101336889490142110008003587053013433424090481037787520785603047265347852435573338647971710866763679073690655513629734573595903575294381390804592276189600923453310396837718783258664797163606067547611435825973146305716527168858740750114460433391402945810653533117415008023592836244382789171734956463177946385957207129777589713830414210287789721836688772276376299422421255934701592066865176536869745360652343651089286013188275320094718092819450438787991520176475758432613001519460557423204654536064744807675428894206581682200303593932681664479207154645347088618392130221429664878629614096076523304587297976525831392527725627014694757049935331497124329391960094469805197279465299858082892809306104469347203142757244564136473452429524153553573798288210397833297066718485672134095939394887297097971785416517657788147124116884364138721289305689826428867387578210810560747794160954370313795479667441025838322435909681718272770831994484962998324035822986807736802814845967952734154564862528079905284086351405032817060559658014016764128570394856607495605134352170251445516357590801957397971686031087629587356475668422943822404957719116851616930398481784665914449201678450991168732405258323718340876246097013940035598406941742663491500308777212911793558424674343879385578001360705741532398639880125579290290032308281251699071673500276903363506135143951079706605867645751118046129034279748116647325960740295996792561700090322105019220697469590980371420687538841912468202921695646194974519910836412657224935792270835899041827555844380410724993486474432495390875904470931315504975749969187921740553150014857581932477221577770362669073913039946242861043782919358576530771378529690368892594133036330972101193061374100545009234506216817470981703662960989961676540483945985332257823096301226833081531625680532411662034951504116 j.val
  caps := ![cap_relativeHlawka330Band1Box0680_0,cap_relativeHlawka330Band1Box0681_1,cap_relativeHlawka330Band1Box0681_2,cap_relativeHlawka330Band1Box0681_3,cap_relativeHlawka330Band1Box0681_4,cap_relativeHlawka330Band1Box0680_3,cap_relativeHlawka330Band1Box0680_1,cap_relativeHlawka330Band1Box0680_4,cap_relativeHlawka330Band1Box0680_5,cap_relativeHlawka330Band1Box0680_6,cap_relativeHlawka330Band1Box0680_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0681_0 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3805818102328023379136185819607244851330599895438559535514373755373974728827069282612239317187142982042528858469313504952860041051561493221688829285966517043078636634788579945254001819560532176231267527499702333657216096874312868223696653499810048 (-159179385136664051367/36314000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_1 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3805543333248911641884111603485294487752493556574809391125665912785833537541927795804764985340177442805330905435113181215334556910776929851996716108778281653717848748432970817701711823963180369177526378062997436613447029884047941694874397448126720 (-4973996536840510150708539/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_2 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3805462796137089503634374221633603451806351085928074211930161024225593126729487400339747442041506634915381425264624253677153380076764726460075828044795844321344301670715978378007103086443533460958247518441589585316304382833968141926673015864877185 (-9947782728340564776128919/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_3 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3806012777093145396746525929967481387883719943079843842771246637549955489098084572997149609587044532248973501904200797235374791875659612296671799354126683182365135698406471715532933131812478355260718861863827906971865110589687457956624407269802115 (-9949220397120018192204333/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_4 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3806202919692207708930599465885449907965532565416448250993232497215583557914598778141604876044335214637177514148790924371580573361768013561076361242239725325453371931422080409997081824009353844834733166388366615475365550415578854381740913636196612 (-9949717628427033065226039/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_5 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3806210343067651208395365763549115899431966417872378936189111672690549972821814294082003346760019495472099515788950463792331955125245180506710188841227528555246566990320232437331541691468088810628544841025990932096491616335326718358207486758797572 (-9949736878307797210626039/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_6 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3806273532923174817632357039757926961275589253465138571942007321903968789923502634519399405229955910554245813257088832937730300929479573154138818785057654267605065806608092998732100628737661798966402794141701211385944715182318861947386353229283584 (-9949901915433059958368151/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_7 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3806276241804038210566793365935205764279217532235691422416678120941877779891146759935671928546093862199682345450941957554344493058745317322250250444395797941242466125748123080683227337766201375973776788509729219359200346503674338382110928047751424 (-9949908964716995712855651/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_8 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3806067892399942209397185583870723052659225844865614376872066484977038326753996778544066667252382355646418753275543263671036651396606812981322422769319060659215612325527568172286290031920378543469185579572703622326841723267665844192671441803329792 (-9949364552969884478885493/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_9 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3806173434565887678416399739662659827184145816548963636969277613513747021437140640166835756676731596280184143572509235162785841340814773315289367394122465220381454507583811648567504507953213664868179186788809807308207061319206340542643304008732802 (-9949640265499803843837933/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_10 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3806274939457469637006362237850145138592671587705695180630325909436980892184108117169635881022871615401310922617072449579078002759221705969457925677601061371205837902637243204654322341476507537146397132709693303865304397747135421946472782778548352 (-9949905706951110303180651/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_11 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3805867096605945770694672959011525556242018517221307797218160898895365472410656142600563126007919282591664753337706637353991965180704830281083769604188616894168071699207627606441499598762230828491484960564935573861659873405919839678633213970464896 (-9948839497679080451922993/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_12 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3805660544440115261434432099602472511099018129290981730084529348366926698589449030714081828055797258992885638329651673613104868925495956622650235325094371392404585343653139227896458430580586857563129973060359609953457107204734355379039896890175616 (-9948299622072384399260493/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_13 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3805616707454605241722504956760313588368271971492598326188666488762445544491469548039941031813873291712233499610166975138881584302689191345652240671193481473861280496969720989340801978425562791798914431604435545884515609380612214580592544659263616 (-4974092444338432869991743/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_14 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3806254232147023242422338461148424950907884885249899646513519784615938454240537899858870773489985646843767276667012328081322532137466106014488004400784155749141188519881687147786410048896465374059500312916127270152180387886309831776099011359719689 (-9949851455288715983802873/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0681_15 : ReplayLeaf 116 11 := (decodeReplayLeaf 16 3805402784007194336706597090500830904343847328098677212620119786656595017490158542264324285725730405666932542303746905979501214388901187098944195338545378805775321211157195990681556924388006534621303550384789450493800011835650955955195506333630729 (-9947625960523085897187933/2269625000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0681 : ChartTree 116 11 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band1Box0681_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band1Box0681_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0681_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band1Box0681_3)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka330Band1Box0681_4)
                        (.leaf leaf_relativeHlawka330Band1Box0681_5))))))
              (.leaf leaf_relativeHlawka330Band1Box0681_6))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0681_7)
              (.leaf leaf_relativeHlawka330Band1Box0681_8)))
          (.leaf leaf_relativeHlawka330Band1Box0681_9))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0681_10)
            (.leaf leaf_relativeHlawka330Band1Box0681_11))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0681_12)
            (.leaf leaf_relativeHlawka330Band1Box0681_13))))
      (.leaf leaf_relativeHlawka330Band1Box0681_14))
    (.leaf leaf_relativeHlawka330Band1Box0681_15)

private def supportIndex_relativeHlawka330Band1Box0681 {n : ℕ} (start : ℕ) (h : start+n≤116)
    (j : Fin n) : Fin 116 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0681_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0681.support (supportIndex_relativeHlawka330Band1Box0681 0 (by decide) j)).witness).Valid supportGridRelative217d64n64 (217/153:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0681_through116 : ∀ j : Fin 52, ((model_relativeHlawka330Band1Box0681.support (supportIndex_relativeHlawka330Band1Box0681 64 (by decide) j)).witness).Valid supportGridRelative217d64n64 (217/153:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0681 : ∀ j, ((model_relativeHlawka330Band1Box0681.support j).witness).Valid supportGridRelative217d64n64 (217/153:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0681 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0681_through64 a
    rwa [hEq] at hValid
  by_cases ht116 : j.val<116
  · let a : Fin 52 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0681 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0681_through116 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0681_0_valid : leaf_relativeHlawka330Band1Box0681_0.Valid model_relativeHlawka330Band1Box0681 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0681_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_1_valid : leaf_relativeHlawka330Band1Box0681_1.Valid model_relativeHlawka330Band1Box0681 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0681_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_2_valid : leaf_relativeHlawka330Band1Box0681_2.Valid model_relativeHlawka330Band1Box0681 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0681_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_3_valid : leaf_relativeHlawka330Band1Box0681_3.Valid model_relativeHlawka330Band1Box0681 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0681_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_4_valid : leaf_relativeHlawka330Band1Box0681_4.Valid model_relativeHlawka330Band1Box0681 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0681_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_5_valid : leaf_relativeHlawka330Band1Box0681_5.Valid model_relativeHlawka330Band1Box0681 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0681_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_6_valid : leaf_relativeHlawka330Band1Box0681_6.Valid model_relativeHlawka330Band1Box0681 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0681_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_7_valid : leaf_relativeHlawka330Band1Box0681_7.Valid model_relativeHlawka330Band1Box0681 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0681_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_8_valid : leaf_relativeHlawka330Band1Box0681_8.Valid model_relativeHlawka330Band1Box0681 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0681_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_9_valid : leaf_relativeHlawka330Band1Box0681_9.Valid model_relativeHlawka330Band1Box0681 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0681_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_10_valid : leaf_relativeHlawka330Band1Box0681_10.Valid model_relativeHlawka330Band1Box0681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0681_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_11_valid : leaf_relativeHlawka330Band1Box0681_11.Valid model_relativeHlawka330Band1Box0681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0681_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_12_valid : leaf_relativeHlawka330Band1Box0681_12.Valid model_relativeHlawka330Band1Box0681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0681_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_13_valid : leaf_relativeHlawka330Band1Box0681_13.Valid model_relativeHlawka330Band1Box0681 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0681_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_14_valid : leaf_relativeHlawka330Band1Box0681_14.Valid model_relativeHlawka330Band1Box0681 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0681_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0681_15_valid : leaf_relativeHlawka330Band1Box0681_15.Valid model_relativeHlawka330Band1Box0681 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0681) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band1Box0681_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0681 : tree_relativeHlawka330Band1Box0681.Valid model_relativeHlawka330Band1Box0681 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0681_0_valid,⟨leaf_relativeHlawka330Band1Box0681_1_valid,⟨leaf_relativeHlawka330Band1Box0681_2_valid,⟨leaf_relativeHlawka330Band1Box0681_3_valid,⟨leaf_relativeHlawka330Band1Box0681_4_valid,leaf_relativeHlawka330Band1Box0681_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0681_6_valid⟩,⟨leaf_relativeHlawka330Band1Box0681_7_valid,leaf_relativeHlawka330Band1Box0681_8_valid⟩⟩,leaf_relativeHlawka330Band1Box0681_9_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0681_10_valid,leaf_relativeHlawka330Band1Box0681_11_valid⟩,⟨leaf_relativeHlawka330Band1Box0681_12_valid,leaf_relativeHlawka330Band1Box0681_13_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0681_14_valid⟩,leaf_relativeHlawka330Band1Box0681_15_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0681 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(217/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0681.orders model_relativeHlawka330Band1Box0681.signs := by
    simpa only [model_relativeHlawka330Band1Box0681,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0681.orders model_relativeHlawka330Band1Box0681.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0681.orders model_relativeHlawka330Band1Box0681.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0681.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0680_0_valid
    · exact cap_relativeHlawka330Band1Box0681_1_valid
    · exact cap_relativeHlawka330Band1Box0681_2_valid
    · exact cap_relativeHlawka330Band1Box0681_3_valid
    · exact cap_relativeHlawka330Band1Box0681_4_valid
    · exact cap_relativeHlawka330Band1Box0680_3_valid
    · exact cap_relativeHlawka330Band1Box0680_1_valid
    · exact cap_relativeHlawka330Band1Box0680_4_valid
    · exact cap_relativeHlawka330Band1Box0680_5_valid
    · exact cap_relativeHlawka330Band1Box0680_6_valid
    · exact cap_relativeHlawka330Band1Box0680_7_valid
  have hExtra : model_relativeHlawka330Band1Box0681.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0681.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0681,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0681.signs i (model_relativeHlawka330Band1Box0681.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0681 p (271/80 : ℝ) (217/64:ℚ) (217/153:ℚ) supportGridRelative217d64n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative217d64n64,support_relativeHlawka330Band1Box0681,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0681 valid_relativeHlawka330Band1Box0681
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (271/80 : ℝ)≤p) (hb : p≤(217/64 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0680 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0681 p ha hb X h he ht

#print axioms solution
