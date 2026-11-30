-- Prove2me | solution 1 for Hlawka330.b3r77
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:00:41.698578+00:00
-- url     : https://prove2.me/submissions/b1f1905e-59f2-4db6-b09c-21d2e450046b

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

def gridExponentsRelative7d2n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109545632238, 10109545632241), (10219431470762, 10219431470765), (10329655942937, 10329655942940),
  (10440217495370, 10440217495373), (10551114593524, 10551114593527), (10662345721351, 10662345721354), (10773909380934, 10773909380937),
  (10885804092135, 10885804092138), (10998028392256, 10998028392259), (11110580835706, 11110580835709), (11223459993681, 11223459993684),
  (11336664453846, 11336664453849), (11450192820032, 11450192820035), (11564043711935, 11564043711938), (11678215764826, 11678215764829),
  (11792707629269, 11792707629272), (11907517970841, 11907517970844), (12022645469865, 12022645469868), (12138088821148, 12138088821151),
  (12253846733720, 12253846733723), (12369917930588, 12369917930591), (12486301148492, 12486301148495), (12602995137663, 12602995137666),
  (12719998661592, 12719998661595), (12837310496807, 12837310496810), (12954929432642, 12954929432645), (13072854271031, 13072854271034),
  (13191083826289, 13191083826292), (13309616924907, 13309616924910), (13428452405353, 13428452405356), (13547589117871, 13547589117874),
  (13667025924289, 13667025924292), (13786761697835, 13786761697838), (13906795322944, 13906795322947), (14027125695085, 14027125695088),
  (14147751720584, 14147751720587), (14268672316447, 14268672316450), (14389886410197, 14389886410200), (14511392939706, 14511392939709),
  (14633190853036, 14633190853039), (14755279108277, 14755279108280), (14877656673397, 14877656673400), (15000322526087, 15000322526090),
  (15123275653618, 15123275653621), (15246515052690, 15246515052693), (15370039729293, 15370039729296), (15493848698570, 15493848698573),
  (15617940984678, 15617940984681), (15742315620655, 15742315620658), (15866971648290, 15866971648293), (15991908117995, 15991908117998),
  (16117124088681, 16117124088684), (16242618627631, 16242618627634), (16368390810385, 16368390810388), (16494439720617, 16494439720620),
  (16620764450022, 16620764450025), (16747364098204, 16747364098207), (16874237772560, 16874237772563), (17001384588176, 17001384588179),
  (17128803667715, 17128803667718), (17256494141317, 17256494141320), (17384455146494, 17384455146497), (17512685828026, 17512685828029),
  (17641185337869, 17641185337872), (17769952835049, 17769952835052), (17898987485575, 17898987485578), (18028288462339, 18028288462342),
  (18157854945027, 18157854945030), (18287686120030, 18287686120033), (18417781180351, 18417781180354), (18548139325524, 18548139325527),
  (18678759761523, 18678759761526), (18809641700681, 18809641700684), (18940784361609, 18940784361612), (19072186969112, 19072186969115),
  (19203848754111, 19203848754114), (19335768953565, 19335768953568), (19467946810396, 19467946810399), (19600381573409, 19600381573412),
  (19733072497223, 19733072497226), (19866018842196, 19866018842199), (19999219874355, 19999219874358), (20132674865321, 20132674865324),
  (20266383092248, 20266383092251), (20400343837748, 20400343837751), (20534556389827, 20534556389830), (20669020041820, 20669020041823),
  (20803734092326, 20803734092329), (20938697845144, 20938697845147), (21073910609211, 21073910609214), (21209371698541, 21209371698544),
  (21345080432165, 21345080432168), (21481036134070, 21481036134073), (21617238133141, 21617238133144), (21753685763108, 21753685763111),
  (21890378362481, 21890378362484), (22027315274502, 22027315274505), (22164495847087, 22164495847090), (22301919432772, 22301919432775),
  (22439585388662, 22439585388665), (22577493076377, 22577493076380), (22715641861999, 22715641862002), (22854031116028, 22854031116031),
  (22992660213324, 22992660213327), (23131528533066, 23131528533069), (23270635458695, 23270635458698), (23409980377875, 23409980377878),
  (23549562682443, 23549562682446), (23689381768360, 23689381768363), (23829437035671, 23829437035674), (23969727888456, 23969727888459),
  (24110253734788, 24110253734791), (24251013986690, 24251013986693), (24392008060092, 24392008060095), (24533235374789, 24533235374792),
  (24674695354398, 24674695354401), (24816387426320, 24816387426323), (24958311021700, 24958311021703), (25100465575381, 25100465575384),
  (25242850525876, 25242850525879), (25385465315319, 25385465315322), (25528309389434, 25528309389437), (25671382197493, 25671382197496),
  (25814683192285, 25814683192288), (25958211830072, 25958211830075), (26101967570560, 26101967570563), (26245949876860, 26245949876863),
  (26390158215456, 26390158215459)
]

def supportGridRelative7d2n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative7d2n128[i.val]!⟩

theorem supportGridValidRelative7d2n128 : supportGridRelative7d2n128.Valid (7/5:ℚ) (7/5:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (279/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (109939625789/500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (7519981089/50000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (609939625789/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(609939625789/500000000000:ℚ)) (y:=(2:ℚ)) (p:=(279/80:ℚ)) ⟨609939625789, 500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (685139436679/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(685139436679/500000000000:ℚ)) (y:=(3:ℚ)) (p:=(279/80:ℚ)) ⟨685139436679, 500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (279/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(813619067/641700000:ℚ),(374360241/178250000:ℚ),(727283/1000000:ℚ),(109939625789/500000000000:ℚ),(7519981089/50000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0770_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0770_0_valid : cap_relativeHlawka330Band3Box0770_0.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0770_0) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0770_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(40633/25000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0770_1_valid : cap_relativeHlawka330Band3Box0770_1.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0770_1) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0770_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(827881/50000000:ℚ),(90869/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0770_2_valid : cap_relativeHlawka330Band3Box0770_2.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0770_2) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0770_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000771/2000000000000:ℚ),(40633/25000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0770_3_valid : cap_relativeHlawka330Band3Box0770_3.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0770_3) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0770_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(827881/50000000:ℚ),(3249/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0770_4_valid : cap_relativeHlawka330Band3Box0770_4.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0770_4) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0770_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(3249/2000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0770_5_valid : cap_relativeHlawka330Band3Box0770_5.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0770_5) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0770_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2490672264863/2500000000000:ℚ),(1654929/100000000:ℚ),(1654929/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0770_6_valid : cap_relativeHlawka330Band3Box0770_6.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0770_6) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0770 : ChartReplay 128 102 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n128 (by decide) (7/5:ℚ) 2527624137183092680354962221565033468783363084684008033654013524209696234695271858042061315818557893263177859125574559242530773682581485159743393889820545977404651523441965729011099836972621543810730839693458734252899011461106963082543524888618634041864156655471305055743646836223212180167937656659225433594174980521588728618933534900939865933462713784574016880044569482564252033848473576389770686776453548041730759936063310346779253400435484264081783340164495662221998180406551970428380510057140035976320804469150708148776675353072904045672067096502897836200179310736367491997448543751335600229570396292035571245907753246472270845367631532781460486874367763679834307037893429531782360337239912616760178439619070179149820668649007274571850790459722164258485534007371259463357664799893882530916811122885912057938697428152211795301651648247916065713229079358723183664376522377179107943994271699732176457674783605082137318106225195565147105297627690554912912552005322419903336948200200892076956450995032327872002417903393943411588080060380256922762869188606782754761167702234414038271190845583333791782378861928545647915280077953200778619206441594121027554127862990198699436942166273676661978791202614162184455354461305621056887795702574762742210840137944022578018674024442713707435101990177499027261191580693065069574140418642004046358384744467674846649907832072362697308957497587908777734887396906521321486237107965620157106137287198476089834307610526898254905323588079816640830612890826773517360887211370696172316368860943071679833243263002728802338584462788762368208636604843555406287509217525338276374381349053066251234874030257802029314303183136758675325684898033510134417003173117091486861598900187695702815620406469029092143834945654484303896638589295887323685103036795842955253954923688921925561715097232963180665047218142459923717649893111583714740490318582739199273182160237764373554548629044270413423753677283222696945486604145665368107588593314014080570226440892623550138074816437686368405986022880021212857364029216835926950382088576943989662833681422689125298801614041543531964651518511193519422203863223599333837954677187505063964245925674752897438089240080139022030760320644289895124109735449112340972507781559103872016354022939881937156486444742479533638073592817980154174199985391747445335714460418911096398268455168591490863167774253526632337286438727429247129373550672777979035363799875711984919780973540325086709231022165694820720789959768374894029392140758900378912766891802005828211384964650291059936365348906735424731106353977266747550696803141581476310783207376906233165712316693284916886959759528056371914826462845769 j.val
  caps := ![cap_relativeHlawka330Band3Box0770_0,cap_relativeHlawka330Band3Box0770_1,cap_relativeHlawka330Band3Box0770_2,cap_relativeHlawka330Band3Box0770_3,cap_relativeHlawka330Band3Box0770_4,cap_relativeHlawka330Band3Box0770_5,cap_relativeHlawka330Band3Box0770_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0770_0 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 4000137873822704256839597799041003587907408222805903615210317953178996498931556291378014114470471985137034066580189670415779911133424051683732199745371744536189650004474500238056748233743484326357426340420136762775368559668698099331072629747572992 (-16424765928344693311483/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_1 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 3998640539925482829025123139649554530430722042883183320327428353798185572472045743672839331498725154037727687044868497363051880152900772870222180501370087082789555449037050744295080734442303548371774407233524905735943012177923096444233388253622401 (-32837236102340176161983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_2 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 3999719794527148446754306887510656327405228406743728767097723459069036284203819849640198543027859464554631686577341925459042865931721972218674777143436316421687090598639351565396866313789316412702653097778397398143347357210034314417873232477643010 (-32846098408364208216983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_3 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 3998775280701503610445054897191167437778999151246874747879033118019929228349163785879472513521231202312696321997603452266004179336818677230287339339751262983866069595137439473328617533285095206345439334817404776785592226013547349699636391152107649 (-82095855827650523339807/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_4 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 3998775098372983961289306033484272416712009070651446065361451431262393677035534690735022145717873865603538468099630552764980578903093407325553792714105175464614721510149383160154311169289351235236660193866998729500542504310463346211264154316189825 (-164191703305227129085507/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_5 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 3999898580664130078683909995303622829010866858720301800366539277521887920653293548560515812587467807059200860158008518306713990817309023864957242194455454296057958431179962217464552178461133912884182623940491335554155748950857067305851036057596033 (-32847566743863202806983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_6 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 3999886416747176837131961254298112544623499746941163267517428761460027640697930617244375576924950943627996904527055072035854366247437803659305729239702555851553323937124909712714982139684313702972608428824509997569488655239672542700842983800361089 (-164237334634780001261383/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_7 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 3999716226097549927481709363308967526729501336949902968268571385402741088792358595710215658966704460579586732422733138291637531073926549069091440421754333521791065844881464389534052627469328649666268012770857967113549596369041674776623876415914113 (-164230346975815681166383/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_8 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 3999260144329113241541531704672269484099943155379800711423798480501607235963840101094458886233298001360728823918633238210265200295985503347975545400839789978103463998294376081963170248043552134344113430387118033278233392560767861665699024595640451 (-164211619859412967645507/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_9 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 3999542831675363284968768777628053793318835290783895529369365638345133690672095065975209064639291884092378028912085805723204333077658206164000411373154741897408739084810759887292139466771471415043559238498747200822751121407089041464909827340853510 (-164223229642108569814831/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_10 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 3998794737759243205741357058772469955405938031038972911352271937959798315724717640667230176086085233245544998777780057736807768753118353411649698474391638817560953005277384117709773111680545767972322154418707469807146107098342269488450341961818372 (-164192512025349167955169/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_11 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 3998914475502790210282611804954234225468302555824608649494223142664545163305083101472107471113444694349552635551748008651683290380891414066456425857338576159157983205148233396652286090789936750969995857347856090812279330904297764856614643191341318 (-32839485310550590154621/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_12 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 4000316269255714840890337943208966100103287012677971333050496249525772708768302003227846860650204612624284848431406231482749162483305898226149984900061022652352431457697552146949563155453603404096246980763257895402866461091004923312162270674510082 (-164254986564410408091637/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0770_13 : ReplayLeaf 102 7 := (decodeReplayLeaf 16 4000221588660154420735459639580167837904873788559658406977887803273840750312362576433299594126832311838810083926824675784229592260628542667663392451153279154415979288703681928381592215920784348211399211705101661167730002606310093535838522520461570 (-164251096919414794067851/35650000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0770 : ChartTree 102 7 :=
  .split 1 false
    (.leaf leaf_relativeHlawka330Band3Box0770_0)
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band3Box0770_1)
        (.leaf leaf_relativeHlawka330Band3Box0770_2))
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0770_3)
              (.leaf leaf_relativeHlawka330Band3Box0770_4))
            (.leaf leaf_relativeHlawka330Band3Box0770_5))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0770_6)
            (.leaf leaf_relativeHlawka330Band3Box0770_7)))
        (.split 1 true
          (.split 2 true
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0770_8)
              (.leaf leaf_relativeHlawka330Band3Box0770_9))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0770_10)
              (.leaf leaf_relativeHlawka330Band3Box0770_11)))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0770_12)
            (.leaf leaf_relativeHlawka330Band3Box0770_13)))))

private def supportIndex_relativeHlawka330Band3Box0770 {n : ℕ} (start : ℕ) (h : start+n≤102)
    (j : Fin n) : Fin 102 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0770_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0770.support (supportIndex_relativeHlawka330Band3Box0770 0 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0770_through102 : ∀ j : Fin 38, ((model_relativeHlawka330Band3Box0770.support (supportIndex_relativeHlawka330Band3Box0770 64 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0770 : ∀ j, ((model_relativeHlawka330Band3Box0770.support j).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0770 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0770_through64 a
    rwa [hEq] at hValid
  by_cases ht102 : j.val<102
  · let a : Fin 38 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0770 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0770_through102 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0770_0_valid : leaf_relativeHlawka330Band3Box0770_0.Valid model_relativeHlawka330Band3Box0770 ((tailRatioRanges (1/4:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 false false) leaf_relativeHlawka330Band3Box0770_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_1_valid : leaf_relativeHlawka330Band3Box0770_1.Valid model_relativeHlawka330Band3Box0770 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0770_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_2_valid : leaf_relativeHlawka330Band3Box0770_2.Valid model_relativeHlawka330Band3Box0770 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0770_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_3_valid : leaf_relativeHlawka330Band3Box0770_3.Valid model_relativeHlawka330Band3Box0770 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka330Band3Box0770_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_4_valid : leaf_relativeHlawka330Band3Box0770_4.Valid model_relativeHlawka330Band3Box0770 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0770_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_5_valid : leaf_relativeHlawka330Band3Box0770_5.Valid model_relativeHlawka330Band3Box0770 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0770_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_6_valid : leaf_relativeHlawka330Band3Box0770_6.Valid model_relativeHlawka330Band3Box0770 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0770_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_7_valid : leaf_relativeHlawka330Band3Box0770_7.Valid model_relativeHlawka330Band3Box0770 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band3Box0770_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_8_valid : leaf_relativeHlawka330Band3Box0770_8.Valid model_relativeHlawka330Band3Box0770 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band3Box0770_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_9_valid : leaf_relativeHlawka330Band3Box0770_9.Valid model_relativeHlawka330Band3Box0770 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0770_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_10_valid : leaf_relativeHlawka330Band3Box0770_10.Valid model_relativeHlawka330Band3Box0770 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true false) leaf_relativeHlawka330Band3Box0770_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_11_valid : leaf_relativeHlawka330Band3Box0770_11.Valid model_relativeHlawka330Band3Box0770 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0770_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_12_valid : leaf_relativeHlawka330Band3Box0770_12.Valid model_relativeHlawka330Band3Box0770 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0770_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0770_13_valid : leaf_relativeHlawka330Band3Box0770_13.Valid model_relativeHlawka330Band3Box0770 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0770) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0770_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0770 : tree_relativeHlawka330Band3Box0770.Valid model_relativeHlawka330Band3Box0770 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0770_0_valid,⟨⟨leaf_relativeHlawka330Band3Box0770_1_valid,leaf_relativeHlawka330Band3Box0770_2_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0770_3_valid,leaf_relativeHlawka330Band3Box0770_4_valid⟩,leaf_relativeHlawka330Band3Box0770_5_valid⟩,⟨leaf_relativeHlawka330Band3Box0770_6_valid,leaf_relativeHlawka330Band3Box0770_7_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0770_8_valid,leaf_relativeHlawka330Band3Box0770_9_valid⟩,⟨leaf_relativeHlawka330Band3Box0770_10_valid,leaf_relativeHlawka330Band3Box0770_11_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0770_12_valid,leaf_relativeHlawka330Band3Box0770_13_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0770 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0770.orders model_relativeHlawka330Band3Box0770.signs := by
    simpa only [model_relativeHlawka330Band3Box0770,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0770.orders model_relativeHlawka330Band3Box0770.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0770.orders model_relativeHlawka330Band3Box0770.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0770.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0770_0_valid
    · exact cap_relativeHlawka330Band3Box0770_1_valid
    · exact cap_relativeHlawka330Band3Box0770_2_valid
    · exact cap_relativeHlawka330Band3Box0770_3_valid
    · exact cap_relativeHlawka330Band3Box0770_4_valid
    · exact cap_relativeHlawka330Band3Box0770_5_valid
    · exact cap_relativeHlawka330Band3Box0770_6_valid
  have hExtra : model_relativeHlawka330Band3Box0770.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0770.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0770,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0770.signs i (model_relativeHlawka330Band3Box0770.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0770 p (279/80 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n128,support_relativeHlawka330Band3Box0770,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0770 valid_relativeHlawka330Band3Box0770
private def model_relativeHlawka330Band3Box0771 : ChartReplay 128 50 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n128 (by decide) (7/5:ℚ) 7426324575924757321699839305477892493895808580228968256494726324327706645644674624924187625600060033901473749456477038440371055370199015080728293041546446890164869322795743515252945191344505641490472622017964738286908453756076464610749797988013229419039816377620532095941406213477470243763533939361215041561398758356116715460469341931582584217934475565576619462288549232231300305796871381672466248053762900471405767355214687269437229938938991670075277515655456526029896362087266797063870425454570643690675372635180482623789483218588588023429415513780394247251846873875255851300614922901442771563708072157511648122586378372194819703101516203357582209275698682766320905240499905909845461197662926773970664748962308735084670556596008547036283976659324636507917731498014880563374961123405307974186825735002193738502678145556413316038225002862365243051450086807045929712781960656351459231264672908746820929474404533692017356363505262499166637250529316798231430243186614182031831842303520488274114263526235528729298977015994299426847785290221508065823735404517561786846403652787089306672171493349358596508423269922767345266141181191787170724621897598004953518004552846189440930499135737028811020890480229541100458500567600793286730622045009174330635291326211164284690010573788366682283692428812201867 j.val
  caps := ![cap_relativeHlawka330Band3Box0770_0,cap_relativeHlawka330Band3Box0770_1,cap_relativeHlawka330Band3Box0770_2,cap_relativeHlawka330Band3Box0770_4,cap_relativeHlawka330Band3Box0770_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0771_0 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3999080420502602253687742738008039683298791222612615784080046101086611405150420287144161662831745445097178052126229531957799504275857780767784970754046447442836224277321856457504955694209619178335984508122907522599396181566825741380103883987181824 (-16420423987215087594517/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0771_1 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3998083552344886461140690023839970005454728519769913605042484493356761406830710231964879190932407264677097729540921564579528735300559859029970455913048657022670914315331308899663643219657642902641314254842502930918725114758503019566258142896939137 (-32832661992887688147983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0771_2 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3999691142902632578713923256713852221368590748668109089274189107559141724923243942137530793866404002497090552466564057002733733179816807576670347163305006285337210949627146370110417736805040574280037245065149842146814188230815562572649016810627330 (-32845864109561589231983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0771_3 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3996463771823255903318508591837363203939856689443261549473029995367260414279629109790144149974725052912327616638002751846287315844780911651920220408994641458652876342878512134173094010146642081345771625699027260868723761704057159260822421466214529 (-41024199973021054701229/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0771_4 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3999591930141011786482034750618703955676891192288366347493370634429079481313833306615399499949713161421819120673079543313849058643929846077838271390088684993233484020516939740353411557699716535386534290693070180985714705776099578970850905566007425 (-164225244262903148908447/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0771_5 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 3998717560701569083104709096986449040971902254536027542603117735443887715782924135132728045978868545307827254557243113327246511889515896942283136197260758019381083215306244879704829592560705494412862086819058701332311052176550266829918104424648833 (-32837868383876869533983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0771_6 : ReplayLeaf 50 5 := (decodeReplayLeaf 16 4000348906060731762163450238620936912378116871890814835010334412787614373763171329378977502140567744971566624488553086306367030967375869798172192832315987273830878703078920090872283128020987491189604741781332048206739655987630196929012244368417026 (-32851265092598815008017/7130000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0771 : ChartTree 50 5 :=
  .split 1 false
    (.leaf leaf_relativeHlawka330Band3Box0771_0)
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band3Box0771_1)
        (.leaf leaf_relativeHlawka330Band3Box0771_2))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0771_3)
          (.leaf leaf_relativeHlawka330Band3Box0771_4))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0771_5)
          (.leaf leaf_relativeHlawka330Band3Box0771_6))))

private theorem support_relativeHlawka330Band3Box0771 : ∀ j, ((model_relativeHlawka330Band3Box0771.support j).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0771_0_valid : leaf_relativeHlawka330Band3Box0771_0.Valid model_relativeHlawka330Band3Box0771 ((tailRatioRanges (1/4:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0771) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 false false) leaf_relativeHlawka330Band3Box0771_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0771_1_valid : leaf_relativeHlawka330Band3Box0771_1.Valid model_relativeHlawka330Band3Box0771 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0771) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0771_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0771_2_valid : leaf_relativeHlawka330Band3Box0771_2.Valid model_relativeHlawka330Band3Box0771 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0771) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0771_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0771_3_valid : leaf_relativeHlawka330Band3Box0771_3.Valid model_relativeHlawka330Band3Box0771 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0771) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0771_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0771_4_valid : leaf_relativeHlawka330Band3Box0771_4.Valid model_relativeHlawka330Band3Box0771 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0771) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0771_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0771_5_valid : leaf_relativeHlawka330Band3Box0771_5.Valid model_relativeHlawka330Band3Box0771 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0771) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0771_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0771_6_valid : leaf_relativeHlawka330Band3Box0771_6.Valid model_relativeHlawka330Band3Box0771 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0771) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0771_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0771 : tree_relativeHlawka330Band3Box0771.Valid model_relativeHlawka330Band3Box0771 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0771_0_valid,⟨⟨leaf_relativeHlawka330Band3Box0771_1_valid,leaf_relativeHlawka330Band3Box0771_2_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0771_3_valid,leaf_relativeHlawka330Band3Box0771_4_valid⟩,⟨leaf_relativeHlawka330Band3Box0771_5_valid,leaf_relativeHlawka330Band3Box0771_6_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0771 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0771.orders model_relativeHlawka330Band3Box0771.signs := by
    simpa only [model_relativeHlawka330Band3Box0771,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0771.orders model_relativeHlawka330Band3Box0771.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0771.orders model_relativeHlawka330Band3Box0771.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0771.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0770_0_valid
    · exact cap_relativeHlawka330Band3Box0770_1_valid
    · exact cap_relativeHlawka330Band3Box0770_2_valid
    · exact cap_relativeHlawka330Band3Box0770_4_valid
    · exact cap_relativeHlawka330Band3Box0770_6_valid
  have hExtra : model_relativeHlawka330Band3Box0771.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0771.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0771,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0771.signs i (model_relativeHlawka330Band3Box0771.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0771 p (279/80 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n128,support_relativeHlawka330Band3Box0771,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0771 valid_relativeHlawka330Band3Box0771
private def cap_relativeHlawka330Band3Box0772_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0772_7_valid : cap_relativeHlawka330Band3Box0772_7.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0772_7) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0772_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(90869/10000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0772_8_valid : cap_relativeHlawka330Band3Box0772_8.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0772_8) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0772 : ChartReplay 128 68 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n128 (by decide) (7/5:ℚ) 159721518206850273054058054441842967497647319384334386291058577884765716024835033965692660502447299063853032968792724393335485702277111284998180050920230077626499820946124879378682800618871449410902718963239785581946693774255491522070931449794679765673683391886971045783985613078539470903289498859726690743623774893463666602006116901413907981886024303674412690892376417478913978787895051179187737933015859553638588442054452003163582894109751201549432144118862189639722430813641257477263389229984542862676493963132092465117873762482043106340094121227164717156506679721109634451258500807458064939246193448736713807787562728881103318942775401489328134704787403446716536842540049393142830266945647262017484698932757548257203813068205726772579772893927272163132486392088724167941352549344445716970303523177268724597500649884007246385634502283760434485793035580967727525238651178839311772150384985596062483819906430149459077843448656167600381039092267662692870636205280319687089510822931757570533952785114604608920413333119738749607720229684978105442630731179907654578678290424746902243786738470743168486755885958648426657935823311491337838295439595775343807734435691895759872349905554758253198960438963512047709879388521131827887436057478638943780366574718288067646760938167193675283383076054566209569882749694832066821259078219651357950869338718261595616802370243004041748126754670940950800773907002530898888424922750679101739153499967373797429165955738814935068851954366494169632566125537095925270050134610918173618281414750356539637652091733776270878043581219953185773388887638968979121978996394675243765124432823989725160557119768901611301799212102911295038223769877148823826077243382722082062783958068611090362658029417586354237662210016667673325921772911009749 j.val
  caps := ![cap_relativeHlawka330Band3Box0770_1,cap_relativeHlawka330Band3Box0770_0,cap_relativeHlawka330Band3Box0770_4,cap_relativeHlawka330Band3Box0770_3,cap_relativeHlawka330Band3Box0770_5,cap_relativeHlawka330Band3Box0770_6,cap_relativeHlawka330Band3Box0770_2,cap_relativeHlawka330Band3Box0772_7,cap_relativeHlawka330Band3Box0772_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0772_0 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 4000179705194497900409207214276605529378095913890460721354539644768972841645919539649310285198589441843117087748456413929404648567256361182189691261254381153263165095232814633066731074256032569684708227310703531278011920221805516394070563607330945 (-32849875514240951676017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0772_1 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 4000116228822728124273340782682698952293195044605646774514578254752802086812651630310850551114549876297349133639174564300555341075445536302246359241893948135965759119800945684743431868350473929204962111418317739031570906419413762791476351849292034 (-164246771687760438680809/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0772_2 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 4000231199977833156006934441569366847703459937703721105504751442454461094538262160213542441829224691016842365193724876059604979886328074939907354929923496810272283303913319187710100222687934131595857080858993966103554557264762413392170800486899970 (-82125745156499832463757/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0772_3 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3996056580145016424789574812263934721121517007664433152740944728098220137780383165914067367464478954639138068002434132326381011355653210935452062272034090869216837194998856512310856495338458560189330587263742165949136700890116223666473751802028161 (-164080081242780337240507/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0772_4 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3998749937037273012938216356484592309213883434182908961798533052150088146667997087826812477164770650309970113049363900453988140746941646070807973123654670960835471304507561718968918440472408789739702853736120674542939458166202880988869702405087362 (-41047667567941472542867/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0772_5 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3999487794509361198880012969427870495850364839377170776986578174212721109073058669079894484280605674010755606803639782972491956829909653296288775245665720867225454497025464032230417303774854953158695534040804882170266426635608593504583450773483650 (-41055242485234260795883/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0772_6 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3999025122867285763082411221679133794214181843039392418620314265508516020033685963206295871882049388089656367846849342947073839960460261144876148796684881859113901901645399451502791170896204881714302147605021740204590485661701321803761509826912518 (-32840394650574366612983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0772_7 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 4000166369165631629755934713321952961241476451730314780830826763759688059650011297741042057493164246251012261478619565020147956019017015722129039034132878143625427082745581676278208831428094430263642864433175667688866116433156758944270415743246594 (-32849766002297211075017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0772_8 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3999522436928093917931161251844149346953690374290194915301156248079564028631252546758447679947763992346933429376923510429590666914662161729628733557767710582379866592439743593123334937824819395883309891098593588610156826176792126942949648734470274 (-3284447882521801763/713000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0772_9 : ReplayLeaf 68 9 := (decodeReplayLeaf 16 3997545969728167579246002314242950251143407149708815258594849318350935631420337818895270263282536170870891121850123665566491263272526530211041923554826283491565961084973348288305224951914763259352159804293947323739936575854047278066209846124962054 (-16414123753216371290983/3565000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0772 : ChartTree 68 9 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band3Box0772_0)
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0772_1)
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0772_2)
              (.leaf leaf_relativeHlawka330Band3Box0772_3)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0772_4)
            (.leaf leaf_relativeHlawka330Band3Box0772_5)))
        (.leaf leaf_relativeHlawka330Band3Box0772_6))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0772_7)
          (.leaf leaf_relativeHlawka330Band3Box0772_8))
        (.leaf leaf_relativeHlawka330Band3Box0772_9)))

private def supportIndex_relativeHlawka330Band3Box0772 {n : ℕ} (start : ℕ) (h : start+n≤68)
    (j : Fin n) : Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0772_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0772.support (supportIndex_relativeHlawka330Band3Box0772 0 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0772_through68 : ∀ j : Fin 4, ((model_relativeHlawka330Band3Box0772.support (supportIndex_relativeHlawka330Band3Box0772 64 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0772 : ∀ j, ((model_relativeHlawka330Band3Box0772.support j).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0772 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0772_through64 a
    rwa [hEq] at hValid
  by_cases ht68 : j.val<68
  · let a : Fin 4 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0772 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0772_through68 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0772_0_valid : leaf_relativeHlawka330Band3Box0772_0.Valid model_relativeHlawka330Band3Box0772 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0772) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band3Box0772_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0772_1_valid : leaf_relativeHlawka330Band3Box0772_1.Valid model_relativeHlawka330Band3Box0772 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0772) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0772_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0772_2_valid : leaf_relativeHlawka330Band3Box0772_2.Valid model_relativeHlawka330Band3Box0772 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0772) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0772_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0772_3_valid : leaf_relativeHlawka330Band3Box0772_3.Valid model_relativeHlawka330Band3Box0772 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0772) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0772_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0772_4_valid : leaf_relativeHlawka330Band3Box0772_4.Valid model_relativeHlawka330Band3Box0772 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0772) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0772_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0772_5_valid : leaf_relativeHlawka330Band3Box0772_5.Valid model_relativeHlawka330Band3Box0772 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0772) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0772_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0772_6_valid : leaf_relativeHlawka330Band3Box0772_6.Valid model_relativeHlawka330Band3Box0772 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0772) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0772_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0772_7_valid : leaf_relativeHlawka330Band3Box0772_7.Valid model_relativeHlawka330Band3Box0772 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0772) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0772_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0772_8_valid : leaf_relativeHlawka330Band3Box0772_8.Valid model_relativeHlawka330Band3Box0772 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0772) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0772_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0772_9_valid : leaf_relativeHlawka330Band3Box0772_9.Valid model_relativeHlawka330Band3Box0772 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0772) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0772_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0772 : tree_relativeHlawka330Band3Box0772.Valid model_relativeHlawka330Band3Box0772 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0772_0_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0772_1_valid,⟨leaf_relativeHlawka330Band3Box0772_2_valid,leaf_relativeHlawka330Band3Box0772_3_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0772_4_valid,leaf_relativeHlawka330Band3Box0772_5_valid⟩⟩,leaf_relativeHlawka330Band3Box0772_6_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0772_7_valid,leaf_relativeHlawka330Band3Box0772_8_valid⟩,leaf_relativeHlawka330Band3Box0772_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0772 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0772.orders model_relativeHlawka330Band3Box0772.signs := by
    simpa only [model_relativeHlawka330Band3Box0772,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0772.orders model_relativeHlawka330Band3Box0772.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0772.orders model_relativeHlawka330Band3Box0772.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0772.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0770_1_valid
    · exact cap_relativeHlawka330Band3Box0770_0_valid
    · exact cap_relativeHlawka330Band3Box0770_4_valid
    · exact cap_relativeHlawka330Band3Box0770_3_valid
    · exact cap_relativeHlawka330Band3Box0770_5_valid
    · exact cap_relativeHlawka330Band3Box0770_6_valid
    · exact cap_relativeHlawka330Band3Box0770_2_valid
    · exact cap_relativeHlawka330Band3Box0772_7_valid
    · exact cap_relativeHlawka330Band3Box0772_8_valid
  have hExtra : model_relativeHlawka330Band3Box0772.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0772.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0772,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0772.signs i (model_relativeHlawka330Band3Box0772.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0772 p (279/80 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n128,support_relativeHlawka330Band3Box0772,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0772 valid_relativeHlawka330Band3Box0772
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (279/80 : ℝ)≤p) (hb : p≤(7/2 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0770 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0771 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0772 p ha hb X h he ht

#print axioms solution
