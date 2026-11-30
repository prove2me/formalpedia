-- Prove2me | solution 1 for Hlawka330.b1r17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:00:10.236127+00:00
-- url     : https://prove2.me/submissions/0a8a3f8d-a69e-46a4-897f-ed3fb166d3eb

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

def gridExponentsRelative215d64n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223209641169, 10223209641172), (10447879551361, 10447879551364), (10673996940884, 10673996940887),
  (10901549321910, 10901549321913), (11130524497006, 11130524497009), (11360910548248, 11360910548251), (11592695826911, 11592695826914),
  (11825868943664, 11825868943667), (12060418759263, 12060418759266), (12296334375698, 12296334375701), (12533605127770, 12533605127773),
  (12772220575071, 12772220575074), (13012170494339, 13012170494342), (13253444872176, 13253444872179), (13496033898095, 13496033898098),
  (13739927957885, 13739927957888), (13985117627273, 13985117627276), (14231593665865, 14231593665868), (14479347011356, 14479347011359),
  (14728368773988, 14728368773991), (14978650231240, 14978650231243), (15230182822753, 15230182822756), (15482958145453, 15482958145456),
  (15736967948885, 15736967948888), (15992204130737, 15992204130740), (16248658732535, 16248658732538), (16506323935520, 16506323935523),
  (16765192056683, 16765192056686), (17025255544951, 17025255544954), (17286506977528, 17286506977531), (17548939056371, 17548939056374),
  (17812544604795, 17812544604798), (18077316564213, 18077316564216), (18343247990991, 18343247990994), (18610332053418, 18610332053421),
  (18878562028790, 18878562028793), (19147931300594, 19147931300597), (19418433355793, 19418433355796), (19690061782209, 19690061782212),
  (19962810265991, 19962810265994), (20236672589178, 20236672589181), (20511642627343, 20511642627346), (20787714347308, 20787714347311),
  (21064881804950, 21064881804953), (21343139143068, 21343139143071), (21622480589326, 21622480589329), (21902900454262, 21902900454265),
  (22184393129361, 22184393129364), (22466953085185, 22466953085188), (22750574869576, 22750574869579), (23035253105896, 23035253105899),
  (23320982491339, 23320982491342), (23607757795286, 23607757795289), (23895573857711, 23895573857714), (24184425587641, 24184425587644),
  (24474307961654, 24474307961657), (24765216022428, 24765216022431), (25057144877332, 25057144877335), (25350089697057, 25350089697060),
  (25644045714287, 25644045714290), (25939008222408, 25939008222411), (26234972574256, 26234972574259), (26531934180902, 26531934180905),
  (26829888510461, 26829888510464)
]

def supportGridRelative215d64n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative215d64n64[i.val]!⟩

theorem supportGridValidRelative215d64n64 : supportGridRelative215d64n64.Valid (215/151:ℚ) (215/151:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (537/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (71686752417/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (394665315767/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (384186752417/312500000000 : ℝ) ^ (537/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(384186752417/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(537/160:ℚ)) ⟨384186752417, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3468159335103/2500000000000 : ℝ) ^ (537/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3468159335103/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(537/160:ℚ)) ⟨3468159335103, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (537/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(274264211/224868750:ℚ),(3270988089/1499125000:ℚ),(720403/1000000:ℚ),(71686752417/312500000000:ℚ),(394665315767/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0170_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22187/10000000:ℚ),(22187/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0170_0_valid : cap_relativeHlawka330Band1Box0170_0.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0170_0) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0170_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2709/6250000:ℚ),(22187/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0170_1_valid : cap_relativeHlawka330Band1Box0170_1.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0170_1) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(113653371/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113653371/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0170_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999776842197/1000000000000:ℚ),(100099/25000000:ℚ),(6933/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0170_2_valid : cap_relativeHlawka330Band1Box0170_2.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0170_2) (p:=(537/160:ℚ)) (caps:=![⟨(113653371/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113653371/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0170_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(38973557173/39062500000:ℚ),(2043419/100000000:ℚ),(8869/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0170_3_valid : cap_relativeHlawka330Band1Box0170_3.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0170_3) (p:=(537/160:ℚ)) (caps:=![⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0170_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(38973557173/39062500000:ℚ),(8869/4000000:ℚ),(2043419/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0170_4_valid : cap_relativeHlawka330Band1Box0170_4.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0170_4) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0170_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000001411/1250000000000:ℚ),(283161/25000000:ℚ),(22187/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0170_5_valid : cap_relativeHlawka330Band1Box0170_5.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0170_5) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0170_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977230637367/10000000000000:ℚ),(2043419/100000000:ℚ),(282977/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0170_6_valid : cap_relativeHlawka330Band1Box0170_6.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0170_6) (p:=(537/160:ℚ)) (caps:=![⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0170_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000001411/1250000000000:ℚ),(283161/25000000:ℚ),(283161/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0170_7_valid : cap_relativeHlawka330Band1Box0170_7.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0170_7) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0170_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977230637367/10000000000000:ℚ),(282977/25000000:ℚ),(2043419/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0170_8_valid : cap_relativeHlawka330Band1Box0170_8.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0170_8) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0170 : ChartReplay 64 109 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative215d64n64 (by decide) (215/151:ℚ) 19679150038173923785012277451455411668935930055598830695377635254343974303130831269190132223023578792966299516980089120440475361668628621781306977039618891011610815651714529682429446626746210074481801641340014189084611164864212581591580486039182384622734533276433838859430139998965662526048004498237569402540390188092479203479960407050847916755283271366476114635076970291197539455657414010913413913143879494862969365341636463778302966806221061016411221530881318774391773436204455471477642784596349077274513254479841841284235335218879525211688878666384744537503042249818956914984289079514167003433034203319642390662549497075727995010638469364518553726713020713188250332773508308323283073507157607700682312787660653050172307384798040864183876886486631967928951308724887297842880363314257119664385681869236389936367160323056945257184027364144850870964782212529542874685430258172636242253988964074359162353920209515619560946471945565125539408988666640954312716094319865887382463823848038379062726260495748394852114867635718131138351619523393613462699929105817392941405588791491404130607215636624555151583899371115626094725654718001697848747995730394076538729302022826224880044972844695298961543830554850230013043741629016204322372684416809782845868362548764097585228348271719555667465952320331732587129731690175043823349780571557152560983645005166104589388667089234482048229784845408787410748173871129841291225741990483754537118353412756186836564627429571454997020321028347731223287902867271333480077440104567265802393365019473352607218153700924808212155218890460641624565977166362818937229208115751668134796471945742395347770335141205567812759999373229909730682302387288966640800420354298615335808576242296324261208787161551591079330708398554923978880116290938247518420362971437066610872500032213248925872130325215584963309765458095766190782754641390105843178013374040876441157175860440985000092359085013280116279541318438090764006726665855402547538998450875380547841007863226767342384686568598071808825051068511597666420151039948437397700434830974197715936650327350404189596937753674750161868821024085789843349942484935847053732343505546113625119893444033502655561425053958124811340466389317713844948986401267583327920924415301231719378240686308312695942725102938169170998034860157040495283070512795630026833454682639964757177511550193868471024785858524206154853179278206301421070284162479246719616104843621566001804626004209663758386678324314938039950607892160804186188029683738197129663984343026666487931095936398127502313454169352547886192655084162337078427415451726309555701659691949196076476487589063045519906315258738856246948513189590022093987064547559295859372451140926680658297233650421405923652380545647175538516260320770844788560335003096175127477695135752348126513772754796782893363568199418667799638027011410720 j.val
  caps := ![cap_relativeHlawka330Band1Box0170_0,cap_relativeHlawka330Band1Box0170_1,cap_relativeHlawka330Band1Box0170_2,cap_relativeHlawka330Band1Box0170_3,cap_relativeHlawka330Band1Box0170_4,cap_relativeHlawka330Band1Box0170_5,cap_relativeHlawka330Band1Box0170_6,cap_relativeHlawka330Band1Box0170_7,cap_relativeHlawka330Band1Box0170_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0170_0 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3748007719541523823948183418358551022019840527440805198957523668533338278388757738009217308216429265867791702443994079777724903438502447160300582812568680358958581469705668164156273792657933149237379908055587308071688989403006567917160332818186496 (-1617867795524137752686163/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_1 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3748002171545140259802282554152342628214729546980213842655471719507429273551480692145522049683225849816412603671235403493170127677309785164887284840178781925562836040100340701844004999152630597427428683990598506689007760483673628853165455572009216 (-129429232548497750481/29982500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_2 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3748350210642218732671308137858722518795376120650720556048215982680290355391578360084753421959549308562167859902608417875499181757370289589894373636029882802406007947047734173989846292827123153112453747158953053224694991961090759369114180838973569 (-1618015619740799834788383/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_3 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3748929103692104671129968972592522348012529118198668517031658120868224196133115537595907506538175262197451557268544885376183548761976032280247507945779469311164620580302886497156803324368531746304988793482214011519215429904595472495193031246414082 (-161826556208315203410333/37478125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_4 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3748699656273591532068196327790217526380388840437497208054531163596852744961944972111269094941419865900164849387350731179413489411132848292029824599961751481187016685119472461102039565226011526207712246643419105061501327565959439878230520512971008 (-202270808511073063540971/46847656250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_5 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3748634460804351531858039984443313376689632267328259243628087368565869348489419969347645544647857441776954420847844551443915417315864447250723944625095850503693505702040103430218306531265562977322411729720992579693138356932392264422096851136741632 (-20226728947269769884519/4684765625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_6 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3748451194595173208453528528031466241971449626971714888872350906203877353684500966822577845062888972502039788440764037498622299208536606830194894056535639551777647088140777595351675795729536187524460348302727118373103395258954714130227101445456128 (-809029612219724936972769/187390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_7 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3748596119721362315131882764872717886988024505397217224106966388930236233711873932462374167109674974598373686128820547266840161311542508005977677000987621479245631201534275139728173930488859649940591737532687477268074597392761215602951893379412098 (-1618121789827465311119013/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_8 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3748666394342221179029609850850752029041961056833327333020434351645078291637116345760767973139109398714446488682285374403377084425989688000283263053519094393563075437390564117414154134082249266038239471603291634310732453593688684032652157070160000 (-809076056860137797742261/187390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_9 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3748217267104463084478442389346684451933054533842239876500092858737127367156772738446843888636803382971560153458748845562965964865061980912684326672828998119339605914273395136137861665478795486612849759599312373245342220312146029328264733756227712 (-1617958266168781643686467/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_10 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3747976254848418205179073992707948858805051283688691226412776382358818729708953883293056688537888611714526257242814258891819851691075001803481768186818294265315825235350394301304340409150831721805339971325678545287422460084495369165416719714369664 (-1617854229399326804261163/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_11 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3747896108440567018133169003931251837475495552923667557813225660193415760023033216213285573123747065927275982869642218757897011081744177475753481738901461816995583696726442440123181920152641548864974224072529771380096377304973510910873694660628608 (-1617819628508968704470181/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_12 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3747749750733151939025289102320911299984897794514945461194713706613443321935584118399725883566728096523120077575285095762138992230814971803882243789124701093860500839782578006615290366102152062495250512483488135132082698029893121759847971650863367 (-404439111022241935946799/93695312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_13 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3748380320894892480970921526452425101075570272544475356064480585374031601759241485542376285872919882317262561392070461384925245091264715263666674550080031934404085156598485161472007568803631764312231352608731924029635431981060719988787429749358853 (-323605722473667032085903/74956250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0170_14 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3744459684689946995057603647111411443999545963159550262711449207628257843894958431495885350122514758939776285293191028132173634972177186121759968770150341200364635838417793826161743317712599386232066612397757200292165798675084508530591091868147842 (-808168124329806310371723/187390625000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0170 : ChartTree 109 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band1Box0170_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band1Box0170_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0170_2)
                    (.leaf leaf_relativeHlawka330Band1Box0170_3))))
              (.leaf leaf_relativeHlawka330Band1Box0170_4))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0170_5)
              (.leaf leaf_relativeHlawka330Band1Box0170_6)))
          (.leaf leaf_relativeHlawka330Band1Box0170_7))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0170_8)
            (.leaf leaf_relativeHlawka330Band1Box0170_9))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0170_10)
            (.leaf leaf_relativeHlawka330Band1Box0170_11))))
      (.leaf leaf_relativeHlawka330Band1Box0170_12))
    (.split 0 true
      (.leaf leaf_relativeHlawka330Band1Box0170_13)
      (.leaf leaf_relativeHlawka330Band1Box0170_14))

private def supportIndex_relativeHlawka330Band1Box0170 {n : ℕ} (start : ℕ) (h : start+n≤109)
    (j : Fin n) : Fin 109 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0170_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0170.support (supportIndex_relativeHlawka330Band1Box0170 0 (by decide) j)).witness).Valid supportGridRelative215d64n64 (215/151:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0170_through109 : ∀ j : Fin 45, ((model_relativeHlawka330Band1Box0170.support (supportIndex_relativeHlawka330Band1Box0170 64 (by decide) j)).witness).Valid supportGridRelative215d64n64 (215/151:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0170 : ∀ j, ((model_relativeHlawka330Band1Box0170.support j).witness).Valid supportGridRelative215d64n64 (215/151:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0170 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0170_through64 a
    rwa [hEq] at hValid
  by_cases ht109 : j.val<109
  · let a : Fin 45 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0170 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0170_through109 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0170_0_valid : leaf_relativeHlawka330Band1Box0170_0.Valid model_relativeHlawka330Band1Box0170 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0170_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_1_valid : leaf_relativeHlawka330Band1Box0170_1.Valid model_relativeHlawka330Band1Box0170 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0170_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_2_valid : leaf_relativeHlawka330Band1Box0170_2.Valid model_relativeHlawka330Band1Box0170 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0170_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_3_valid : leaf_relativeHlawka330Band1Box0170_3.Valid model_relativeHlawka330Band1Box0170 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0170_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_4_valid : leaf_relativeHlawka330Band1Box0170_4.Valid model_relativeHlawka330Band1Box0170 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0170_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_5_valid : leaf_relativeHlawka330Band1Box0170_5.Valid model_relativeHlawka330Band1Box0170 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0170_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_6_valid : leaf_relativeHlawka330Band1Box0170_6.Valid model_relativeHlawka330Band1Box0170 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0170_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_7_valid : leaf_relativeHlawka330Band1Box0170_7.Valid model_relativeHlawka330Band1Box0170 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0170_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_8_valid : leaf_relativeHlawka330Band1Box0170_8.Valid model_relativeHlawka330Band1Box0170 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0170_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_9_valid : leaf_relativeHlawka330Band1Box0170_9.Valid model_relativeHlawka330Band1Box0170 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0170_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_10_valid : leaf_relativeHlawka330Band1Box0170_10.Valid model_relativeHlawka330Band1Box0170 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0170_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_11_valid : leaf_relativeHlawka330Band1Box0170_11.Valid model_relativeHlawka330Band1Box0170 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0170_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_12_valid : leaf_relativeHlawka330Band1Box0170_12.Valid model_relativeHlawka330Band1Box0170 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0170_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_13_valid : leaf_relativeHlawka330Band1Box0170_13.Valid model_relativeHlawka330Band1Box0170 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0170_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0170_14_valid : leaf_relativeHlawka330Band1Box0170_14.Valid model_relativeHlawka330Band1Box0170 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0170) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0170_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0170 : tree_relativeHlawka330Band1Box0170.Valid model_relativeHlawka330Band1Box0170 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0170_0_valid,⟨leaf_relativeHlawka330Band1Box0170_1_valid,⟨leaf_relativeHlawka330Band1Box0170_2_valid,leaf_relativeHlawka330Band1Box0170_3_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0170_4_valid⟩,⟨leaf_relativeHlawka330Band1Box0170_5_valid,leaf_relativeHlawka330Band1Box0170_6_valid⟩⟩,leaf_relativeHlawka330Band1Box0170_7_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0170_8_valid,leaf_relativeHlawka330Band1Box0170_9_valid⟩,⟨leaf_relativeHlawka330Band1Box0170_10_valid,leaf_relativeHlawka330Band1Box0170_11_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0170_12_valid⟩,⟨leaf_relativeHlawka330Band1Box0170_13_valid,leaf_relativeHlawka330Band1Box0170_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0170 (p : ℝ) (hpa : (537/160 : ℝ)≤p) (hpb : p≤(215/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (274264211/224868750 : ℝ) (3270988089/1499125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0170.orders model_relativeHlawka330Band1Box0170.signs := by
    simpa only [model_relativeHlawka330Band1Box0170,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0170.orders model_relativeHlawka330Band1Box0170.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0170.orders model_relativeHlawka330Band1Box0170.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0170.caps j).Valid (537/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0170_0_valid
    · exact cap_relativeHlawka330Band1Box0170_1_valid
    · exact cap_relativeHlawka330Band1Box0170_2_valid
    · exact cap_relativeHlawka330Band1Box0170_3_valid
    · exact cap_relativeHlawka330Band1Box0170_4_valid
    · exact cap_relativeHlawka330Band1Box0170_5_valid
    · exact cap_relativeHlawka330Band1Box0170_6_valid
    · exact cap_relativeHlawka330Band1Box0170_7_valid
    · exact cap_relativeHlawka330Band1Box0170_8_valid
  have hExtra : model_relativeHlawka330Band1Box0170.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0170.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0170,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0170.signs i (model_relativeHlawka330Band1Box0170.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0170 p (537/160 : ℝ) (215/64:ℚ) (215/151:ℚ) supportGridRelative215d64n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative215d64n64,support_relativeHlawka330Band1Box0170,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0170 valid_relativeHlawka330Band1Box0170
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (537/160 : ℝ)≤p) (hb : p≤(215/64 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (274264211/224868750 : ℝ) (3270988089/1499125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0170 p ha hb X h he ht

#print axioms solution
