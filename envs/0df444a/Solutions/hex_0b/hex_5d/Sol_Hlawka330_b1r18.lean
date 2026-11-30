-- Prove2me | solution 1 for Hlawka330.b1r18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:00:51.943631+00:00
-- url     : https://prove2.me/submissions/3e866a5d-e2c6-414b-9f70-6dc1e8bb05b4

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

def gridExponentsRelative269d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111377359946, 10111377359949), (10223120779269, 10223120779272), (10335228631338, 10335228631341),
  (10447699309133, 10447699309136), (10560531224862, 10560531224865), (10673722809586, 10673722809589), (10787272512859, 10787272512862),
  (10901178802370, 10901178802373), (11015440163600, 11015440163603), (11130055099492, 11130055099495), (11245022130116, 11245022130119),
  (11360339792359, 11360339792362), (11476006639608, 11476006639611), (11592021241454, 11592021241457), (11708382183394, 11708382183397),
  (11825088066545, 11825088066548), (11942137507363, 11942137507366), (12059529137372, 12059529137375), (12177261602896, 12177261602899),
  (12295333564800, 12295333564803), (12413743698237, 12413743698240), (12532490692399, 12532490692402), (12651573250276, 12651573250279),
  (12770990088421, 12770990088424), (12890739936719, 12890739936722), (13010821538163, 13010821538166), (13131233648633, 13131233648636),
  (13251975036683, 13251975036686), (13373044483330, 13373044483333), (13494440781851, 13494440781854), (13616162737579, 13616162737582),
  (13738209167712, 13738209167715), (13860578901120, 13860578901123), (13983270778156, 13983270778159), (14106283650475, 14106283650478),
  (14229616380856, 14229616380859), (14353267843025, 14353267843028), (14477236921483, 14477236921486), (14601522511342, 14601522511345),
  (14726123518159, 14726123518162), (14851038857776, 14851038857779), (14976267456160, 14976267456163), (15101808249257, 15101808249260),
  (15227660182832, 15227660182835), (15353822212327, 15353822212330), (15480293302719, 15480293302722), (15607072428373, 15607072428376),
  (15734158572905, 15734158572908), (15861550729051, 15861550729054), (15989247898527, 15989247898530), (16117249091906, 16117249091909),
  (16245553328483, 16245553328486), (16374159636157, 16374159636160), (16503067051304, 16503067051307), (16632274618657, 16632274618660),
  (16761781391191, 16761781391194), (16891586430004, 16891586430007), (17021688804207, 17021688804210), (17152087590810, 17152087590813),
  (17282781874615, 17282781874618), (17413770748107, 17413770748110), (17545053311353, 17545053311356), (17676628671894, 17676628671897),
  (17808495944647, 17808495944650), (17940654251808, 17940654251811), (18073102722749, 18073102722752), (18205840493928, 18205840493931),
  (18338866708791, 18338866708794), (18472180517685, 18472180517688), (18605781077761, 18605781077764), (18739667552893, 18739667552896),
  (18873839113583, 18873839113586), (19008294936884, 19008294936887), (19143034206307, 19143034206310), (19278056111745, 19278056111748),
  (19413359849390, 19413359849393), (19548944621653, 19548944621656), (19684809637086, 19684809637089), (19820954110303, 19820954110306),
  (19957377261910, 19957377261913), (20094078318424, 20094078318427), (20231056512206, 20231056512209), (20368311081385, 20368311081388),
  (20505841269788, 20505841269791), (20643646326873, 20643646326876), (20781725507660, 20781725507663), (20920078072661, 20920078072664),
  (21058703287819, 21058703287822), (21197600424439, 21197600424442), (21336768759128, 21336768759131), (21476207573727, 21476207573730),
  (21615916155255, 21615916155258), (21755893795846, 21755893795849), (21896139792686, 21896139792689), (22036653447962, 22036653447965),
  (22177434068797, 22177434068800), (22318480967195, 22318480967198), (22459793459988, 22459793459991), (22601370868777, 22601370868780),
  (22743212519881, 22743212519884), (22885317744280, 22885317744283), (23027685877567, 23027685877570), (23170316259894, 23170316259897),
  (23313208235918, 23313208235921), (23456361154757, 23456361154760), (23599774369937, 23599774369940), (23743447239343, 23743447239346),
  (23887379125174, 23887379125177), (24031569393890, 24031569393893), (24176017416175, 24176017416178), (24320722566883, 24320722566886),
  (24465684224995, 24465684224998), (24610901773578, 24610901773581), (24756374599736, 24756374599739), (24902102094573, 24902102094576),
  (25048083653144, 25048083653147), (25194318674420, 25194318674423), (25340806561240, 25340806561243), (25487546720276, 25487546720279),
  (25634538561990, 25634538561993), (25781781500596, 25781781500599), (25929274954019, 25929274954022), (26077018343860, 26077018343863),
  (26225011095355, 26225011095358), (26373252637340, 26373252637343), (26521742402215, 26521742402218), (26670479825902, 26670479825905),
  (26819464347819, 26819464347822)
]

def supportGridRelative269d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative269d80n128[i.val]!⟩

theorem supportGridValidRelative269d80n128 : supportGridRelative269d80n128.Valid (269/189:ℚ) (269/189:ℚ) := by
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
private def cap_relativeHlawka330Band1Box0180_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2709/6250000:ℚ),(22187/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0180_0_valid : cap_relativeHlawka330Band1Box0180_0.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0180_0) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(113653371/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113653371/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0180_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22187/10000000:ℚ),(22187/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0180_1_valid : cap_relativeHlawka330Band1Box0180_1.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0180_1) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0180_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999776842197/1000000000000:ℚ),(100099/25000000:ℚ),(6933/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0180_2_valid : cap_relativeHlawka330Band1Box0180_2.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0180_2) (p:=(537/160:ℚ)) (caps:=![⟨(113653371/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113653371/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0180_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(38973557173/39062500000:ℚ),(8869/4000000:ℚ),(2043419/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0180_3_valid : cap_relativeHlawka330Band1Box0180_3.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0180_3) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0180_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000001411/1250000000000:ℚ),(22187/10000000:ℚ),(283161/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0180_4_valid : cap_relativeHlawka330Band1Box0180_4.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0180_4) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0180_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(38973557173/39062500000:ℚ),(2043419/100000000:ℚ),(8869/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0180_5_valid : cap_relativeHlawka330Band1Box0180_5.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0180_5) (p:=(537/160:ℚ)) (caps:=![⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0180_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000001411/1250000000000:ℚ),(283161/25000000:ℚ),(22187/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0180_6_valid : cap_relativeHlawka330Band1Box0180_6.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0180_6) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0180_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977230637367/10000000000000:ℚ),(2043419/100000000:ℚ),(282977/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0180_7_valid : cap_relativeHlawka330Band1Box0180_7.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0180_7) (p:=(537/160:ℚ)) (caps:=![⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0180_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000001411/1250000000000:ℚ),(283161/25000000:ℚ),(283161/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0180_8_valid : cap_relativeHlawka330Band1Box0180_8.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0180_8) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0180_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977230637367/10000000000000:ℚ),(282977/25000000:ℚ),(2043419/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0180_9_valid : cap_relativeHlawka330Band1Box0180_9.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0180_9) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0180 : ChartReplay 128 66 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n128 (by decide) (269/189:ℚ) 24566639712170606125049496353665494957859104851001379013418235821819623737085924008696506018088417759829539962292511120126355819525426114460550455569148066498511451361975657938868588319423424806744211827361170124229268926224608671504884649911618983617182608036429239650112998663334635811196161196010930999246053898385940964200619529253353426288127719134866380875435203869896735927803111712857315405124064209577987969505079209690982759277769669099468731564427569098833754468888694246117447088587812680986631163782960615885876179973707839497470810792330569739220518500625427653766096240082098297912377062254305423022750416716908674101590001181426581650243020221012104287568279456297014123405750399647496006486030731845139723714265678575481220618314099430468964816555242999977258044093400117246226997059853326094965551301662129921385484876793018866107767772884944618785475489033734678165852315622692546075991545501861248816859472537755410499623035760992735563278906940730725589232248185925198304204658583150289830939787285801170169935490231946819827057754777877414993527047960019464658659237752301339491121699099208289915831728875276557157518544761422923508604455354967796295111460037418495350352952788240184599234343925296623521548576866359015703205149269975238898705654640509439882955851789418971325451023129466157660831717364985315055528023785031739612312605333253939966469516548916812051229765604479694908337212203229494835596167923808491084511960436556772661309661636865725726382456626431644895899650787091566316949660785861419352191829098720019117387364787351107468300702750414193008276983000138431513808939148676744113968002023767892963267649003034005266506358212043345031492863061143101437198095750244674 j.val
  caps := ![cap_relativeHlawka330Band1Box0180_0,cap_relativeHlawka330Band1Box0180_1,cap_relativeHlawka330Band1Box0180_2,cap_relativeHlawka330Band1Box0180_3,cap_relativeHlawka330Band1Box0180_4,cap_relativeHlawka330Band1Box0180_5,cap_relativeHlawka330Band1Box0180_6,cap_relativeHlawka330Band1Box0180_7,cap_relativeHlawka330Band1Box0180_8,cap_relativeHlawka330Band1Box0180_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0180_0 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3748557231652814787765761220476115409238379593254833772629035207560414495443157488297067150361502503581191028146724001325524522774402807738383068660981269708664114481974611750344825130149760149123105932209513604615792755510613827877133021538209921 (-517793605895481947571/119930000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_1 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3748932750262497538309175211463185234441039086475642254445344907556497107272083675057004387858756656649168437395943088892227703365853809941264797896054722342043727752157850371565497472704202506305586256265333539903841225085162229697974482811027714 (-1618267087872541167086163/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_2 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3748895711526077262435974835283025921958678963066931018402576441279222522189539184468988356518118156979826717818049823638453461291993177783896057820223989299413205610420005729575914438947078626139342715029408025146464898588128483730889653976367362 (-258920176383808883727/59965000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_3 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3749004457464582466548998024412316659615575863501683511026257804983250370185902159445720760998628182104466983949431934283070501003270666255179680595497831527569494040205915628042406138458362280904627199554072462522117211177557190369686346099917058 (-323659609487855400151431/74956250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_4 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3743328726929495371569213688812344147849941250082193994616703310643504913998944601472174875558841475105535440153736106116357201130692537231310294676214755982030356014135536559898371428572089559526395768057524123178607357260400034579441611804049665 (-403962018470169385445289/93695312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_5 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3744453693895730206483529423772750122788260892507470325754794140441999143383443261305537129612785154409158942377882780546735774960080175059778708213857791468738645154800211781130492341293620760098906561604596701072528776920646474914012070826541313 (-808166830594972287932097/187390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_6 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3748304758746963739376776139972608795271885093897694448169340702190312012582767303554659270195000463157972963648154162407161216250570373412452665769838248432082421916145723834195212841400021946693145380130259116840694557849423555849651344130683008 (-202249507287592576167957/46847656250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_7 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3742503508049563523189960481250190016895502362203073765438763841806291371251841924151661777338267898685715611872115976479084791695155165828028758135328524531155290893634688334254817294601130006474414617754232641970996592880956536689087420029796613 (-1615491827619540137288931/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_8 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3747519261437383444650256557481504698696647228433921366419186631603485862063169135200933757652885638743890975023362703869819795516200332304993107091972396477714477285312742718905744890908542655468817255151108860771204447029249598507948569726615814 (-517650228255057107337/119930000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_9 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3748864950100119095651595784649874610176113056462979621358294442981576895905868195297388006588723659867725354001380383950763571175660018534272983366911116531267637929921017654532324217248021325342040190122457874142874336735913422845769646450213126 (-101139864611288252320809/23423828125000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_10 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3748069763332067237978350397767155651250328085521265956750335107463982703737582712403586270142112582513937231199651642230195603916844058597035899520743894620949807223618145413499132068297435243613608415517665893267575393649544968057080529773686914 (-1617894577723085876796969/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_11 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3742569823536853152784210478665015218855076574385298791792295644757368340838554936750624068449863643369532532721436285451396432971303353564406137884310047380580593705198971505186763901096411070582684316109393736543336460919152511759139442457464962 (-1615520503724084731413627/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_12 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3744313092560149179802066693719367945958139406392672265135075065937713867682093253696837743589802647290949531398617784081670936849387154557135473774047341298130609821881571233830301022286659004213725141463371787663287370044995665693580985699344514 (-129301839672637615251/29982500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0180_13 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3744891646999927540084242695782550812857657717214661303299409492612214440450941210723769569176861595083705718255934375914683599788872847039672477454590079928227265867836985442352547634077866789375633242326664661291170260003744601586671197072834690 (-80826136389967976201007/18739062500000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0180 : ChartTree 66 10 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 2 true
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band1Box0180_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0180_1)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band1Box0180_2)
                    (.leaf leaf_relativeHlawka330Band1Box0180_3))))
              (.leaf leaf_relativeHlawka330Band1Box0180_4))
            (.leaf leaf_relativeHlawka330Band1Box0180_5))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0180_6)
            (.leaf leaf_relativeHlawka330Band1Box0180_7)))
        (.leaf leaf_relativeHlawka330Band1Box0180_8))
      (.leaf leaf_relativeHlawka330Band1Box0180_9))
    (.split 1 false
      (.split 2 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0180_10)
          (.leaf leaf_relativeHlawka330Band1Box0180_11))
        (.leaf leaf_relativeHlawka330Band1Box0180_12))
      (.leaf leaf_relativeHlawka330Band1Box0180_13))

private def supportIndex_relativeHlawka330Band1Box0180 {n : ℕ} (start : ℕ) (h : start+n≤66)
    (j : Fin n) : Fin 66 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0180_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0180.support (supportIndex_relativeHlawka330Band1Box0180 0 (by decide) j)).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0180_through66 : ∀ j : Fin 2, ((model_relativeHlawka330Band1Box0180.support (supportIndex_relativeHlawka330Band1Box0180 64 (by decide) j)).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0180 : ∀ j, ((model_relativeHlawka330Band1Box0180.support j).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0180 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0180_through64 a
    rwa [hEq] at hValid
  by_cases ht66 : j.val<66
  · let a : Fin 2 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0180 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0180_through66 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0180_0_valid : leaf_relativeHlawka330Band1Box0180_0.Valid model_relativeHlawka330Band1Box0180 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0180_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_1_valid : leaf_relativeHlawka330Band1Box0180_1.Valid model_relativeHlawka330Band1Box0180 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0180_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_2_valid : leaf_relativeHlawka330Band1Box0180_2.Valid model_relativeHlawka330Band1Box0180 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0180_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_3_valid : leaf_relativeHlawka330Band1Box0180_3.Valid model_relativeHlawka330Band1Box0180 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0180_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_4_valid : leaf_relativeHlawka330Band1Box0180_4.Valid model_relativeHlawka330Band1Box0180 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0180_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_5_valid : leaf_relativeHlawka330Band1Box0180_5.Valid model_relativeHlawka330Band1Box0180 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0180_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_6_valid : leaf_relativeHlawka330Band1Box0180_6.Valid model_relativeHlawka330Band1Box0180 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band1Box0180_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_7_valid : leaf_relativeHlawka330Band1Box0180_7.Valid model_relativeHlawka330Band1Box0180 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band1Box0180_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_8_valid : leaf_relativeHlawka330Band1Box0180_8.Valid model_relativeHlawka330Band1Box0180 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0180_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_9_valid : leaf_relativeHlawka330Band1Box0180_9.Valid model_relativeHlawka330Band1Box0180 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0180_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_10_valid : leaf_relativeHlawka330Band1Box0180_10.Valid model_relativeHlawka330Band1Box0180 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0180_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_11_valid : leaf_relativeHlawka330Band1Box0180_11.Valid model_relativeHlawka330Band1Box0180 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0180_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_12_valid : leaf_relativeHlawka330Band1Box0180_12.Valid model_relativeHlawka330Band1Box0180 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0180_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0180_13_valid : leaf_relativeHlawka330Band1Box0180_13.Valid model_relativeHlawka330Band1Box0180 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0180) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0180_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0180 : tree_relativeHlawka330Band1Box0180.Valid model_relativeHlawka330Band1Box0180 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0180_0_valid,⟨leaf_relativeHlawka330Band1Box0180_1_valid,⟨leaf_relativeHlawka330Band1Box0180_2_valid,leaf_relativeHlawka330Band1Box0180_3_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0180_4_valid⟩,leaf_relativeHlawka330Band1Box0180_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0180_6_valid,leaf_relativeHlawka330Band1Box0180_7_valid⟩⟩,leaf_relativeHlawka330Band1Box0180_8_valid⟩,leaf_relativeHlawka330Band1Box0180_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0180_10_valid,leaf_relativeHlawka330Band1Box0180_11_valid⟩,leaf_relativeHlawka330Band1Box0180_12_valid⟩,leaf_relativeHlawka330Band1Box0180_13_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0180 (p : ℝ) (hpa : (537/160 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (274264211/224868750 : ℝ) (3270988089/1499125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0180.orders model_relativeHlawka330Band1Box0180.signs := by
    simpa only [model_relativeHlawka330Band1Box0180,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0180.orders model_relativeHlawka330Band1Box0180.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0180.orders model_relativeHlawka330Band1Box0180.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0180.caps j).Valid (537/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0180_0_valid
    · exact cap_relativeHlawka330Band1Box0180_1_valid
    · exact cap_relativeHlawka330Band1Box0180_2_valid
    · exact cap_relativeHlawka330Band1Box0180_3_valid
    · exact cap_relativeHlawka330Band1Box0180_4_valid
    · exact cap_relativeHlawka330Band1Box0180_5_valid
    · exact cap_relativeHlawka330Band1Box0180_6_valid
    · exact cap_relativeHlawka330Band1Box0180_7_valid
    · exact cap_relativeHlawka330Band1Box0180_8_valid
    · exact cap_relativeHlawka330Band1Box0180_9_valid
  have hExtra : model_relativeHlawka330Band1Box0180.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0180.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0180,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0180.signs i (model_relativeHlawka330Band1Box0180.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0180 p (537/160 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n128,support_relativeHlawka330Band1Box0180,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0180 valid_relativeHlawka330Band1Box0180
private def cap_relativeHlawka330Band1Box0181_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954492662367/10000000000000:ℚ),(2042091/100000000:ℚ),(2042091/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0181_6_valid : cap_relativeHlawka330Band1Box0181_6.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0181_6) (p:=(537/160:ℚ)) (caps:=![⟨(931116947/1000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0181 : ChartReplay 128 127 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n128 (by decide) (269/189:ℚ) 198841325264768411573285524392515405348884838308891475257877558916106745478352188609187399867386565068516159730093903440511254241719835830413129952053578711287908734311524417981796839542602919164460452119742391235899394187356961973057038180645864477903362176322906614722058185768520021953993865961502987111292901738759960005509173733219758609602577008691473510884023397598092383993460663659096230466304262062534689152056439647580884051086009950745957465301925103880451573047119439576476930619284739507777847881875032427982349452173268176438238711950530373889873387276690154621427820941939333709243738757111665107516223329193699437581330059786887433654430596194916627868461679206431289565991531181224274364670538270924488557917417316332303345702165078352524389504119930171146538499895383112737909309002945691522618942770020796067795827478864380778652435880254931237738256934170472530121002055401878494776838847245086832439797343573837975087777604454307824133226420989689808819806274998743348586677456444208199064443475107769733445829340100903902553935659652753810429198523972283703603264734362793399766560185485743105277726269389192704689568412622476071890637855433132685537147674827224340050379345665464152048499198899166876746606309414360242407221185198072909891804208688451233021390833030613251099033958031562192503360344755985937267647504142438184601867627518670382549491060454739402971526994774610280398892479679604543737648708183108638584574133542244738652820016113496305685970363018339958884597849477814841619221912988944601425255656247652631578141520010475807700672522698591753486923644002175247519830362473882904353952842780909257588322866796293458631857251805978230715294676593928325875523479818753405404598432095368613889895882811950706470802714849439708022743786149388172277181414112271031787192071922493822104760497455493829370694801294142551915514233290272664214022477977582430651029360906592112125954809449813937438278750311737908775050256243858364935026704793205082217410140349272851866081119835537425867972252991062706658933310970469350229851658317433122891295168354897503854374237933393476434686149259700588152673046649969886126455207176283378961899664348841357210347352368582688482674779569563651240899000920098489515549908995735628639688664148382440355347752177744212486448210170964149093775172984147895397208656378052993566547733282854422867983586670988858340490776256901660720225232114322138673047752745403035279677074857078610741257348952586231799375110094324256341135910634518217944755288858753841991288174234489765977413060786413922796876864284893117125073539370087317840740764031937595821417286413167942013770080926056488088596511367831297790008143705011456553555444359561699418930505931092964568213518136443678967649450944936286349926967617601946299399574452425365186566803970142146837466702529806893540494194709585000469775909917197198066371324514907408326362119679272571176411193243565132405191027956814091836707169338054248267845655435037546735148194802292926640048216781628022126812426669757857786502212618002760788999704328246667943460757992675097365353186737711813720569683955276213577458045633577649246314794646308427060825113754874042247394119413264091409958939011188598351091581557498454320598119692409290387001721621257489612512376303803873451298737636 j.val
  caps := ![cap_relativeHlawka330Band1Box0180_4,cap_relativeHlawka330Band1Box0180_1,cap_relativeHlawka330Band1Box0180_5,cap_relativeHlawka330Band1Box0180_6,cap_relativeHlawka330Band1Box0180_9,cap_relativeHlawka330Band1Box0180_8,cap_relativeHlawka330Band1Box0181_6,cap_relativeHlawka330Band1Box0180_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0181_0 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3748367193241477568140744380719569157041845317916879273636683895793814239982357529182628423764921880738739967100527706478790110314701296853799295302456409757087309994540651281690234827988470432371348250056923040506643294090920848258285383921709185 (-1618022974682617159920087/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_1 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3748264646472640452253405985824294779517192120527418249841381153711394736530046778082263241230396296052360663647787706314964136727261600083014835784147951657470896487233204905780527869876230366176063264081434126071804920524187811625276556529459329 (-808989347266963830593703/187390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_2 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3748468046959775092471265531095693239100302664124779585327018440419905662908640572055593149831850674816598081831946479953734970966024165440929653480818762261229262644716725474230258149878290414459466537751928106506044862227844736795607396159307905 (-1618066505167032635776431/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_3 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3748435227826238117591235111908695928895314838828183282650672857219399425909109457848285713213819838539075671443247764467185047435158801695268182300435560973431354337862232882119370688680905305737529049359876052128097656960371813614607785012117633 (-1618052354012801862620181/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_4 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3735568903274025776585135930269081657095160767208642353790177283255252767475434784815646172096937630390484616748428453638872764994329186968004493481562932540258877835713228015050918267247545511541027322825679286536843065028535713888281165114552449 (-403124612526118776603201/93695312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_5 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3748839840858270290063873589273051443490554194397796902190232314374953995782425502129163088597555744461841006788877989673682782675707538541105314521052640236794128610288842114297737837345907144896804535777592031546836558150719341002023916910928001 (-101139187409428253385441/23423828125000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_6 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3747785200606757750869905499183556085583772707516419842186941111403229521811879076672501888748843562177912420007425317720081461951939035070686789666488207337405684898710981820456979506926859429378085487774595146895030906619546652830369556542324994 (-808885872389934163002231/187390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_7 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3747278379415995709531295545413780300657020964610201671307020243017361797267238739655802712559194899930012107595217870273404491657293255667416248619637498792483128932543348412847049414244194793941954361363291197380927095894521575916607753298182402 (-1617552979735628425762857/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_8 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3748635789197851918264078483245011076190428965592192669963636651048614617943084033833945681950945705447988852432985616366815710974635586197984750970569971951398305739284006334433568616981542363411671580159191107096035664243570043299337871052308738 (-1618138892632405658568393/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_9 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3747969117989220718079969616457991801435516868339438634509070067938925052385789730487479820688451902393844962322448244053722657960637108965813968359442514367473631027860828297692542167262181149340984580453011701472292111438799398399953578818076930 (-517712361525878136717/119930000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_10 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3748990965154128119729681744210911938372140358105801095538417382439978945428725655307423993938392650651332602010962405722777908362717256138979442522362067018595942328117125407500556095274370845243937527874527612927754760774639442806145650091163910 (-404573061880747578852357/93695312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_11 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3747623058458926776439996256423534006533444126376592267986652995592949087753253406719124834221708814620302214584176271231410964798662592124248152709980002845169526797904901977594355442842695870728360416585016887104288056221001923502276703803146370 (-1617701766946761184263837/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_12 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3747603601401187152633157729770345566146386612278065119821605586657414439316012669067572308045062198485257093245537582572841894144372478608820402707043071122694030804014544880266757553966216985307154846920576834254424552826759590632663636362629250 (-1617693334172183433237459/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_13 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3747816326689755054067254451961236473735160019812026570429303061701819033362711750630869547839608617429542276818069426425482978661872308863968100189530066482651085779392537444865929789813973164838361477943996338714726274435156484713272393422741633 (-1617785177938413052323873/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_14 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3747728600624872549275950085071095957777274450808206012118642820443637658502992466947618127716433039655880850598184232374815367255237191940892950125206540169895676129033383593673639858477958038804881371612845908709271337198531645040899079984447746 (-808873656124230800775999/187390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_15 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3747590083043801587791955906445678195311246619477769220788852668064157362341278523784790200819059093975189411111404206927925830516626957345375225541098173298936368993483500737067455102484160754896352313170138950509931117989358316713255351574659334 (-1617687548671917413222961/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0181_16 : ReplayLeaf 127 8 := (decodeReplayLeaf 16 3744361357523993246551768721500253597460327984865406285560475241833221059290142299105960998004358881386473882737146416505120822427596514852854076795595229632844648671243630222954880373103378700752496317830525028059107052743717394852231737632686343 (-808146902232502309927821/187390625000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0181 : ChartTree 127 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0181_0)
            (.leaf leaf_relativeHlawka330Band1Box0181_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0181_2)
            (.leaf leaf_relativeHlawka330Band1Box0181_3)))
        (.leaf leaf_relativeHlawka330Band1Box0181_4))
      (.leaf leaf_relativeHlawka330Band1Box0181_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0181_6)
              (.leaf leaf_relativeHlawka330Band1Box0181_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0181_8)
              (.leaf leaf_relativeHlawka330Band1Box0181_9)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0181_10)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0181_11)
              (.leaf leaf_relativeHlawka330Band1Box0181_12))))
        (.leaf leaf_relativeHlawka330Band1Box0181_13))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0181_14)
          (.leaf leaf_relativeHlawka330Band1Box0181_15))
        (.leaf leaf_relativeHlawka330Band1Box0181_16)))

private def supportIndex_relativeHlawka330Band1Box0181 {n : ℕ} (start : ℕ) (h : start+n≤127)
    (j : Fin n) : Fin 127 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0181_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0181.support (supportIndex_relativeHlawka330Band1Box0181 0 (by decide) j)).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0181_through127 : ∀ j : Fin 63, ((model_relativeHlawka330Band1Box0181.support (supportIndex_relativeHlawka330Band1Box0181 64 (by decide) j)).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0181 : ∀ j, ((model_relativeHlawka330Band1Box0181.support j).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0181 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0181_through64 a
    rwa [hEq] at hValid
  by_cases ht127 : j.val<127
  · let a : Fin 63 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0181 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0181_through127 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0181_0_valid : leaf_relativeHlawka330Band1Box0181_0.Valid model_relativeHlawka330Band1Box0181 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0181_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_1_valid : leaf_relativeHlawka330Band1Box0181_1.Valid model_relativeHlawka330Band1Box0181 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0181_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_2_valid : leaf_relativeHlawka330Band1Box0181_2.Valid model_relativeHlawka330Band1Box0181 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0181_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_3_valid : leaf_relativeHlawka330Band1Box0181_3.Valid model_relativeHlawka330Band1Box0181 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0181_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_4_valid : leaf_relativeHlawka330Band1Box0181_4.Valid model_relativeHlawka330Band1Box0181 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0181_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_5_valid : leaf_relativeHlawka330Band1Box0181_5.Valid model_relativeHlawka330Band1Box0181 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0181_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_6_valid : leaf_relativeHlawka330Band1Box0181_6.Valid model_relativeHlawka330Band1Box0181 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0181_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_7_valid : leaf_relativeHlawka330Band1Box0181_7.Valid model_relativeHlawka330Band1Box0181 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0181_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_8_valid : leaf_relativeHlawka330Band1Box0181_8.Valid model_relativeHlawka330Band1Box0181 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0181_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_9_valid : leaf_relativeHlawka330Band1Box0181_9.Valid model_relativeHlawka330Band1Box0181 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0181_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_10_valid : leaf_relativeHlawka330Band1Box0181_10.Valid model_relativeHlawka330Band1Box0181 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0181_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_11_valid : leaf_relativeHlawka330Band1Box0181_11.Valid model_relativeHlawka330Band1Box0181 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0181_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_12_valid : leaf_relativeHlawka330Band1Box0181_12.Valid model_relativeHlawka330Band1Box0181 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0181_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_13_valid : leaf_relativeHlawka330Band1Box0181_13.Valid model_relativeHlawka330Band1Box0181 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0181_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_14_valid : leaf_relativeHlawka330Band1Box0181_14.Valid model_relativeHlawka330Band1Box0181 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0181_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_15_valid : leaf_relativeHlawka330Band1Box0181_15.Valid model_relativeHlawka330Band1Box0181 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0181_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0181_16_valid : leaf_relativeHlawka330Band1Box0181_16.Valid model_relativeHlawka330Band1Box0181 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0181) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0181_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0181 : tree_relativeHlawka330Band1Box0181.Valid model_relativeHlawka330Band1Box0181 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0181_0_valid,leaf_relativeHlawka330Band1Box0181_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0181_2_valid,leaf_relativeHlawka330Band1Box0181_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0181_4_valid⟩,leaf_relativeHlawka330Band1Box0181_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0181_6_valid,leaf_relativeHlawka330Band1Box0181_7_valid⟩,⟨leaf_relativeHlawka330Band1Box0181_8_valid,leaf_relativeHlawka330Band1Box0181_9_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0181_10_valid,⟨leaf_relativeHlawka330Band1Box0181_11_valid,leaf_relativeHlawka330Band1Box0181_12_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0181_13_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0181_14_valid,leaf_relativeHlawka330Band1Box0181_15_valid⟩,leaf_relativeHlawka330Band1Box0181_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0181 (p : ℝ) (hpa : (537/160 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (274264211/224868750 : ℝ) (3270988089/1499125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0181.orders model_relativeHlawka330Band1Box0181.signs := by
    simpa only [model_relativeHlawka330Band1Box0181,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0181.orders model_relativeHlawka330Band1Box0181.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0181.orders model_relativeHlawka330Band1Box0181.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0181.caps j).Valid (537/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0180_4_valid
    · exact cap_relativeHlawka330Band1Box0180_1_valid
    · exact cap_relativeHlawka330Band1Box0180_5_valid
    · exact cap_relativeHlawka330Band1Box0180_6_valid
    · exact cap_relativeHlawka330Band1Box0180_9_valid
    · exact cap_relativeHlawka330Band1Box0180_8_valid
    · exact cap_relativeHlawka330Band1Box0181_6_valid
    · exact cap_relativeHlawka330Band1Box0180_7_valid
  have hExtra : model_relativeHlawka330Band1Box0181.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0181.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0181,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0181.signs i (model_relativeHlawka330Band1Box0181.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0181 p (537/160 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n128,support_relativeHlawka330Band1Box0181,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0181 valid_relativeHlawka330Band1Box0181
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (537/160 : ℝ)≤p) (hb : p≤(269/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (274264211/224868750 : ℝ) (3270988089/1499125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0180 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0181 p ha hb X h he ht

#print axioms solution
