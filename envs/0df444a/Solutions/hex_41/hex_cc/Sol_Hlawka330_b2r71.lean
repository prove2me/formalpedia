-- Prove2me | solution 1 for Hlawka330.b2r71
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:34:22.856106+00:00
-- url     : https://prove2.me/submissions/79f706df-d3bb-449b-b003-998d098368b2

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

def gridExponentsRelative69d20n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110187888589, 10110187888592), (10220724972794, 10220724972797), (10331609660340, 10331609660343),
  (10442840378331, 10442840378334), (10554415572870, 10554415572873), (10666333708688, 10666333708691), (10778593268780, 10778593268783),
  (10891192754058, 10891192754061), (11004130683008, 11004130683011), (11117405591354, 11117405591357), (11231016031737, 11231016031740),
  (11344960573399, 11344960573402), (11459237801874, 11459237801877), (11573846318686, 11573846318689), (11688784741062, 11688784741065),
  (11804051701643, 11804051701646), (11919645848206, 11919645848209), (12035565843397, 12035565843400), (12151810364461, 12151810364464),
  (12268378102989, 12268378102992), (12385267764664, 12385267764667), (12502478069015, 12502478069018), (12620007749182, 12620007749185),
  (12737855551673, 12737855551676), (12856020236147, 12856020236150), (12974500575182, 12974500575185), (13093295354061, 13093295354064),
  (13212403370558, 13212403370561), (13331823434733, 13331823434736), (13451554368726, 13451554368729), (13571595006558, 13571595006561),
  (13691944193940, 13691944193943), (13812600788082, 13812600788085), (13933563657507, 13933563657510), (14054831681870, 14054831681873),
  (14176403751782, 14176403751785), (14298278768635, 14298278768638), (14420455644434, 14420455644437), (14542933301628, 14542933301631),
  (14665710672953, 14665710672956), (14788786701269, 14788786701272), (14912160339403, 14912160339406), (15035830550003, 15035830550006),
  (15159796305384, 15159796305387), (15284056587383, 15284056587386), (15408610387218, 15408610387221), (15533456705346, 15533456705349),
  (15658594551326, 15658594551329), (15784022943687, 15784022943690), (15909740909795, 15909740909798), (16035747485724, 16035747485727),
  (16162041716129, 16162041716132), (16288622654126, 16288622654129), (16415489361166, 16415489361169), (16542640906917, 16542640906920),
  (16670076369152, 16670076369155), (16797794833630, 16797794833633), (16925795393985, 16925795393988), (17054077151616, 17054077151619),
  (17182639215581, 17182639215584), (17311480702490, 17311480702493), (17440600736401, 17440600736404), (17569998448718, 17569998448721),
  (17699672978095, 17699672978098), (17829623470331, 17829623470334), (17959849078279, 17959849078282), (18090348961753, 18090348961756),
  (18221122287430, 18221122287433), (18352168228764, 18352168228767), (18483485965893, 18483485965896), (18615074685555, 18615074685558),
  (18746933580999, 18746933581002), (18879061851903, 18879061851906), (19011458704288, 19011458704291), (19144123350439, 19144123350442),
  (19277055008825, 19277055008828), (19410252904019, 19410252904022), (19543716266621, 19543716266624), (19677444333183, 19677444333186),
  (19811436346133, 19811436346136), (19945691553704, 19945691553707), (20080209209858, 20080209209861), (20214988574219, 20214988574222),
  (20350028912004, 20350028912007), (20485329493949, 20485329493952), (20620889596249, 20620889596252), (20756708500484, 20756708500487),
  (20892785493563, 20892785493566), (21029119867651, 21029119867654), (21165710920112, 21165710920115), (21302557953448, 21302557953451),
  (21439660275231, 21439660275234), (21577017198052, 21577017198055), (21714628039455, 21714628039458), (21852492121884, 21852492121887),
  (21990608772623, 21990608772626), (22128977323740, 22128977323743), (22267597112037, 22267597112040), (22406467478987, 22406467478990),
  (22545587770686, 22545587770689), (22684957337802, 22684957337805), (22824575535518, 22824575535521), (22964441723486, 22964441723489),
  (23104555265772, 23104555265775), (23244915530812, 23244915530815), (23385521891359, 23385521891362), (23526373724437, 23526373724440),
  (23667470411294, 23667470411297), (23808811337354, 23808811337357), (23950395892175, 23950395892178), (24092223469398, 24092223469401),
  (24234293466709, 24234293466712), (24376605285792, 24376605285795), (24519158332284, 24519158332287), (24661952015737, 24661952015740),
  (24804985749575, 24804985749578), (24948258951049, 24948258951052), (25091771041202, 25091771041205), (25235521444825, 25235521444828),
  (25379509590422, 25379509590425), (25523734910164, 25523734910167), (25668196839858, 25668196839861), (25812894818905, 25812894818908),
  (25957828290266, 25957828290269), (26102996700423, 26102996700426), (26248399499341, 26248399499344), (26394036140438, 26394036140441),
  (26539906080546, 26539906080549)
]

def supportGridRelative69d20n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative69d20n128[i.val]!⟩

theorem supportGridValidRelative69d20n128 : supportGridRelative69d20n128.Valid (69/49:ℚ) (69/49:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (551/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1114816562131/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1528103996739/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6114816562131/5000000000000 : ℝ) ^ (551/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6114816562131/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(551/160:ℚ)) ⟨6114816562131, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13757737121001/10000000000000 : ℝ) ^ (551/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13757737121001/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(551/160:ℚ)) ⟨13757737121001, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (551/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(117236753/93670000:ℚ),(19891162113/9367000000:ℚ),(361943/500000:ℚ),(1114816562131/5000000000000:ℚ),(1528103996739/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0710_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(33143/100000000:ℚ),(18027/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0710_0_valid : cap_relativeHlawka330Band2Box0710_0.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0710_0) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(35668251/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/500000000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0710_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18027/10000000:ℚ),(18027/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0710_1_valid : cap_relativeHlawka330Band2Box0710_1.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0710_1) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0710_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999632182249/2000000000000:ℚ),(327397/100000000:ℚ),(180261/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0710_2_valid : cap_relativeHlawka330Band2Box0710_2.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0710_2) (p:=(551/160:ℚ)) (caps:=![⟨(35668251/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(35668251/500000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0710_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9980054026771/10000000000000:ℚ),(18017/10000000:ℚ),(443987/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0710_3_valid : cap_relativeHlawka330Band2Box0710_3.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0710_3) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0710_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9980054026771/10000000000000:ℚ),(443987/25000000:ℚ),(18017/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0710_4_valid : cap_relativeHlawka330Band2Box0710_4.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0710_4) (p:=(551/160:ℚ)) (caps:=![⟨(7762182641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0710_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(978109/100000000:ℚ),(18027/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0710_5_valid : cap_relativeHlawka330Band2Box0710_5.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0710_5) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0710_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990027010417/5000000000000:ℚ),(443987/25000000:ℚ),(977573/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0710_6_valid : cap_relativeHlawka330Band2Box0710_6.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0710_6) (p:=(551/160:ℚ)) (caps:=![⟨(7762182641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0710_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(978109/100000000:ℚ),(978109/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0710_7_valid : cap_relativeHlawka330Band2Box0710_7.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0710_7) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0710_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990027010417/5000000000000:ℚ),(977573/100000000:ℚ),(443987/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0710_8_valid : cap_relativeHlawka330Band2Box0710_8.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0710_8) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0710 : ChartReplay 128 81 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 516011460853610195658999990361742856408377106143210797508621682310807723311794400851018444787306728088551461130540619543674578083745417719664624131091971108651238520267209730229613289988618168332310766183993612985110303205448127236778925734104695680128988194572041756884145085166035627530253331194867709885846755251729240791558187938547301404177961988921287085257027879223230477389099898852345837818057046347121640650522858402560344903960453521879936415409948410271988586112347067564488299800012059395298552660630897231025010784578901110645281589210231983178507607564842175327442952525369772696653589708679421902282957172402449591757283933180280316332513345268181939356153337097549414936102414037057694233447457955820948757459932099230956661891349024466253979939510529183360617223992934591255764488129264168395686196026345756254861332587634850912496929884587065161829768219686428566245543587674823775710319658700591227377317845865762450239451501764434058922406574721738779058275844891550877921257125329601004456511926581761330219745404104382362982304078026840644829378659870534864698747609516006681827030179908918842735450561217154747494614274859987278633433245095774546295762552773875116898445564119499389340233646515304099595619718086349108119974377930484198545271073235187424558003316613978841533623939036468004302416041628753949214836739900010202799351787444626915098069866842642851235118740514148814839678600353786165421628626002446034295263273989506726709539611397187432497725244490217162587165296149422330973358623466403481277474294473848454470674901431419186473382343260555511305782590471755352762581887733905996965010249977327220177002140260709491515606092696721333026356325523639022021205044300650024302817370743054810379595414296201303843626502198715374227053050575729089638856466509768572126674601558244083174846147125247265536724638662564635218388926927652411194288009294844964646066608671741686887287679576036410030619665310650923855869388409737264733765218649923122201338464842145699589485394690511328761887373998949932787183668092549357780335824095486164229994573499382013300910356 j.val
  caps := ![cap_relativeHlawka330Band2Box0710_0,cap_relativeHlawka330Band2Box0710_1,cap_relativeHlawka330Band2Box0710_2,cap_relativeHlawka330Band2Box0710_3,cap_relativeHlawka330Band2Box0710_4,cap_relativeHlawka330Band2Box0710_5,cap_relativeHlawka330Band2Box0710_6,cap_relativeHlawka330Band2Box0710_7,cap_relativeHlawka330Band2Box0710_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0710_0 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3914822634767722554720172496573383624540003554646596211855528836774513864037127515123277466302640087560683184416706995191484736446288645952377984402353803870316312976108460561067077126112969995058369499740720835903140475796608428392776615846367361 (-10558866867549514317910239/2341750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0710_1 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3915337634694936658837803575491079581023607609358902922335547648801509612557358152456989492744000303761384154106439760168726444467021756878852366579480197933731711943246560373073503908115761725393080323009369020481019451740962445248938778149171458 (-10560255960028207587776103/2341750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0710_2 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3910890459772176832762492054940307114831269087571437320111106945476434134749293427063767265966117029359551831131923386153041494986356095642520321474788534897812220854860072447135379382753032337632089958576675200788364765495167140638289370631811329 (-21096522904394177918764761/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0710_3 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3914271872403724952588259370782735805117531309222104359408128408568918960375364519061886061001972385344047987127873065296423267367837729841708030455952270509450933705371068094175888682507368005762082582574234819681652449427011005919355415238979841 (-21114762784048891951114761/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0710_4 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3910119991542002196791050412453220245466401754824303496095520987372312037075935043692832913354407518051280596535533764360454440678780099491652930934497634323814340063884175966911919738173496924026771661878127329485685735910126771498795249558008065 (-21092366514226018272316731/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0710_5 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3914536431085736065400801581355367350556294467104091446359268810113908511999445720829005103463781048141392130936568456833479235424111954663553416569904612620844880377713899866542162219089399286999750201592418915632052378475415729190479779111563392 (-5279047503492408172857873/1170875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0710_6 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3913799615490903050551747480846321156187416296508270484182788474098648692476152309787780153831017662859879913216553223886266179929049352038121220047143783090808367034212367786313026590093150918717542241509085420953648484947950338196927379834466432 (-21112215342338713798966731/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0710_7 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3912014879752852504880534511726398719414572698714033085291521807766676544351849168708767433088805854807178675145669535260688447893268194777796038299064242330779225648974508576176816503658837910387220652336989777909894720899145605020174300141498628 (-21102588177463826667535239/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0710_8 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3915323230741884169901148115014968201674530781443642351991262161510818368499138997420357421086926728218183050382208665453843536869319368576338899827825494447228554744254143236903540560405826218589655063957560972100124878270809202921006766516515077 (-5280108513408856967802549/1170875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0710_9 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3914461077313258511826214409854788820739626700523600178649754474879891696763497014326152717674649907485727286520303696789550919307784101406619886389906743888745330461236681054728741230994047057164210331906710792640133910983483572602129474731553029 (-422315670609691106967/93670000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0710_10 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3915329794568592347529814530726163028390664477439510466287027931509306472034170681047238924203650042526866270561784438655613829341012380732724656229778641569885018998375181232427816640537777580705025971701640751549056338571419908156726490911940738 (-4224094004894499503679087/936700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0710_11 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3912136024030693437690794667438525696813104011763733439844457780652215942044077473681813904328909427224109290801933967603663006823344957276743529733879678878208364131225739634939229526430681873217076416834100160546886517331762024678950561408508034 (-422064836060895043137/93670000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0710_12 : ReplayLeaf 81 9 := (decodeReplayLeaf 16 3910656167624427244396609187198157654775452110962387353690186091276585384686146049849185306062350724617114393894281491391428063930516196099389463415462007445846379486797454065831655763787589885240569182435801896467080054474466057818964725807485058 (-10547629613305857185390337/2341750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0710 : ChartTree 81 9 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band2Box0710_0)
                (.leaf leaf_relativeHlawka330Band2Box0710_1))
              (.leaf leaf_relativeHlawka330Band2Box0710_2))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band2Box0710_3)
              (.leaf leaf_relativeHlawka330Band2Box0710_4)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0710_5)
              (.leaf leaf_relativeHlawka330Band2Box0710_6))
            (.leaf leaf_relativeHlawka330Band2Box0710_7)))
        (.leaf leaf_relativeHlawka330Band2Box0710_8))
      (.leaf leaf_relativeHlawka330Band2Box0710_9))
    (.split 2 true
      (.split 1 true
        (.leaf leaf_relativeHlawka330Band2Box0710_10)
        (.leaf leaf_relativeHlawka330Band2Box0710_11))
      (.leaf leaf_relativeHlawka330Band2Box0710_12))

private def supportIndex_relativeHlawka330Band2Box0710 {n : ℕ} (start : ℕ) (h : start+n≤81)
    (j : Fin n) : Fin 81 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0710_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0710.support (supportIndex_relativeHlawka330Band2Box0710 0 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0710_through81 : ∀ j : Fin 17, ((model_relativeHlawka330Band2Box0710.support (supportIndex_relativeHlawka330Band2Box0710 64 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0710 : ∀ j, ((model_relativeHlawka330Band2Box0710.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0710 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0710_through64 a
    rwa [hEq] at hValid
  by_cases ht81 : j.val<81
  · let a : Fin 17 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0710 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0710_through81 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0710_0_valid : leaf_relativeHlawka330Band2Box0710_0.Valid model_relativeHlawka330Band2Box0710 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0710_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0710_1_valid : leaf_relativeHlawka330Band2Box0710_1.Valid model_relativeHlawka330Band2Box0710 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0710_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0710_2_valid : leaf_relativeHlawka330Band2Box0710_2.Valid model_relativeHlawka330Band2Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0710_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0710_3_valid : leaf_relativeHlawka330Band2Box0710_3.Valid model_relativeHlawka330Band2Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band2Box0710_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0710_4_valid : leaf_relativeHlawka330Band2Box0710_4.Valid model_relativeHlawka330Band2Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0710_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0710_5_valid : leaf_relativeHlawka330Band2Box0710_5.Valid model_relativeHlawka330Band2Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0710_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0710_6_valid : leaf_relativeHlawka330Band2Box0710_6.Valid model_relativeHlawka330Band2Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0710_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0710_7_valid : leaf_relativeHlawka330Band2Box0710_7.Valid model_relativeHlawka330Band2Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0710_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0710_8_valid : leaf_relativeHlawka330Band2Box0710_8.Valid model_relativeHlawka330Band2Box0710 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0710_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0710_9_valid : leaf_relativeHlawka330Band2Box0710_9.Valid model_relativeHlawka330Band2Box0710 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0710_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0710_10_valid : leaf_relativeHlawka330Band2Box0710_10.Valid model_relativeHlawka330Band2Box0710 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0710_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0710_11_valid : leaf_relativeHlawka330Band2Box0710_11.Valid model_relativeHlawka330Band2Box0710 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0710_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0710_12_valid : leaf_relativeHlawka330Band2Box0710_12.Valid model_relativeHlawka330Band2Box0710 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0710) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0710_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0710 : tree_relativeHlawka330Band2Box0710.Valid model_relativeHlawka330Band2Box0710 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0710_0_valid,leaf_relativeHlawka330Band2Box0710_1_valid⟩,leaf_relativeHlawka330Band2Box0710_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0710_3_valid,leaf_relativeHlawka330Band2Box0710_4_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0710_5_valid,leaf_relativeHlawka330Band2Box0710_6_valid⟩,leaf_relativeHlawka330Band2Box0710_7_valid⟩⟩,leaf_relativeHlawka330Band2Box0710_8_valid⟩,leaf_relativeHlawka330Band2Box0710_9_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0710_10_valid,leaf_relativeHlawka330Band2Box0710_11_valid⟩,leaf_relativeHlawka330Band2Box0710_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0710 (p : ℝ) (hpa : (551/160 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (117236753/93670000 : ℝ) (19891162113/9367000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0710.orders model_relativeHlawka330Band2Box0710.signs := by
    simpa only [model_relativeHlawka330Band2Box0710,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0710.orders model_relativeHlawka330Band2Box0710.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0710.orders model_relativeHlawka330Band2Box0710.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0710.caps j).Valid (551/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0710_0_valid
    · exact cap_relativeHlawka330Band2Box0710_1_valid
    · exact cap_relativeHlawka330Band2Box0710_2_valid
    · exact cap_relativeHlawka330Band2Box0710_3_valid
    · exact cap_relativeHlawka330Band2Box0710_4_valid
    · exact cap_relativeHlawka330Band2Box0710_5_valid
    · exact cap_relativeHlawka330Band2Box0710_6_valid
    · exact cap_relativeHlawka330Band2Box0710_7_valid
    · exact cap_relativeHlawka330Band2Box0710_8_valid
  have hExtra : model_relativeHlawka330Band2Box0710.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0710.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0710,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0710.signs i (model_relativeHlawka330Band2Box0710.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0710 p (551/160 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0710,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0710 valid_relativeHlawka330Band2Box0710
private def cap_relativeHlawka330Band2Box0711_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18027/10000000:ℚ),(978109/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0711_3_valid : cap_relativeHlawka330Band2Box0711_3.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0711_3) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0711 : ChartReplay 128 55 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 20611909114088695396893775382267338324320816325956649283283380405576295090547147788643132895512803166756481939424797888166775314196190372884526616304041663147139531741576980511791248910374174186674849280162824026364306666659373843889602522397533810352236113744861789724475099007624026273971965375934889709137493683106235302837989253049098090011330262647709617551338580995834834094015184883730469068499204813308338551775764913135099811526805980279761742546681309408844230161621766274749489082205483177000877854289029435499619606426185381235898097155192937352919061022932865101380049017555669979434162223332485295270284247984591061608261897696000500126471297998986867229266613804588118858339523490598246380692314803084880547108034339541084731659775913793127654059980630101705610180417689499983362803150480427796370924184866820790893946376081509569352712882590502515973594424379789286843780218826006181050590502324622541366256312523405377141584823177922184758948558713821530599001129672950578020122176125671239744194217995904703253271401352240691371254353321012695320144013965070190399322119184887029377229537660247810126238468069885204460283060554826985878913728893335330100836127297170006921256969627900920091590984474944082669980338576042385575219465871249801409993157146512423295558682657411334255057653488362593814854995788859063769560398139024952781391964777982034883165637196778397879013945392309375547762940344737532949 j.val
  caps := ![cap_relativeHlawka330Band2Box0710_1,cap_relativeHlawka330Band2Box0710_3,cap_relativeHlawka330Band2Box0710_4,cap_relativeHlawka330Band2Box0711_3,cap_relativeHlawka330Band2Box0710_5,cap_relativeHlawka330Band2Box0710_6,cap_relativeHlawka330Band2Box0710_8,cap_relativeHlawka330Band2Box0710_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0711_0 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3915258113413438207900624853592960385966858161955273734946242293086163963248208517242881741825559927293341543521838982536421551495774646877864168971002605412148067679850099137001943481192596677315806705220717105585607820305756611428018770004324608 (-21120083162955451258264761/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0711_1 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3910052790459045907665867786765376636362839783987055394083435903704042584550578442668294235396286756119110371639986827292445299563012994364737965438041430294890901815068647365244387352218760224638679471626891677693418358838697696453871687666675968 (-421840080247516232379/93670000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0711_2 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3915001681374017847192229523747552832374332370381450252928725365708307963942440574432579800067403683364288477234100024518774883543327073455679871887969684658756004238402265129673531778127223716713601725788512626772463521852766708292457768800661760 (-2111869981137234250990197/468350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0711_3 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3913963580923929780730126420815403810327683782165655845037010472537084380990943364090139375369240042715096501884621668635374026303249553847967533578875175454139946192841471028844094899682037503872862363313856167344645925209200973088596975714836610 (-5278274947613601955517127/1170875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0711_4 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3914428284226652887091434726824616150352726428228990650569573578131294307093968845016385940118974643089647456215982059510323938165516387060047382552084105143006243060264960255023355943871389957078768249518793325953241374252592926761524602617901315 (-10557803408697215346815337/2341750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0711_5 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3915087662294497930539036683648383035446150465760684250840340003866159568676569745395660670852500614541082683959848575254361564409840182520708325027864438955043961143795486039826207188049134864720120754494957228322739843068094626353578567110828160 (-4223832697640673642339087/936700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0711_6 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3913350748722458096926669042490954207163018099368315734490798796214138847320673792528339373384053130305401372981795042710727510098426875510748155078742116828166997674661764239890701235725592430548688528497362266039570310164937748696573782646390912 (-21109794216794929705564761/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0711_7 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3911425359554964078225425980652160690588542991539157403442538928322204640853736130385197202239231305722037750792010201616173080030157999307639714592487923604421242373090607219237821563679115219115344281667362319292236403009142985103074267085148288 (-10549703887837367407884663/2341750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0711_8 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3912614323831596102773076698679314376560589862102224912408555013721963056574937452552503945112868574991980275150405031926462798915189349589058643069543259483416469998315990222628890530693617142752176577106594352209599515276776938342399376222761223 (-10552910870957606322140337/2341750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0711 : ChartTree 55 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band2Box0711_0)
              (.leaf leaf_relativeHlawka330Band2Box0711_1))
            (.leaf leaf_relativeHlawka330Band2Box0711_2))
          (.leaf leaf_relativeHlawka330Band2Box0711_3))
        (.leaf leaf_relativeHlawka330Band2Box0711_4))
      (.split 2 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band2Box0711_5)
          (.leaf leaf_relativeHlawka330Band2Box0711_6))
        (.leaf leaf_relativeHlawka330Band2Box0711_7)))
    (.leaf leaf_relativeHlawka330Band2Box0711_8)

private theorem support_relativeHlawka330Band2Box0711 : ∀ j, ((model_relativeHlawka330Band2Box0711.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0711_0_valid : leaf_relativeHlawka330Band2Box0711_0.Valid model_relativeHlawka330Band2Box0711 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0711) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0711_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0711_1_valid : leaf_relativeHlawka330Band2Box0711_1.Valid model_relativeHlawka330Band2Box0711 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0711) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0711_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0711_2_valid : leaf_relativeHlawka330Band2Box0711_2.Valid model_relativeHlawka330Band2Box0711 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0711) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0711_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0711_3_valid : leaf_relativeHlawka330Band2Box0711_3.Valid model_relativeHlawka330Band2Box0711 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0711) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0711_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0711_4_valid : leaf_relativeHlawka330Band2Box0711_4.Valid model_relativeHlawka330Band2Box0711 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0711) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0711_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0711_5_valid : leaf_relativeHlawka330Band2Box0711_5.Valid model_relativeHlawka330Band2Box0711 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0711) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0711_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0711_6_valid : leaf_relativeHlawka330Band2Box0711_6.Valid model_relativeHlawka330Band2Box0711 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0711) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0711_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0711_7_valid : leaf_relativeHlawka330Band2Box0711_7.Valid model_relativeHlawka330Band2Box0711 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0711) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0711_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0711_8_valid : leaf_relativeHlawka330Band2Box0711_8.Valid model_relativeHlawka330Band2Box0711 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0711) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band2Box0711_8 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0711 : tree_relativeHlawka330Band2Box0711.Valid model_relativeHlawka330Band2Box0711 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0711_0_valid,leaf_relativeHlawka330Band2Box0711_1_valid⟩,leaf_relativeHlawka330Band2Box0711_2_valid⟩,leaf_relativeHlawka330Band2Box0711_3_valid⟩,leaf_relativeHlawka330Band2Box0711_4_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0711_5_valid,leaf_relativeHlawka330Band2Box0711_6_valid⟩,leaf_relativeHlawka330Band2Box0711_7_valid⟩⟩,leaf_relativeHlawka330Band2Box0711_8_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0711 (p : ℝ) (hpa : (551/160 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (117236753/93670000 : ℝ) (19891162113/9367000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0711.orders model_relativeHlawka330Band2Box0711.signs := by
    simpa only [model_relativeHlawka330Band2Box0711,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0711.orders model_relativeHlawka330Band2Box0711.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0711.orders model_relativeHlawka330Band2Box0711.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0711.caps j).Valid (551/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0710_1_valid
    · exact cap_relativeHlawka330Band2Box0710_3_valid
    · exact cap_relativeHlawka330Band2Box0710_4_valid
    · exact cap_relativeHlawka330Band2Box0711_3_valid
    · exact cap_relativeHlawka330Band2Box0710_5_valid
    · exact cap_relativeHlawka330Band2Box0710_6_valid
    · exact cap_relativeHlawka330Band2Box0710_8_valid
    · exact cap_relativeHlawka330Band2Box0710_7_valid
  have hExtra : model_relativeHlawka330Band2Box0711.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0711.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0711,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0711.signs i (model_relativeHlawka330Band2Box0711.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0711 p (551/160 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0711,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0711 valid_relativeHlawka330Band2Box0711
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (551/160 : ℝ)≤p) (hb : p≤(69/20 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (117236753/93670000 : ℝ) (19891162113/9367000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0710 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0711 p ha hb X h he ht

#print axioms solution
