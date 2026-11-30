-- Prove2me | solution 1 for Hlawka330.b2r74
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:35:23.825214+00:00
-- url     : https://prove2.me/submissions/6d49e495-77fe-463f-9c5f-62e3b249abfe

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (441/128 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2228516829573/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (305445997103/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12228516829573/10000000000000 : ℝ) ^ (441/128 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12228516829573/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(441/128:ℚ)) ⟨12228516829573, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (859734175943/625000000000 : ℝ) ^ (441/128 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(859734175943/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(441/128:ℚ)) ⟨859734175943, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (441/128 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(4470163/3570000:ℚ),(1768115687/833000000:ℚ),(361943/500000:ℚ),(2228516829573/10000000000000:ℚ),(305445997103/2000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0740_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(44901/25000000:ℚ),(44901/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0740_0_valid : cap_relativeHlawka330Band2Box0740_0.Valid (441/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0740_0) (p:=(441/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7737003249/10000000000000:ℚ)⟩,⟨(7737003249/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7737003249/10000000000000:ℚ),(7737003249/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0740_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6597/20000000:ℚ),(44901/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0740_1_valid : cap_relativeHlawka330Band2Box0740_1.Valid (441/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0740_1) (p:=(441/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7737003249/10000000000000:ℚ)⟩,⟨(355140643/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(355140643/5000000000000:ℚ),(7737003249/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0740_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999633451959/2000000000000:ℚ),(326223/100000000:ℚ),(35919/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0740_2_valid : cap_relativeHlawka330Band2Box0740_2.Valid (441/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0740_2) (p:=(441/128:ℚ)) (caps:=![⟨(355140643/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(355140643/5000000000000:ℚ),(7737003249/10000000000000:ℚ)⟩,⟨(7737003249/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7737003249/10000000000000:ℚ),(7737003249/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0740_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999633451959/2000000000000:ℚ),(326223/100000000:ℚ),(32983/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0740_3_valid : cap_relativeHlawka330Band2Box0740_3.Valid (441/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0740_3) (p:=(441/128:ℚ)) (caps:=![⟨(355140643/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(355140643/5000000000000:ℚ),(355140643/5000000000000:ℚ)⟩,⟨(7737003249/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7737003249/10000000000000:ℚ),(355140643/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0740_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2499083680603/2500000000000:ℚ),(163103/50000000:ℚ),(163103/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0740_4_valid : cap_relativeHlawka330Band2Box0740_4.Valid (441/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0740_4) (p:=(441/128:ℚ)) (caps:=![⟨(355140643/5000000000000:ℚ),(355140643/5000000000000:ℚ)⟩,⟨(355140643/5000000000000:ℚ),(7737003249/10000000000000:ℚ)⟩,⟨(7737003249/10000000000000:ℚ),(355140643/5000000000000:ℚ)⟩,⟨(7737003249/10000000000000:ℚ),(7737003249/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0740_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990050604931/5000000000000:ℚ),(1771507/100000000:ℚ),(35901/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0740_5_valid : cap_relativeHlawka330Band2Box0740_5.Valid (441/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0740_5) (p:=(441/128:ℚ)) (caps:=![⟨(7737003249/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7737003249/10000000000000:ℚ),(7737003249/10000000000000:ℚ)⟩,⟨(3371127493/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3371127493/400000000000:ℚ),(7737003249/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0740_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000004931/5000000000000:ℚ),(195111/20000000:ℚ),(44901/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0740_6_valid : cap_relativeHlawka330Band2Box0740_6.Valid (441/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0740_6) (p:=(441/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7737003249/10000000000000:ℚ)⟩,⟨(3371127493/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3371127493/400000000000:ℚ),(7737003249/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0740_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9980101213927/10000000000000:ℚ),(487511/50000000:ℚ),(1771507/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0740_7_valid : cap_relativeHlawka330Band2Box0740_7.Valid (441/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0740_7) (p:=(441/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7737003249/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3371127493/400000000000:ℚ)⟩,⟨(3371127493/400000000000:ℚ),(7737003249/10000000000000:ℚ)⟩,⟨(3371127493/400000000000:ℚ),(3371127493/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0740_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004931/5000000000000:ℚ),(195111/20000000:ℚ),(195111/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0740_8_valid : cap_relativeHlawka330Band2Box0740_8.Valid (441/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0740_8) (p:=(441/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3371127493/400000000000:ℚ)⟩,⟨(3371127493/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3371127493/400000000000:ℚ),(3371127493/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0740 : ChartReplay 128 121 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 901790405264739019408894090238824844284509839336535009099401526880966963458029114224337238920167360485120942522116016559785990604160887761994795409718220958418439643160662481963716900972039041292022531498226873896871803593585830357137043286472960006152610866830032969525233326562352548657489814321662860351024149905187825537578728098644074023963594011648000182345229807837378833734848587359180426631263645379811940432387373285952565852898567823631107403738749649100666193887201479242827185014391032766360798071998142394031509262133950726875181200485386283879707666106713391975524601182798060647453811979192665041297914501126503763693278449719531402444788097951384619285563678376328510896143829887876626279641101765574140898958372432503447636390324385326078656204005262619922192912654314539678600354772195660593426906093216180294199553498453574050141700901179608304077759375137049149661644929518987693884050267566807019978074736758424435979032495702046673482293758163444603633394160525338555681046913319668503913525200560277619026296356401988531047603829288119347126881659480970348886261003057534685711268651510059361102860026557365346974390639513516515530229815839594364493531436681830042189246768602582171796785387684060358506493598719051801923463510375303368333508858518400993330320715719039201060312819027577928070862096977547422141261059624306469071047935479651154442627251409191693847917779123427811754810687951934458245384541103558216192434112756706710880192588069983797199356704954180620851014135134575235148572171628885618538022945579789629382174341851771354193927902354150618054768942150811077843951357788116417825781468385695343407575872208539882990264645258749498822702984437130969215435391944975275265084653651407197241160963368720796602437826212154925000355243973753518204924339164977977730234293143989906021646224140742708153974266174069761860878673549005835774480673868386587376102997016829408095885014232813679975360541458816607185161139401348820131066507461286027434550879521682439300821434560905131632769855513704537570652296068180756840572738948121523537820864411750129931313964645686025539858326352947114034937292112026142342749288881036044476850972625442331073109145071513264304672113648106992721896888169850069045933361105189749555868871119397409182777743754804727171980723407705389544821538277709894974310330164597436092476547579164628569118989991077413941308368853666143002921786021778857057025351929373820496085150940124942290249898534735059181132490902789866252919536079824954203461001783229070762141466532297195763451880464693145836634258322626236019890790136916086281084476087209216206756235859587830842310908444083440524493653216776825763294218580835164353770438666478588914157771690802378379234801802292053901562396318208380955598700966555462925848377060544540275365215893405638917975146183236710616665833432451169050363565700216031906266855417578605607298730504117907111959064722368382727497152274131854593215724033002743071414776991062527097994609552617484637935332985726839567022283876960556675565133470873861183329059282054372354859877596010774671744181187293417096138381914702335767151918362552632 j.val
  caps := ![cap_relativeHlawka330Band2Box0740_0,cap_relativeHlawka330Band2Box0740_1,cap_relativeHlawka330Band2Box0740_2,cap_relativeHlawka330Band2Box0740_3,cap_relativeHlawka330Band2Box0740_4,cap_relativeHlawka330Band2Box0740_5,cap_relativeHlawka330Band2Box0740_6,cap_relativeHlawka330Band2Box0740_7,cap_relativeHlawka330Band2Box0740_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0740_0 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3917664563356560580937724504305869574850490210923280607069282216074446349960519894858069023377328095684596441891088799039423887374338295775647180972688685278471181534695311303284888801975110527402915645967689910892841531610977243216089725154337024 (-5369562658153622654601/1190000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_1 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3917373436804543738777568607524868131428850910252146542966717452384354021189436182240979961679002422547492557452560783129452894921769043870881122432964035548626264120694340683950133893932694774962493061197795248631819804539922498745538894320345344 (-1342290908404777548849/297500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_2 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3917929434601748045482763955846875685006890851824708868263449111740070090967206716549600029245885715324897270120780104891024070783829946331352664116395607334775034967311907326871060889948932574121507590972117770123232533976027542134776252991656065 (-1342481394320845821849/297500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_3 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3917905341190223137547623787055686933939401310748703087663746995232397692561418544617407195853115185914207375752299388028902432876569506691848356350695334909763277111858048343991237235954115298230641028251676484496228403500676253502144436947615875 (-536989255316395119159/119000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_4 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3918108481208043274584926619210860692289661016674846706874534895081654280964522009630953092252408632831886936409554766437483250717620918532957362805962191296027824353606907107985595384545098897684838361237567624953818733985187870633704023480049924 (-2685085595890669558101/595000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_5 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3918115982724280204051531249398906839680222422635301901737196227522540722799875923201964974668336080252192214696952967721892866734295596600980552813001486867308899846305020320930252024095547738473318152021648556591265871780640259763206713557885188 (-5370181323678542434407/1190000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_6 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3918219962074343118306285957154276012093237834259630014639071582785491172689580285224391019918778220709622125475417487235452048007336189129901979395776530879446794008780242330478099835337191531759801321208071633735695396786437836744139002009592064 (-335645247718167176829/74375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_7 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3918187794114090617095130691464268767213837776181174929699642843395083003730547915347110067081603269505440954282213237187574880972791541784845300938406284114624378714194393730989636469257240905238263836759620387870334049773608804934196008327028992 (-2685139879075651780101/595000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_8 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3918083554294714684456179372046705139859745148768080572315790568613973899407518405694628087300908670244729417753111569463350796294749576551348365283822730837447095878144916043861231305816617444506605887413106533077233128546022070689276739349881088 (-2685068463806272865031/595000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_9 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3917132945487127435011552570289758093841047716133655482720384518912185682692819197480217891216376422228971783949004218054862441018806772815152368635057237388589117021164780048852384630082506227510919869565555872485284218620774144124481781247873152 (-335552121338420794329/74375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_10 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3916796419133717188435238553803827341924689747417089391015121927600866278717098322792789619389589408569983609340959643694141180187844236970595008561305507834563657188045268121038840106842372874380920258683817132917237967893784656139448048359669888 (-214734911896962253491/47600000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_11 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3918193550485925372496584027203161877367509778830142816790589817900548041923578764098557015677124245402884916510322285036136675071595068238041699445142327157743006149099477612752775589155392518178042829834508452312429589622315721535537017045282944 (-2685143833681697439531/595000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_12 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3917871037381597562588123944582939592553863857578927259512527850932346216906886225557216933795168687126553607540869924454085777794790784309478100883936023193304699191664110206457833867630313514232003717712492557307327112960633813963168294523523202 (-5369845572458215953/1190000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_13 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3917737312435901100800570819890102814787161902772451814910167850840473702671591451032409653306224933658205995995375532033947389664327996188346862840403487742333045338621299202617412787413325696634263680330077039511387107640845013740188203807940738 (-5369662247004610554189/1190000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_14 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3916252142455633781255749875088009308262833883468020380069178397339678268944045006277820514643636654714019513939589789878954354836401825674694316392345494404016028391208928116309220242177909118140275240506926007354503806230900161986588552237654280 (-1073525347149395851413/238000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0740_15 : ReplayLeaf 121 9 := (decodeReplayLeaf 16 3918175760431793804859824872957573816806774479224166880897542233237702890424725442185442851511470018674093858188140440896621617871212181024500313038269487439306742067212365225203435299081460577007105525023951973331845161105850502177760208647594248 (-5370263201650270558251/1190000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0740 : ChartTree 121 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band2Box0740_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band2Box0740_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band2Box0740_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band2Box0740_3)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka330Band2Box0740_4)
                        (.leaf leaf_relativeHlawka330Band2Box0740_5))))))
              (.leaf leaf_relativeHlawka330Band2Box0740_6))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0740_7)
              (.leaf leaf_relativeHlawka330Band2Box0740_8)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0740_9)
              (.leaf leaf_relativeHlawka330Band2Box0740_10))
            (.leaf leaf_relativeHlawka330Band2Box0740_11)))
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band2Box0740_12)
          (.leaf leaf_relativeHlawka330Band2Box0740_13)))
      (.leaf leaf_relativeHlawka330Band2Box0740_14))
    (.leaf leaf_relativeHlawka330Band2Box0740_15)

private def supportIndex_relativeHlawka330Band2Box0740 {n : ℕ} (start : ℕ) (h : start+n≤121)
    (j : Fin n) : Fin 121 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0740_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0740.support (supportIndex_relativeHlawka330Band2Box0740 0 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0740_through121 : ∀ j : Fin 57, ((model_relativeHlawka330Band2Box0740.support (supportIndex_relativeHlawka330Band2Box0740 64 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0740 : ∀ j, ((model_relativeHlawka330Band2Box0740.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0740 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0740_through64 a
    rwa [hEq] at hValid
  by_cases ht121 : j.val<121
  · let a : Fin 57 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0740 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0740_through121 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0740_0_valid : leaf_relativeHlawka330Band2Box0740_0.Valid model_relativeHlawka330Band2Box0740 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0740_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_1_valid : leaf_relativeHlawka330Band2Box0740_1.Valid model_relativeHlawka330Band2Box0740 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0740_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_2_valid : leaf_relativeHlawka330Band2Box0740_2.Valid model_relativeHlawka330Band2Box0740 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0740_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_3_valid : leaf_relativeHlawka330Band2Box0740_3.Valid model_relativeHlawka330Band2Box0740 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0740_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_4_valid : leaf_relativeHlawka330Band2Box0740_4.Valid model_relativeHlawka330Band2Box0740 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0740_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_5_valid : leaf_relativeHlawka330Band2Box0740_5.Valid model_relativeHlawka330Band2Box0740 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0740_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_6_valid : leaf_relativeHlawka330Band2Box0740_6.Valid model_relativeHlawka330Band2Box0740 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0740_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_7_valid : leaf_relativeHlawka330Band2Box0740_7.Valid model_relativeHlawka330Band2Box0740 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0740_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_8_valid : leaf_relativeHlawka330Band2Box0740_8.Valid model_relativeHlawka330Band2Box0740 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0740_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_9_valid : leaf_relativeHlawka330Band2Box0740_9.Valid model_relativeHlawka330Band2Box0740 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0740_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_10_valid : leaf_relativeHlawka330Band2Box0740_10.Valid model_relativeHlawka330Band2Box0740 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0740_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_11_valid : leaf_relativeHlawka330Band2Box0740_11.Valid model_relativeHlawka330Band2Box0740 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0740_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_12_valid : leaf_relativeHlawka330Band2Box0740_12.Valid model_relativeHlawka330Band2Box0740 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0740_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_13_valid : leaf_relativeHlawka330Band2Box0740_13.Valid model_relativeHlawka330Band2Box0740 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0740_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_14_valid : leaf_relativeHlawka330Band2Box0740_14.Valid model_relativeHlawka330Band2Box0740 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0740_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0740_15_valid : leaf_relativeHlawka330Band2Box0740_15.Valid model_relativeHlawka330Band2Box0740 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0740) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band2Box0740_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0740 : tree_relativeHlawka330Band2Box0740.Valid model_relativeHlawka330Band2Box0740 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0740_0_valid,⟨leaf_relativeHlawka330Band2Box0740_1_valid,⟨leaf_relativeHlawka330Band2Box0740_2_valid,⟨leaf_relativeHlawka330Band2Box0740_3_valid,⟨leaf_relativeHlawka330Band2Box0740_4_valid,leaf_relativeHlawka330Band2Box0740_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0740_6_valid⟩,⟨leaf_relativeHlawka330Band2Box0740_7_valid,leaf_relativeHlawka330Band2Box0740_8_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0740_9_valid,leaf_relativeHlawka330Band2Box0740_10_valid⟩,leaf_relativeHlawka330Band2Box0740_11_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0740_12_valid,leaf_relativeHlawka330Band2Box0740_13_valid⟩⟩,leaf_relativeHlawka330Band2Box0740_14_valid⟩,leaf_relativeHlawka330Band2Box0740_15_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0740 (p : ℝ) (hpa : (441/128 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (4470163/3570000 : ℝ) (1768115687/833000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0740.orders model_relativeHlawka330Band2Box0740.signs := by
    simpa only [model_relativeHlawka330Band2Box0740,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0740.orders model_relativeHlawka330Band2Box0740.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0740.orders model_relativeHlawka330Band2Box0740.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0740.caps j).Valid (441/128 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0740_0_valid
    · exact cap_relativeHlawka330Band2Box0740_1_valid
    · exact cap_relativeHlawka330Band2Box0740_2_valid
    · exact cap_relativeHlawka330Band2Box0740_3_valid
    · exact cap_relativeHlawka330Band2Box0740_4_valid
    · exact cap_relativeHlawka330Band2Box0740_5_valid
    · exact cap_relativeHlawka330Band2Box0740_6_valid
    · exact cap_relativeHlawka330Band2Box0740_7_valid
    · exact cap_relativeHlawka330Band2Box0740_8_valid
  have hExtra : model_relativeHlawka330Band2Box0740.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0740.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0740,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0740.signs i (model_relativeHlawka330Band2Box0740.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0740 p (441/128 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0740,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0740 valid_relativeHlawka330Band2Box0740
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (441/128 : ℝ)≤p) (hb : p≤(69/20 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (4470163/3570000 : ℝ) (1768115687/833000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0740 p ha hb X h he ht

#print axioms solution
