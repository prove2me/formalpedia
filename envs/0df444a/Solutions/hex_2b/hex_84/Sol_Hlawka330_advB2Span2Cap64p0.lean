-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:22:50.863134+00:00
-- url     : https://prove2.me/submissions/4f417e6f-1230-4ec5-9ea5-a8cbcf9af113

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B2Span2N128 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLower330B2Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B2Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B2Span2N128 : supportGridAdverse375BLower330B2Span2N128.Valid (69/49:ℚ) (69/49:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

section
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

private def model_Hlawka330_advB2Span2Cap64p0_0 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2758922697784126878170831696293693981814831445371591 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p0_0_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 7 5471141125414913432855576575529258475052893517488614826418503968977548245215492159879959166670136018997248 (-204218355634842537/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p0_0 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p0_0_0

private theorem support_Hlawka330_advB2Span2Cap64p0_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p0_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p0_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p0_0_0.Valid model_Hlawka330_advB2Span2Cap64p0_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_0) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p0_0_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p0_0 : tree_Hlawka330_advB2Span2Cap64p0_0.Valid model_Hlawka330_advB2Span2Cap64p0_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p0_0_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p0_0.orders model_Hlawka330_advB2Span2Cap64p0_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p0_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p0_0.orders model_Hlawka330_advB2Span2Cap64p0_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p0_0.orders model_Hlawka330_advB2Span2Cap64p0_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p0_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p0_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p0_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p0_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p0_0.signs i (model_Hlawka330_advB2Span2Cap64p0_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p0_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p0_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p0_0 valid_Hlawka330_advB2Span2Cap64p0_0

private def model_Hlawka330_advB2Span2Cap64p0_1 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 246228428791871888675796519207362725473484222660584160996274629032100027319183 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p0_1_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 850323925511758656243906946692498203107246680706661486074890543958666993202742433072448712539018820858728659525524881584311564019812123849863067741185917509131953348608 (-1067706786163286807271/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p0_1 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p0_1_0

private theorem support_Hlawka330_advB2Span2Cap64p0_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p0_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p0_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p0_1_0.Valid model_Hlawka330_advB2Span2Cap64p0_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p0_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p0_1 : tree_Hlawka330_advB2Span2Cap64p0_1.Valid model_Hlawka330_advB2Span2Cap64p0_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p0_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p0_1.orders model_Hlawka330_advB2Span2Cap64p0_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p0_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p0_1.orders model_Hlawka330_advB2Span2Cap64p0_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p0_1.orders model_Hlawka330_advB2Span2Cap64p0_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p0_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p0_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p0_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p0_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p0_1.signs i (model_Hlawka330_advB2Span2Cap64p0_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p0_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p0_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p0_1 valid_Hlawka330_advB2Span2Cap64p0_1

private def model_Hlawka330_advB2Span2Cap64p0_2 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 13391170447347747853231399762586076807447044590652065962816823237831274406588024082196019304800950347419 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p0_2_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 11 437307232199881880067584641982707646518107829918685134852932448649823031598988009858530846188671015663085675494265557636942562890916092940418556584946478652368807518208 (-2169295397757278753781/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p0_2 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p0_2_0

private theorem support_Hlawka330_advB2Span2Cap64p0_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p0_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p0_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p0_2_0.Valid model_Hlawka330_advB2Span2Cap64p0_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p0_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p0_2 : tree_Hlawka330_advB2Span2Cap64p0_2.Valid model_Hlawka330_advB2Span2Cap64p0_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p0_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p0_2.orders model_Hlawka330_advB2Span2Cap64p0_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p0_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p0_2.orders model_Hlawka330_advB2Span2Cap64p0_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p0_2.orders model_Hlawka330_advB2Span2Cap64p0_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p0_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p0_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p0_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p0_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p0_2.signs i (model_Hlawka330_advB2Span2Cap64p0_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p0_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p0_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p0_2 valid_Hlawka330_advB2Span2Cap64p0_2

private def model_Hlawka330_advB2Span2Cap64p0_3 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 293621596125850612645253563584188603721917820397774469081105595603366486993027 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p0_3_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 12 1727058648291584500400892013208371283934571101205580029990355837868889613590231289262585428185058582910418434399985145943493218674885485051862740875291083700675216797787191216056733696 (-2169365465255038584069/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p0_3 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p0_3_0

private theorem support_Hlawka330_advB2Span2Cap64p0_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p0_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p0_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p0_3_0.Valid model_Hlawka330_advB2Span2Cap64p0_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p0_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p0_3 : tree_Hlawka330_advB2Span2Cap64p0_3.Valid model_Hlawka330_advB2Span2Cap64p0_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p0_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p0_3.orders model_Hlawka330_advB2Span2Cap64p0_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p0_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p0_3.orders model_Hlawka330_advB2Span2Cap64p0_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p0_3.orders model_Hlawka330_advB2Span2Cap64p0_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p0_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p0_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p0_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p0_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p0_3.signs i (model_Hlawka330_advB2Span2Cap64p0_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p0_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p0_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p0_3 valid_Hlawka330_advB2Span2Cap64p0_3
private def cap_Hlawka330_advB2Span2Cap64p0_4_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p0_4_0_valid : cap_Hlawka330_advB2Span2Cap64p0_4_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p0_4_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p0_4_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p0_4_1_valid : cap_Hlawka330_advB2Span2Cap64p0_4_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p0_4_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p0_4_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p0_4_2_valid : cap_Hlawka330_advB2Span2Cap64p0_4_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p0_4_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p0_4_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p0_4_3_valid : cap_Hlawka330_advB2Span2Cap64p0_4_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p0_4_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p0_4_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p0_4_4_valid : cap_Hlawka330_advB2Span2Cap64p0_4_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p0_4_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p0_4 : ChartReplay 128 25 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 89016202310641061236286755566402668910589508142809922053485130106133247756058889088715491988726934374400647926168183960448085046201046685310829786930167878883345164155432090217980057537603022455338544876299714807569809084646130170503529403466422506119362401032924224680969309383827933361229820710085295255558133829582476976685515474279636669294360234928893827561559522556715069565917913572586906806481440838745658425837011449171704810449391420328697181073278497909562253890121895601214024086976277195377701919187868593413391584009811353503389721778430037138160192362397629307129162107131985485333297560577754512068290617734758103697108200752230010 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p0_4_0,cap_Hlawka330_advB2Span2Cap64p0_4_1,cap_Hlawka330_advB2Span2Cap64p0_4_2,cap_Hlawka330_advB2Span2Cap64p0_4_3,cap_Hlawka330_advB2Span2Cap64p0_4_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p0_4_0 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 818610357408607352517174885457185524144263858692458886604067557722665908692789014467976204755300975820658783736821995238872490857017824494804594083898723804876766499432189071943477780270409319315827195349676435950810541565224951828926050753118337 (-220554474365269359/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_4_1 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 1138406923075230858107593673329483593634596001369950577465098061380727930252620139771626061997413942459149260286869096574393764203126063534010888824506217052254145908495879923532989932884077544605231497849261458775496295876597830521375169393168641 (-10945266087137418471/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_4_2 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 1116296542576811089828872229320848768783734519474615188873981694259008532576108202723405930950590339702386884620092585296652730190310069002579762762352196844399460192148828799421997305815611612731780303955915590218451047524210179253426425789108357 (-325172736318229761/78125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_4_3 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 1215381257482621124213325354061239002612291601348027295901381966449018221036312713806955186208782551346660394314131374882953176917557295179694627744843504882513188357305004163361521518205500814391038678734177124106622393015516152096070917930025219 (-2120534527559289369657/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_4_4 : ReplayLeaf 25 5 := (decodeReplayLeaf 13 13555862328242228315559723730615776944156248817698051819555928093967934887155273301592809920821521567893061464802134079622099725532131165314438051416644180766207742583919604290812632128905357219315972 (-16920509118855896127/3906250000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p0_4 : ChartTree 25 5 :=
  .split 1 true
    (.leaf leaf_Hlawka330_advB2Span2Cap64p0_4_0)
    (.split 0 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p0_4_1)
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p0_4_2)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_4_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_4_4))))

private theorem support_Hlawka330_advB2Span2Cap64p0_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p0_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p0_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p0_4_0.Valid model_Hlawka330_advB2Span2Cap64p0_4 ((tailRatioRanges (1:ℚ)).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_4) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p0_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_4_1_valid : leaf_Hlawka330_advB2Span2Cap64p0_4_1.Valid model_Hlawka330_advB2Span2Cap64p0_4 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p0_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_4_2_valid : leaf_Hlawka330_advB2Span2Cap64p0_4_2.Valid model_Hlawka330_advB2Span2Cap64p0_4 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p0_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_4_3_valid : leaf_Hlawka330_advB2Span2Cap64p0_4_3.Valid model_Hlawka330_advB2Span2Cap64p0_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p0_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_4_4_valid : leaf_Hlawka330_advB2Span2Cap64p0_4_4.Valid model_Hlawka330_advB2Span2Cap64p0_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p0_4_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p0_4 : tree_Hlawka330_advB2Span2Cap64p0_4.Valid model_Hlawka330_advB2Span2Cap64p0_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p0_4_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p0_4_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p0_4_2_valid,⟨leaf_Hlawka330_advB2Span2Cap64p0_4_3_valid,leaf_Hlawka330_advB2Span2Cap64p0_4_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p0_4.orders model_Hlawka330_advB2Span2Cap64p0_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p0_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p0_4.orders model_Hlawka330_advB2Span2Cap64p0_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p0_4.orders model_Hlawka330_advB2Span2Cap64p0_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p0_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p0_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p0_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p0_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p0_4.signs i (model_Hlawka330_advB2Span2Cap64p0_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p0_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p0_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p0_4 valid_Hlawka330_advB2Span2Cap64p0_4
private def model_Hlawka330_advB2Span2Cap64p0_5 : ChartReplay 128 20 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 24911043947511310164173408362176371310983262346687219569517397590460981278687376611812251262272179056994940452874178896533671517320805061629555689018959428882263205707376895951060676537085032847881488058875987983008850630268497319189401765037994876418018753849922494062877150518212438837570509635809414534086990547682489108082076687534891927787722586954317863811016920276703832947392727436856695028486250912611499550887696133221899143639727187628860565213825673882237914153895740107562466802224120276799060617030207344 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p0_4_1,cap_Hlawka330_advB2Span2Cap64p0_4_3,cap_Hlawka330_advB2Span2Cap64p0_4_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p0_5_0 : ReplayLeaf 20 3 := (decodeReplayLeaf 16 526665775464946614014824591440318299475643230453248715905872264495833409973048137761034306934998066333391716645783949745797717368926646360780748201670531612385040917045398075153422419050916485002176692845041574892652287597431643628011138989511168 (-1084032469183833222357/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_5_1 : ReplayLeaf 20 3 := (decodeReplayLeaf 16 955060515394834365272545319623078391083271518819504881307090270752080303050833816867893151646460180685147290469475334473749363150666442442372021307096851117326034959788552156427902943867271521327821097732294464267996304699327835468511512933097728 (-135420091577360630523/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_5_2 : ReplayLeaf 20 3 := (decodeReplayLeaf 16 1804622961580486009582141507160839153779300350716277358881016780204460670210273817219423151176101732961252856970586056335520278066622417400039705397617857510242225209687704090435755869017432487643882631696351383791203961644587673625309343946829953 (-215080539187576791/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_5_3 : ReplayLeaf 20 3 := (decodeReplayLeaf 16 1545315835827291166785587261117512249827760120593415647971665835133640951637822626977088192189858992127751565531048948826887936667963988970738596261342753606430077608013246575827395050806731304342970162876009825127669020719361602699114754174570625 (-2118986789615254513713/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_5_4 : ReplayLeaf 20 3 := (decodeReplayLeaf 13 49238888048348874794930254622176090647125695323894225407499688889183169342542475606521465314806421281284240975900740098018973752436552895517170156593556102464782433370965877886247988741401198522847490 (-108290320421955392637/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p0_5 : ChartTree 20 3 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p0_5_0)
    (.split 0 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p0_5_1)
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p0_5_2)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_5_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_5_4))))

private theorem support_Hlawka330_advB2Span2Cap64p0_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p0_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p0_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p0_5_0.Valid model_Hlawka330_advB2Span2Cap64p0_5 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_5) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p0_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_5_1_valid : leaf_Hlawka330_advB2Span2Cap64p0_5_1.Valid model_Hlawka330_advB2Span2Cap64p0_5 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_5) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p0_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_5_2_valid : leaf_Hlawka330_advB2Span2Cap64p0_5_2.Valid model_Hlawka330_advB2Span2Cap64p0_5 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p0_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_5_3_valid : leaf_Hlawka330_advB2Span2Cap64p0_5_3.Valid model_Hlawka330_advB2Span2Cap64p0_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p0_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_5_4_valid : leaf_Hlawka330_advB2Span2Cap64p0_5_4.Valid model_Hlawka330_advB2Span2Cap64p0_5 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p0_5_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p0_5 : tree_Hlawka330_advB2Span2Cap64p0_5.Valid model_Hlawka330_advB2Span2Cap64p0_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p0_5_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p0_5_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p0_5_2_valid,⟨leaf_Hlawka330_advB2Span2Cap64p0_5_3_valid,leaf_Hlawka330_advB2Span2Cap64p0_5_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p0_5.orders model_Hlawka330_advB2Span2Cap64p0_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p0_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p0_5.orders model_Hlawka330_advB2Span2Cap64p0_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p0_5.orders model_Hlawka330_advB2Span2Cap64p0_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p0_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p0_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p0_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p0_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p0_5.signs i (model_Hlawka330_advB2Span2Cap64p0_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p0_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p0_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p0_5 valid_Hlawka330_advB2Span2Cap64p0_5

private def model_Hlawka330_advB2Span2Cap64p0_6 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 31781676444029959320516558 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p0_6_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 16793263580376579746878777573842912624550465018496851745569504929003242782886655751478507078286542946568352431469637745417506380344567944235351311500273905740494139467995531114105991168 (-269123455487845734471/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p0_6 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p0_6_0

private theorem support_Hlawka330_advB2Span2Cap64p0_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p0_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p0_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p0_6_0.Valid model_Hlawka330_advB2Span2Cap64p0_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p0_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p0_6 : tree_Hlawka330_advB2Span2Cap64p0_6.Valid model_Hlawka330_advB2Span2Cap64p0_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p0_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p0_6.orders model_Hlawka330_advB2Span2Cap64p0_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p0_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p0_6.orders model_Hlawka330_advB2Span2Cap64p0_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p0_6.orders model_Hlawka330_advB2Span2Cap64p0_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p0_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p0_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p0_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p0_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p0_6.signs i (model_Hlawka330_advB2Span2Cap64p0_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p0_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p0_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p0_6 valid_Hlawka330_advB2Span2Cap64p0_6

private def model_Hlawka330_advB2Span2Cap64p0_7 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2842821890750435619863481922291979611691396048283290 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p0_7_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 11 248207776911434289440443747763247362526980800998340028664925618663046059669903249226112015970742723147387541165368669509315634629955394212518474092643485870244611956736 (-2205301614118477042653/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p0_7 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p0_7_0

private theorem support_Hlawka330_advB2Span2Cap64p0_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p0_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p0_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p0_7_0.Valid model_Hlawka330_advB2Span2Cap64p0_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p0_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p0_7 : tree_Hlawka330_advB2Span2Cap64p0_7.Valid model_Hlawka330_advB2Span2Cap64p0_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p0_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p0_7.orders model_Hlawka330_advB2Span2Cap64p0_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p0_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p0_7.orders model_Hlawka330_advB2Span2Cap64p0_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p0_7.orders model_Hlawka330_advB2Span2Cap64p0_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p0_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p0_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p0_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p0_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p0_7.signs i (model_Hlawka330_advB2Span2Cap64p0_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p0_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p0_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p0_7 valid_Hlawka330_advB2Span2Cap64p0_7

private def model_Hlawka330_advB2Span2Cap64p0_8 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 31060388019904603031822910 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p0_8_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 11200960511110240670204068802454079079835890566130190272701739732817901461852144709352149841794238826461276944487046540843866058682932506212354568577599779616543968959907492482031484928 (-435050420859004665609/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p0_8 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p0_8_0

private theorem support_Hlawka330_advB2Span2Cap64p0_8 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p0_8.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p0_8_0_valid : leaf_Hlawka330_advB2Span2Cap64p0_8_0.Valid model_Hlawka330_advB2Span2Cap64p0_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p0_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p0_8 : tree_Hlawka330_advB2Span2Cap64p0_8.Valid model_Hlawka330_advB2Span2Cap64p0_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p0_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_8 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p0_8.orders model_Hlawka330_advB2Span2Cap64p0_8.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p0_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p0_8.orders model_Hlawka330_advB2Span2Cap64p0_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p0_8.orders model_Hlawka330_advB2Span2Cap64p0_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p0_8.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p0_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p0_8.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p0_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p0_8.signs i (model_Hlawka330_advB2Span2Cap64p0_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p0_8 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p0_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p0_8 valid_Hlawka330_advB2Span2Cap64p0_8
private def cap_Hlawka330_advB2Span2Cap64p0_9_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p0_9_0_valid : cap_Hlawka330_advB2Span2Cap64p0_9_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p0_9_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p0_9_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p0_9_1_valid : cap_Hlawka330_advB2Span2Cap64p0_9_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p0_9_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p0_9_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p0_9_6_valid : cap_Hlawka330_advB2Span2Cap64p0_9_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p0_9_6) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p0_9 : ChartReplay 128 71 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 60353662780392764518553003771496546242804898494246804531129154213331328420885456676199843093684048964086704763751490756833219052803618819441738783050758183336802800466937067886825972395874437302697083244012471856153016513267622369411321604531073568328720304595245398884993003882031699897782945226326783751959664619522919154886792649235967590609453974610464517615830119199430787744149754823185129674648788614819141442423655927280925053458498628944704639690586201962523814278649698528455797075366100397744483421199849871058552227949738814159480651004803442457128556321278256580594196607624843519171188131512051534929908434062599076076009229630624215247922458977421380178722872363809156388035374029107143009640055886356586449872451460435052912932712327142089566804823875816748618460378665735744087435989561018486971568036980108468096127714158331175239529418169700526064174255175506947689284021770937197393769557928007305025154665963751479130196365510650533046342126209927825210651509079701914323842158943531349850882448564159138597122335014134492856184531730657674488961811388507257645865447045585798768073022090512232885871724205931212031946165313356287557091622920696392490317704548556037823974907915430389349833877035113436186196256190221474807286272883023246278417399868340042303073437501033277159496199170404711024064003154700358988030906519215755525329672266685292440047861621975205699802903615011368501716475763945886475868125688625120399980799449396060802376435820301777109985390847982196746098861645455647946336918243535235440925295683974677461955031969605881077116338675152828932351678220795851959040054882448522177250410687506916196275381503989294580631322589098455125025621152554199157481731075034385241259457863132572106646619415065025886821623914962915522546979764783639873219961689096753404679599844406983676293549726899005655 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p0_9_0,cap_Hlawka330_advB2Span2Cap64p0_9_1,cap_Hlawka330_advB2Span2Cap64p0_4_2,cap_Hlawka330_advB2Span2Cap64p0_4_1,cap_Hlawka330_advB2Span2Cap64p0_4_3,cap_Hlawka330_advB2Span2Cap64p0_4_4,cap_Hlawka330_advB2Span2Cap64p0_9_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p0_9_0 : ReplayLeaf 71 7 := (decodeReplayLeaf 12 7710443745839168131343537582572154812056881545288519335161032306580387423147498263142023252958041956638935156021504458607211115699679658223990214228119139125575327702252077887627133184 (-134502723388406687421/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_1 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 520938862709701572342021763284403311694373224492947423008948047758193888287016354470708910093046656132347100414608426818438080097093873514696629319624475856096045432454659956928938454023690902495251652290668385880618598644912758725893448406687873 (-2127273417673383055857/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_2 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 575145053460571964992921483345137254226654429517501292550588398513717588077523955182142488789901664845396366080204323519459554015990635395620728638770256744451034141611129031904712884831745551311269611094422518643525351978805706679869325819531523 (-2735605197613805679/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_3 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 230548709536842924247775189795614183544306370143430139538351947322604620000682058926550864426292537195453984376443733594354730371307606195802461582262304180537377498017096735574508159872586287396707565916031535314358143700972545503296095648153860 (-87785074810465098243/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_4 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 735923019307327868200078596586503435901847909976221941507992595249155011129043845792446622024455847443127314471615945576546129801861793158400472472385695215999429538009403643171329146327484670997451672313259184276361659267348136818421814802186500 (-2084175632781757466043/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_5 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 2927358487203986660309178547586512825278087746739156928492285230010918712465095826527407864691419139801611584966011612782624583525585934700100650117839128255317453609229800501814471063028923485799510003097243002158139472434537295689926214247973125 (-216918430545745761/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_6 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 1410450946178618650948110124929680052968121667768889325888007723573957281805352097027345063658715615660345216247951663244682393410380998496362270058133168107026830997273528116890447472273485124326204292671098028815016092250044966800286536330313989 (-5285800225571313/1250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_7 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 1775766061198011971733706427916324054963823899871970372300137217666416157184538430971242796507021935022327308589540571363725513307540033899054998922114071129278522004379909099766922345218609037673271003030598746546323690327918787454376930694332677 (-52871472764387577/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_8 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 1367423421155156971425327162186657145484315033754546218709261701662227927243362429980176334920819394051816966298671359786605255604815353139857984864399953961964252831493768795294574533385869588786378797765712872425097247321935893179353973638107397 (-2207683422576384279411/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_9 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 237757510359001814704567831690711020966547551343070962773616251488705975967761019435071778237353792408239186537573700047257151905888744746627522639602200266696333146645769827448045497592508437427748505838396450352115354437364609112507871609344128 (-2194565944626502262019/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_10 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 707523242570545395739652633005074339049994902483171305121076350703668105749978100611155566998129959263091148166894121343378327399210637304102327482273739994427318113706475086307730218668207786585855549011826233712436284104738368381877861544554626 (-521105410587928618977/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_11 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 2923206502154537917590265192861207996497356274805363526859591966614222499615137981771156667130937107841071139436710989760694953989068169353972855103060773018236665323472530969535322566081079195176410333799097175514844662765217187562059451355037952 (-216884940299727633/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_12 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 1746348370382960132797202853750519089983660447793428489417187349046086548264467400166076813677750601550793157804561340249378007371757978730880515646839257385223146372825793934366607350567043281428701412753331634071450779106983578786662365567840384 (-211387020782805441/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_13 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 1599833000891890094315910137317462616546150913473688397234446291899189465628995610508751973282226196777389644132595157134769725640121033236524487653884645114744558370878916741541647779197684944694285164957137310791888527873532959137735640664981634 (-10580390929932641349/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_14 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 1489218377389031825524146386443836730226086387996969217023422265349650830076973159222185724633082396131949632017380120909218885230127347557341833224994566330685390691109163087578689602155606527362798272603540340631678940133062712615071736801984771 (-13794902213778962601/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_15 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 1224612836948698622032962131085828430716130780550552936082362565907443272599386546095039501494801299080433514834323769594479403427851158297625637509169363800149261290773368097057493747574917018504359661777944292058353419504416843659895306469179652 (-219427441915505688801/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_16 : ReplayLeaf 71 7 := (decodeReplayLeaf 16 1136959781614776280350273166659102983036852185914145381498115338687052991432019532244766559283135295154425493978024377361680644613710150838892342054619406294512613888472094673889775799223803880042626056523692264274228022639332325257597500442214661 (-2171350273794715364307/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_9_17 : ReplayLeaf 71 7 := (decodeReplayLeaf 14 37074370208082822636560649577790138113016581210431319773238036261541944281733679332882788587654974763147429279829799544263790405329183682044254460337982488952321108077721897783946749774225464731040571551457763328261 (-10598598385797592653/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p0_9 : ChartTree 71 7 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_4))
        (.split 2 false
          (.split 1 true
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_5)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_6))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_7))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_8))))
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_9)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_10))
        (.split 2 false
          (.split 0 true
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_11)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_12))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_13))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_14)))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_15)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_16)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_9_17))))

private theorem support_Hlawka330_advB2Span2Cap64p0_9 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p0_9.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_0_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_0.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p0_9_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_1_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_1.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p0_9_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_2_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_2.Valid model_Hlawka330_advB2Span2Cap64p0_9 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p0_9_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_3_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_3.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p0_9_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_4_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_4.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p0_9_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_5_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_5.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p0_9_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_6_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_6.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p0_9_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_7_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_7.Valid model_Hlawka330_advB2Span2Cap64p0_9 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p0_9_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_8_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_8.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p0_9_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_9_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_9.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p0_9_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_10_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_10.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p0_9_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_11_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_11.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p0_9_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_12_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_12.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p0_9_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_13_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_13.Valid model_Hlawka330_advB2Span2Cap64p0_9 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p0_9_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_14_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_14.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p0_9_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_15_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_15.Valid model_Hlawka330_advB2Span2Cap64p0_9 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p0_9_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_16_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_16.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p0_9_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_9_17_valid : leaf_Hlawka330_advB2Span2Cap64p0_9_17.Valid model_Hlawka330_advB2Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p0_9_17 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p0_9 : tree_Hlawka330_advB2Span2Cap64p0_9.Valid model_Hlawka330_advB2Span2Cap64p0_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p0_9_0_valid,leaf_Hlawka330_advB2Span2Cap64p0_9_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p0_9_2_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p0_9_3_valid,leaf_Hlawka330_advB2Span2Cap64p0_9_4_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p0_9_5_valid,leaf_Hlawka330_advB2Span2Cap64p0_9_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p0_9_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p0_9_8_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p0_9_9_valid,leaf_Hlawka330_advB2Span2Cap64p0_9_10_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p0_9_11_valid,leaf_Hlawka330_advB2Span2Cap64p0_9_12_valid⟩,leaf_Hlawka330_advB2Span2Cap64p0_9_13_valid⟩,leaf_Hlawka330_advB2Span2Cap64p0_9_14_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p0_9_15_valid,⟨leaf_Hlawka330_advB2Span2Cap64p0_9_16_valid,leaf_Hlawka330_advB2Span2Cap64p0_9_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_9 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p0_9.orders model_Hlawka330_advB2Span2Cap64p0_9.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p0_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p0_9.orders model_Hlawka330_advB2Span2Cap64p0_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p0_9.orders model_Hlawka330_advB2Span2Cap64p0_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p0_9.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p0_9_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_9_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_9_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p0_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p0_9.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p0_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p0_9.signs i (model_Hlawka330_advB2Span2Cap64p0_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p0_9 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p0_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p0_9 valid_Hlawka330_advB2Span2Cap64p0_9
private def model_Hlawka330_advB2Span2Cap64p0_10 : ChartReplay 128 61 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 6933891601967394943636834285789084562927171810214896305305084288698545202136087430562647239645115489395747808980163888191129757607522103187198506461583975747538179199926778895605485854781491647990850689093808723143119397054452401968292660272078957933692672705484503287598588435349258772010718091295019854067269746639738489822577993219498413051569649376676907850313032015789326437025994662002562365664498003738358598398982044073027360600930557023763418413100130996660588976647875396428728899597539454797592971419646838060430075100964921889326430552445759598754929355112392018295363413236548387936126123426506041906611896683306655320133777432689805940593270795499148912952821786475789289216364026018834316395706316223493046549474058545134633847775985659736694912473070890894965416391197313241828923964305585422659752057612293454291458838823944608219064089485671793601066106490384711877016863426611540993515040171881864894069582789620825125407150523404136076996910461161758496567827435263125207070066076662967027019454992536966261202285620998144883004254971571379527073167239211368569125224300881516793398958577546278970093876173795160996837860471953416500552513214454639379633178583178905716234393422644117463290724468542491803301640546593271032804578720257035104215334630902695035710585884527515236491395126329623226905885129919240355019605475477225809835530794855505218829213495736111575288130007127219019255842674267614494089739344480306043507777654787163877663101828997676960452911330321748654060051402067862015841517898167124688428765334538135236872274263382352366290083093719 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p0_9_0,cap_Hlawka330_advB2Span2Cap64p0_4_2,cap_Hlawka330_advB2Span2Cap64p0_4_1,cap_Hlawka330_advB2Span2Cap64p0_4_3,cap_Hlawka330_advB2Span2Cap64p0_4_4,cap_Hlawka330_advB2Span2Cap64p0_9_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p0_10_0 : ReplayLeaf 61 6 := (decodeReplayLeaf 14 22627335038559682972230028533768993122185266023731384615828555382124866032854563168406804097735219930645438385509611298353465234058379040452770173361360369902367065785018065098063002610253765220576848492805425135872 (-2147398890739531807701/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_1 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 1188615170328825344890261125356329208386793821875677438817912375045940303324157391762258849261925381620283614369152867988824752034293842677529692860113124988420098909291068765482422669390064567908003467590441697602341168042179327982044921923186817 (-211967962565570921523/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_2 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 906844858391690142006771612861383089126566975687977980593595397060459803159148644396356003805870340934586035462800920358469037020762735268403335382034905383482107547712498305466462179135717860005598999896461188022672079813580666576545758760599810 (-136628578791961641/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_3 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 338437808187191842798899255509186128465691857499129623867458921062346770842039527494820259900064650688319439023906615401735358211315366666442199237518296637342644265543580566897020515150120823942019093181619921299845402126118174311906804837757187 (-2178452008955590845717/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_4 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 661167362514752774677993114166324556017743312482094179833481594026402520104211886219983772884106131667362022906458974189550502715529258295222645818785449444598314991296042896630457494628059884176286458234058514809323764223147163757495784530444547 (-2086852408698748341771/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_5 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 2914301108410113244101301078885554672756553446285900553594864747977110171617828214265762432296021831907397137048584529911889396957700437949765681772238344420932151904530965946654924501972339056592344612936080404664565902157112652656327978651156740 (-5472322107296889987/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_6 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 573033949672349566861254671147793465146226372252096672037773701710561393310420618305795976519192822396623325294121187740191986189973359386924432100190392722912082752291596021172362373851695061510461660960935597970492523066704462451492977888198916 (-2120139152549691829071/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_7 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 333465396893185475994396289794148041485039788296650878476000451510400602311691058448872282750802232679101666112937410620935426664653109685221736278727616878354455064121346461097805313953168688396069095445951191207687378673679026786063422009667840 (-2178428230140411268143/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_8 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 709355878615400663727779195798955397714836445679739124293906820813780134325245091164075282911891505701322704526582121160880933210643373145072567151157599749062904122587022929935338158805868729877536799170870325472849598558537875257612322781565058 (-417374214277293588633/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_9 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 2696864502988549854179548325501733454968807216506582423335700726276757166752941201857571912508815396048059662181028797877079035809130064764981765291928333401213337456185340141948140004397396795159603115907326379886002038411324708268384254314258560 (-109749142691999093679/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_10 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 451826403834921249490823746951227656774737606190201689875830262572831941142639527336177121921309101589979978992502131304217586859247148574427039503701700227215364053128427109613102492156437257207018574145069291620575089149368118869265448472039554 (-106006584086970960849/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_11 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 784459053566426998816749022998885576513304338889771358104703965070372711168669592863756661228728728445029887654408947327235620249988247194759278509049585434694964711277757167326568919095112390763941933265621581999385697512199312777493791427199237 (-2197312910494787141211/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_12 : ReplayLeaf 61 6 := (decodeReplayLeaf 16 1329854525493742676530511138364944887864494635104883961307434759270659738215509608575132431574491809889717456413410404201283465614976345374830192448270616872775842021416931270693709712586998448516306911812840751842593822239436715987448729855156354 (-43457381363858257059/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p0_10_13 : ReplayLeaf 61 6 := (decodeReplayLeaf 12 707396939844016849957010157394783482387139735003465250146244017704216833678677236332695179657388836552103317345558514601772149380224994754277233539584619940282569197235318141104881924 (-2123163800233745580747/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p0_10 : ChartTree 61 6 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_4))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_6))))
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_7)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_8))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_9)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_10)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_11)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_12)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p0_10_13))))

private theorem support_Hlawka330_advB2Span2Cap64p0_10 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p0_10.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_0_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_0.Valid model_Hlawka330_advB2Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p0_10_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_1_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_1.Valid model_Hlawka330_advB2Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p0_10_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_2_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_2.Valid model_Hlawka330_advB2Span2Cap64p0_10 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p0_10_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_3_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_3.Valid model_Hlawka330_advB2Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p0_10_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_4_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_4.Valid model_Hlawka330_advB2Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p0_10_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_5_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_5.Valid model_Hlawka330_advB2Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p0_10_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_6_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_6.Valid model_Hlawka330_advB2Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p0_10_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_7_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_7.Valid model_Hlawka330_advB2Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p0_10_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_8_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_8.Valid model_Hlawka330_advB2Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p0_10_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_9_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_9.Valid model_Hlawka330_advB2Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p0_10_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_10_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_10.Valid model_Hlawka330_advB2Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p0_10_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_11_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_11.Valid model_Hlawka330_advB2Span2Cap64p0_10 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p0_10_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_12_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_12.Valid model_Hlawka330_advB2Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p0_10_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p0_10_13_valid : leaf_Hlawka330_advB2Span2Cap64p0_10_13.Valid model_Hlawka330_advB2Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p0_10_13 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p0_10 : tree_Hlawka330_advB2Span2Cap64p0_10.Valid model_Hlawka330_advB2Span2Cap64p0_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p0_10_0_valid,leaf_Hlawka330_advB2Span2Cap64p0_10_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p0_10_2_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p0_10_3_valid,leaf_Hlawka330_advB2Span2Cap64p0_10_4_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p0_10_5_valid,leaf_Hlawka330_advB2Span2Cap64p0_10_6_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p0_10_7_valid,leaf_Hlawka330_advB2Span2Cap64p0_10_8_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p0_10_9_valid,leaf_Hlawka330_advB2Span2Cap64p0_10_10_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p0_10_11_valid,⟨leaf_Hlawka330_advB2Span2Cap64p0_10_12_valid,leaf_Hlawka330_advB2Span2Cap64p0_10_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_10 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p0_10.orders model_Hlawka330_advB2Span2Cap64p0_10.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p0_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p0_10.orders model_Hlawka330_advB2Span2Cap64p0_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p0_10.orders model_Hlawka330_advB2Span2Cap64p0_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p0_10.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p0_9_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_4_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p0_9_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p0_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p0_10.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p0_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p0_10.signs i (model_Hlawka330_advB2Span2Cap64p0_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p0_10 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p0_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p0_10 valid_Hlawka330_advB2Span2Cap64p0_10
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 11) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 11 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 11 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p0_10 p ha hb X h

#print axioms solution
