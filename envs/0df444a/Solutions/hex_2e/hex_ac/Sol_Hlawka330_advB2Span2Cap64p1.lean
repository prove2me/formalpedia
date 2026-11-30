-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:23:59.220159+00:00
-- url     : https://prove2.me/submissions/5dfa9d88-b519-4328-a334-d2e7bfbf9de9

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
private def cap_Hlawka330_advB2Span2Cap64p1_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p1_0_0_valid : cap_Hlawka330_advB2Span2Cap64p1_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p1_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p1_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p1_0_1_valid : cap_Hlawka330_advB2Span2Cap64p1_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p1_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p1_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p1_0_2_valid : cap_Hlawka330_advB2Span2Cap64p1_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p1_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p1_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p1_0_3_valid : cap_Hlawka330_advB2Span2Cap64p1_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p1_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p1_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p1_0_4_valid : cap_Hlawka330_advB2Span2Cap64p1_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p1_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p1_0 : ChartReplay 128 74 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 27705180941941559083503148702432783603005497100994389534078827740548530583868374231698541505456932656253164428190918451588938773621195133620796265965667062558649113246656007531185654489068368439214404142529852485626102536532109856120307927974638031980090452327845693231569400165098425279686455802609060558280770387957273448511463962732617379881987979273650658734007320030514649183370139661657847775189304282322973290890559544631049328402462104406769285471436966648158389944367467436071070749173931576994481765556242834135464959361642668188411224030626095134826890420138926695410365908993261363078676076764727883535474046307035519811047543297859309559373484405883467447763152704316099915164887171490081939259578843911889928210886590283454041420499572282948250162001178720703183226982279097053052656991690023660317357885814379468728634481413685155776643940629405386555803416460533078524162267342318309469951984929377174694825134091397017547062052423834194708672429869149840893740083564921979427874647772733208440083872983482188910646028991711382523077361941192896085644033584156506881117606053499886437863654244764266105903729361727198381000532903452753434658473505264026266220168495818999283587469844452050276789002854300325163801694480399244567536863870231297836000604291541770673959512846380058497785945550131489815778180398831870656338779033438734512341037521059663282770648798045221959044097598661518184231276805533973336870185552942034811095179922886439602217628612963707661502195720352949811729968820310270325751392310137709913899888733245807346950299888472811922180530730102618158397772197131732080480254660444016954340813232328014145153456885774969197648099434590790543855963670230823672795282512985777175537323162792055487243711515505651902228692521966560176822437135293905995139226593785374334636706549588434171779052017850615494634986321052849836772355986404589692342269783453169403629595869600835597777555 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p1_0_0,cap_Hlawka330_advB2Span2Cap64p1_0_1,cap_Hlawka330_advB2Span2Cap64p1_0_2,cap_Hlawka330_advB2Span2Cap64p1_0_3,cap_Hlawka330_advB2Span2Cap64p1_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p1_0_0 : ReplayLeaf 74 5 := (decodeReplayLeaf 12 6813944883448368496314071011316717066472766780524766250702095410926987611938205034377128176395480219590563474466128573213974716504160985413078628330903767412322010847301125099375493376 (-1079931620896730911773/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_1 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 495826599416848610061124557343322891159303595286584049887769358952784851314209452739176568149050911973222546693548855033087474639632848829957905385875469129863854283164949571670913404909368308107872541890971312811553592575664022397911628902760704 (-2134778138275472163291/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_2 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 281404405363711356767427106511291287993327026665753152840094509898838034590206697109310793434892881729391265313508893091003422124186128403203990602941870313245324672506077253406846958474236323630457580094845352200003267329653499665448122946220290 (-137012250992791922841/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_3 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 446487616404145738600528219993864279712434301047572716598910276934373150110038650699795891300065317637136368685371787513277146789889130301523390750098543965176362579021419307291613963378957440054569438544049792087377532018794632960919932734210306 (-10645042621543359657/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_4 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 281593818648695058898094126347902645882876409155852378781789015268680014840994031973062497520539504765636843605321826516320228422127034818687340892928524854939230157236824547935307432306373981716740116845101443735601873464699705241575992796987648 (-2194389260882619545799/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_5 : ReplayLeaf 74 5 := (decodeReplayLeaf 11 157605712608472273546193917178447740298456973972414682495680363947392920755544259609854482629243621882891245586280100822861242038883446692814072758355911096169578037506 (-6690941400574633887/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_6 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 1852557728475645311894477296814033268750528141362710749825585553345753982882906631644308413166844845277801077750963412765373513065348885938510749522264498723767711678146591800258715468106302234615996672378548688077616148069980870082848702497505536 (-550249351454741398041/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_7 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 2470706942143652747235281699270720735519892064561146228402540963382888514849290658400395032330509474921378243512089729569349571943705568165883111682502180611889602892267734947061179066526124423494722323169273324673571688255305849946978469232111872 (-2182424297396198145891/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_8 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 2457650240569995388470008310081368611742328644576860210453654026803564569743277994781164739444536575606775747346450285724564831175651332432828756904964125075224732000640918144373535278615670527819968473127717335199099508842092013450319165526024448 (-21831437250766053/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_9 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 2324847252056170880151495042986497430877080700210637276331254257637932583942197718271389029423289449827982742383195585113094062903063648490779809960446864042970019931898761038744447144919777447019213108596063015860880399265532157966934533794201856 (-218356331723822703477/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_10 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 1613222660389357173687302211560051010719583321203407076153553563214030256507246992022933214714124851990399173666168059259413247752243082001624577276440099375136556327323647804953131962749611070876653203167451493940851016294817826395212720666771714 (-1101924759398649862353/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_11 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 734893305969143845274421591278038704191389428309025569675165739968591852196319247387245647811868033030059254385793370397490600892672703435250782097686148469198452034498553214267521955886233991802838704436482551505441156429153956265807938094596225 (-2138411333167154512947/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_12 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 702427863713501036433781501183855277697649452794670818696179305965435210459965380377758492314680486208991520397545562407305959912323903182489450687443413540459823340966985036311129080689324235240813321443727073377887180342442512732691844358824066 (-2139675719788016934447/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_13 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 1984249007911306307085850952639886748571838639224075856438379955054592240012154358065782539348310954208406617234635521327301834910658526977155198270357468584881229507459998552027388145098063265888897315037823154596847721872709351688012504338202883 (-34387898732698630251/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_14 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 2455635875084912219500421269740331650144857772869993184808332012641077953400438657054488141892893390547124369585154261891239037663471624122701936458903106827344664070445088648555643623461011742592053799696287747531852881839092585095166790806102275 (-1091168583739843386879/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_15 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 2451841748825672573062006683280506297937377906232874939581408308946747315105783877394510272551632003217184707256677548700196438743547759770230200402277811785543741643823297066751653971288928803283592309818057277005142856380589946279023011310764291 (-136460319456906000681/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_16 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 2318953638940103330925946516941281634886353733054976261243330180482698284292296591034673724454390803628848008242401441598607351957606824122326077191185781498308265933950837659504016534769348009186058273998331213296003918618561938648094109232902403 (-2729521242900441/625000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_17 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 1709978961958454176319598352964978513951895123388741209691887389136744734096028248461262384085787621217312154492247119246855843891761476215991761039819464670413599224628624999232889325166509982526078186608587160529662904269995981243880754291572995 (-2207065030032982152873/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_18 : ReplayLeaf 74 5 := (decodeReplayLeaf 13 33733561360899534311811840716749976066334051062071071300455405043684683236381505422816141499892044591745225736340760697788386171636901865474455830633530592247383404746358256814359950528342725171875969 (-2070308140953618068607/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_19 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 153021633198670448734864936026499216773295834254913100435347521145201920213949433367451389184651365629637837394243314198748330479589883684867687183398035539744186167835551730839406806312825701784336167848690292778282801803263686197002821298708739 (-10863501148184489877/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_20 : ReplayLeaf 74 5 := (decodeReplayLeaf 16 119226156486051031662102734495894296712725294561993530364973722655166977563403544235212143565278934244559355482050659883709056014757788661883483656080959373445654857589494311833655637665659029761151079113147342597757950310535237100388244727218306 (-1086526154833875720051/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_0_21 : ReplayLeaf 74 5 := (decodeReplayLeaf 12 7086165288005934610911247052763762919160461218419236364664270728675307399283611288299001255463980497704248571577016823005602672094553461309685328714145894148723146085059745593523896579 (-2187032234164304870217/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p1_0 : ChartTree 74 5 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_1))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_4)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_5))
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_6)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_7))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_8)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_9)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_10))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_11)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_12))
        (.split 1 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_13)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_14))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_15)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_16)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_17)))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_18)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_19))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_20)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_0_21))))

private theorem support_Hlawka330_advB2Span2Cap64p1_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p1_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_0.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p1_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_1.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p1_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_2.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p1_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_3.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p1_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_4.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p1_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_5.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p1_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_6.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p1_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_7.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p1_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_8.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p1_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_9.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p1_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_10.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p1_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_11.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p1_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_12.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p1_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_13.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p1_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_14.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p1_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_15.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p1_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_16_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_16.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p1_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_17_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_17.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p1_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_18_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_18.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p1_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_19_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_19.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p1_0_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_20_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_20.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p1_0_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_0_21_valid : leaf_Hlawka330_advB2Span2Cap64p1_0_21.Valid model_Hlawka330_advB2Span2Cap64p1_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p1_0_21 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p1_0 : tree_Hlawka330_advB2Span2Cap64p1_0.Valid model_Hlawka330_advB2Span2Cap64p1_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p1_0_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p1_0_2_valid,leaf_Hlawka330_advB2Span2Cap64p1_0_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_0_4_valid,leaf_Hlawka330_advB2Span2Cap64p1_0_5_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_0_6_valid,leaf_Hlawka330_advB2Span2Cap64p1_0_7_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p1_0_8_valid,leaf_Hlawka330_advB2Span2Cap64p1_0_9_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p1_0_10_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_0_11_valid,leaf_Hlawka330_advB2Span2Cap64p1_0_12_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_0_13_valid,leaf_Hlawka330_advB2Span2Cap64p1_0_14_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p1_0_15_valid,leaf_Hlawka330_advB2Span2Cap64p1_0_16_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p1_0_17_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_0_18_valid,leaf_Hlawka330_advB2Span2Cap64p1_0_19_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p1_0_20_valid,leaf_Hlawka330_advB2Span2Cap64p1_0_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p1_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p1_0.orders model_Hlawka330_advB2Span2Cap64p1_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p1_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p1_0.orders model_Hlawka330_advB2Span2Cap64p1_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p1_0.orders model_Hlawka330_advB2Span2Cap64p1_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p1_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p1_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p1_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p1_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p1_0.signs i (model_Hlawka330_advB2Span2Cap64p1_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p1_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p1_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p1_0 valid_Hlawka330_advB2Span2Cap64p1_0
private def cap_Hlawka330_advB2Span2Cap64p1_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p1_1_2_valid : cap_Hlawka330_advB2Span2Cap64p1_1_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p1_1_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p1_1 : ChartReplay 128 50 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 13239571985696057280922233659246228551747831407224048149269837823646558273920098200917300176948977817854634522766871862614822214558055293387522622635794662554593429188467809402162351555984605246542256328171251340393668804593782100921342686739499005487204069921879123653118583745858077123205218377565950090018133253007089076969344648635769785223352821595238110026222534833301850153741315160938773554267913049881251274635836482542644086698220087535646606883260345309332430821331121643264205383717364889940971045646144269482740721671111797816294620308116447876356532997976040235396701657138252440173447448797070893501930997162902619817243561699555862194253885676228532533101130093350384423255000871197994472571536696266681271913519897896612488223226351823702219123091748125872171301106454171143207639283551351058449496388219741068902923025347480468217346196749542799997482644008969059405360839110863733642047867716508849737635238167980092643551115519051378764109872739441269184155181723385150720896214647511540330549445447749078710279435200812010769869137297474228293181437276319259778447725090453912016988752474174436399871928509065231555554549052594238440377153118065189401920798771295141778579521737404185550121352498432841900856006004765724120024563379349823549750394602479374784731532957261115 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p1_0_0,cap_Hlawka330_advB2Span2Cap64p1_0_1,cap_Hlawka330_advB2Span2Cap64p1_1_2,cap_Hlawka330_advB2Span2Cap64p1_0_2,cap_Hlawka330_advB2Span2Cap64p1_0_3,cap_Hlawka330_advB2Span2Cap64p1_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p1_1_0 : ReplayLeaf 50 6 := (decodeReplayLeaf 12 6232052064611134933500180249256234805314486384351036641099980283388259881977278939342474412782988874070223320222572151718296369165753226312270555441322014013890816541944774515261636864 (-432730578801514403661/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_1 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 1257391154944059126994664424934737085906384981075842354743158770977968999891880139994948369943719574864870001690378585229043870825804529590997399620235576727172011595835411616864700549840782947578597534228455570546830330288249530708649408015310977 (-2128663561806004556259/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_2 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 86237301144358891304304306304025217520303872476377720964105048390563440760244107118101320903449563100694679518413125115494938597312737280814448466526223024745014263757405014775940479624580114412701868259387335132841663044380266233136396871336194 (-2203763604731508313413/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_3 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 277547115295878327687768255808791931062701307682500966760184254686661722491690253000504440059517479616039129815076449556857150624702611302313521348927336613132550696350966429875594253617092076836590449856568551023978711871440979065547827925803267 (-34262356559933559957/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_4 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 199286479229295331060358271157473114478745377049377676171727154194146189008424035837741062921275577211449166462264908047354027457882119797183679236007093882241792209091166735591097143410301421089598147514568639518918588765419207320585881784676611 (-2141158026263296682529/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_5 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 2433454412510761099320590864629780197291921040593129581554678588146407168185186521443176565458292243519155468166751419632453077764937269746266348651668561780326237854795269141085495458337002353494685014217294510323618901591543928696718273868660996 (-1097128826306242214157/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_6 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 1653108665019265560832211332185127924433245728673391147399847746954984570884585702863822939953960909913980859857104299459684727663662985697962053065965957317504293618818029331017697006132212214769036475111240621695028063037253814997630606479130884 (-434061021435811044213/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_7 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 288050123623331537587942956225172940103531700762083116079457869812234897382152241525527464007481162281768828431383602897989249687404123457738118734616705432152967087030628495933792908401702687754429572886253566121927980364530416985093022199017728 (-1096502460794188643619/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_8 : ReplayLeaf 50 6 := (decodeReplayLeaf 11 130073428736244544436915933873749848570464972199107588866461424791344444537032024797888112265686337158777484342411474325855987552551731479901585519740261641240672928003 (-1070972059046970393687/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_9 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 2757214096927407347298985121979382093634428971206094613140946891844007526379485301719399284659346655265376893981825649224450706263579724290786069547987213296441814766316988777006014877617460869326779522879290488174501947111575919517291615907111168 (-1098440206972485530493/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_10 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 1478864227274407393196498422758967865906099678752679046276871508729067222890662276576427158426540781654885844837049270042436966082987330867884523154497990795844588664765071026208946530451188305618125800138234637717451924602264758143604275614777603 (-4284656220458518281/976562500000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_11 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 34823211202598750362203670173530381634235481803551392769280577459205324007608357099676107282916964972397285837819081614520994583287665544139446491732224494869313010398743576589855979935356450732843348476586614112965556573603992627100786033213570 (-1070652174749157676329/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_12 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 1691868296148645212630467686259561791595493410695388893131937485785488517296149180500879257521284968770374867875669494793396959303177072851401973405684815768297958717828034918454063346355560642536570739402487395590517406603239981329434815063695489 (-10852133834057372877/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_13 : ReplayLeaf 50 6 := (decodeReplayLeaf 16 1376821414465810655323644029723866222486483192951471042766909441964730584962742381058832485320413341715510780391143754111193190987110552468354597657225173739132078897980769222556140050202574148445881785491891718989531188773916341741853693890199812 (-2194569215562747849/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_1_14 : ReplayLeaf 50 6 := (decodeReplayLeaf 12 6018272171360332834675712644870923687393680996060789701252054000620349516690257681677013230086360833876805605525177234357711502760593810642096143204670946051238796906609888434817794308 (-22049160586845996423/5000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p1_1 : ChartTree 50 6 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_4))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_6))))
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_7)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_8))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_9)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_10)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_11)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_12))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_13)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_1_14))))

private theorem support_Hlawka330_advB2Span2Cap64p1_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p1_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_0.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p1_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_1.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p1_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_2.Valid model_Hlawka330_advB2Span2Cap64p1_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p1_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_3.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p1_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_4.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p1_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_5_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_5.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p1_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_6_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_6.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p1_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_7_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_7.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p1_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_8_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_8.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p1_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_9_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_9.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p1_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_10_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_10.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p1_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_11_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_11.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p1_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_12_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_12.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p1_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_13_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_13.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p1_1_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_1_14_valid : leaf_Hlawka330_advB2Span2Cap64p1_1_14.Valid model_Hlawka330_advB2Span2Cap64p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p1_1_14 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p1_1 : tree_Hlawka330_advB2Span2Cap64p1_1.Valid model_Hlawka330_advB2Span2Cap64p1_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p1_1_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p1_1_2_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_1_3_valid,leaf_Hlawka330_advB2Span2Cap64p1_1_4_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p1_1_5_valid,leaf_Hlawka330_advB2Span2Cap64p1_1_6_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_1_7_valid,leaf_Hlawka330_advB2Span2Cap64p1_1_8_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p1_1_9_valid,leaf_Hlawka330_advB2Span2Cap64p1_1_10_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_1_11_valid,leaf_Hlawka330_advB2Span2Cap64p1_1_12_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p1_1_13_valid,leaf_Hlawka330_advB2Span2Cap64p1_1_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p1_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p1_1.orders model_Hlawka330_advB2Span2Cap64p1_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p1_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p1_1.orders model_Hlawka330_advB2Span2Cap64p1_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p1_1.orders model_Hlawka330_advB2Span2Cap64p1_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p1_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_1_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p1_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p1_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p1_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p1_1.signs i (model_Hlawka330_advB2Span2Cap64p1_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p1_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p1_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p1_1 valid_Hlawka330_advB2Span2Cap64p1_1
private def model_Hlawka330_advB2Span2Cap64p1_2 : ChartReplay 128 59 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1202781403660279158778185601171902663578539637111050767848046590718836620070931010664326818448875441963936524307278973242517323179276855142863933026249381325425883094426114555337750140610051821009638066200679137688448653037258573439166148781278084962862533029278264131152772368232932642833397412753558015901573420772932518106405809765771373383560654935244490523804079298345133007818374402265628190763257389883152966330836513863677534517803323883044105371885665130238625381414346515969717681546262293180143738341909944826228849452217428506676862833209786741172059355940749391693544388390671362834092886486244599649949987376895536843729061258403224772897500046571558332249243588565269082206402867229338786991625298518606120263412258426362590792356017636026260907713900572712497240847361281167978357946241502116159081855938533544617172948264499134704614597016244665404030319119106147257077916527705329067570922379970686054921700577800905344558595434672816026215272650443101285075331982897487463901477351086460640906135063507280647824008747813250547994854939091373282382119964092821345924174068456520412434135163744403759952632614479230220908689785055020964183885579185701916228298483442014829612107109208582571958836793005465611896524362195745589340232013519513178482045885225693387916551697560851566130751830904681678495889790094537025910014999021473311636157226540999041842926539964771682648731517478266153321811487737995909228814658683338299037163410223620632948139531703345903217067132119727852340318946390302541140186459498670 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p1_0_0,cap_Hlawka330_advB2Span2Cap64p1_0_1,cap_Hlawka330_advB2Span2Cap64p1_1_2,cap_Hlawka330_advB2Span2Cap64p1_0_2,cap_Hlawka330_advB2Span2Cap64p1_0_3,cap_Hlawka330_advB2Span2Cap64p1_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p1_2_0 : ReplayLeaf 59 6 := (decodeReplayLeaf 12 5991035972672060943024489699002645353277907663486726554019726793072008857662605923567364646621391616626365025173370786364331381792280888877588097834243699218031754213760921227125784832 (-2165328362798780678943/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_1 : ReplayLeaf 59 6 := (decodeReplayLeaf 16 1564056029921586558131161747753078479557600388539629312736490946840379550629409534067907207189203772754678437082986553416317031471768824038067653722123469940990558975795802234497948839024774703539158208481668694027409710778930156087795991827304577 (-2659412106678657333/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_2 : ReplayLeaf 59 6 := (decodeReplayLeaf 16 552773083630318734912825855040580875226107543494731740171886738555638918794915076704116141866396438325510225786246667030702673129456574385331799207616585319865916177510800829517760834974391245506693413811621260963722154510841173349031121106960642 (-44063076476664429/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_3 : ReplayLeaf 59 6 := (decodeReplayLeaf 16 765078990555888911769140866586250569505012682452158938300394154006968583124331860835088458307081828223767788195902306882642194609634536282718322568787970085070971210624885436076354906674624336751779098396026613566450950799462077241748916826759424 (-2196530799208248037539/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_4 : ReplayLeaf 59 6 := (decodeReplayLeaf 16 26311594966753129396827736943482628436070282727435510796508230721307887381022309316988222126363802762819043471125998062937433829441332821326932124678607232136574682923134337788280283508321853528228569671839445407821304666748040460305912663744642 (-1070600126163330571593/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_5 : ReplayLeaf 59 6 := (decodeReplayLeaf 16 2963163640954041210756867917635752680337810646474536213416068796726558070448000274833834623640538838836442532172603387525061213769008194965971465609239116715345846698065588172943281823560223545201673517926376649935386332540723828274817475613753600 (-5485259156831265609/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_6 : ReplayLeaf 59 6 := (decodeReplayLeaf 16 1591429531515126715663321372876581253006561635002580112367333032103268769363674915689044181973196870789027030816240933492283348372014596137172157153180846558667502104963155196537188636059670461563701407343332844155224588491755674831237402707689601 (-2171028006116356804329/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_7 : ReplayLeaf 59 6 := (decodeReplayLeaf 16 751176649308099747306838083103961755651310058333011253667048452074122070401033783596710818793394279878076508109874483282472103680356639353711723150101555558784553005230647868496308283738997788814142704520588059017634624629674336906596667085140227 (-2196516235366419981057/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_8 : ReplayLeaf 59 6 := (decodeReplayLeaf 11 98348846065921325429601323165250703806978683934297258170083864568294704515867812599113482094365740565903362201025945752244290806083894946254012398888884524509530882307 (-2141622048574206634551/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_9 : ReplayLeaf 59 6 := (decodeReplayLeaf 16 3150162844244018227373307768875764284520246225208621230017971242388252372688162285526511749059021995609120266885418326727396749564488409386127085177781192594727499851905286181558584895665943299351692909797464446663411668663781783722012025464226052 (-2745387081353999649/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_10 : ReplayLeaf 59 6 := (decodeReplayLeaf 16 1194116360376745372190582015829421140904709621851480337669220958806270484107259191727010266983138957713993668994471616068773694062206336305353547641642766301380639880550710971050970486744004613677679372656942272085332527389025987268928348664299780 (-2192174616648062680449/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_11 : ReplayLeaf 59 6 := (decodeReplayLeaf 15 435106063432780838211213936489958950631667143082814680087177991959295100066255259071893854259395476075477222246755136347666992086097965912468676886424756256205162491531830944391732384772668291713315407897111123192403705265598593 (-2141297049852455542383/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_12 : ReplayLeaf 59 6 := (decodeReplayLeaf 16 1015747964080601680259048045445491595534794936857555768112600846364114998512396915549519092618605033278329465665123950081761270907742171232307822740774437570978469225143813945256954517754162242398094205842523462627609936835692280641311175570256132 (-271729156527767856741/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_13 : ReplayLeaf 59 6 := (decodeReplayLeaf 16 1381192740724396895442195154417312389788270035980725750314699316630312831098678600704437788501577592342083691104602397874995861914052794714520680598097481971181777699624721685908779875116946860472634981428346310390714820622975168175220983292428547 (-1096217559791619613869/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p1_2_14 : ReplayLeaf 59 6 := (decodeReplayLeaf 12 3330451067786883766576760272686966945301777926438306510882968631095660945603584591667002160695066738519286908765785513326174750150147675601668076105076546787582983422752243972681695492 (-441324106970820507711/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p1_2 : ChartTree 59 6 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_2))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_4))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_6))))
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_7)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_8))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_9)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_10)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_11)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_12))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_13)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p1_2_14))))

private theorem support_Hlawka330_advB2Span2Cap64p1_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p1_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_0.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p1_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_1.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p1_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_2.Valid model_Hlawka330_advB2Span2Cap64p1_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p1_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_3.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p1_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_4_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_4.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p1_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_5_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_5.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p1_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_6_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_6.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p1_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_7_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_7.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p1_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_8_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_8.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p1_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_9_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_9.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p1_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_10_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_10.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p1_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_11_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_11.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p1_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_12_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_12.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p1_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_13_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_13.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p1_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p1_2_14_valid : leaf_Hlawka330_advB2Span2Cap64p1_2_14.Valid model_Hlawka330_advB2Span2Cap64p1_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p1_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p1_2_14 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p1_2 : tree_Hlawka330_advB2Span2Cap64p1_2.Valid model_Hlawka330_advB2Span2Cap64p1_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p1_2_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p1_2_2_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_2_3_valid,leaf_Hlawka330_advB2Span2Cap64p1_2_4_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p1_2_5_valid,leaf_Hlawka330_advB2Span2Cap64p1_2_6_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_2_7_valid,leaf_Hlawka330_advB2Span2Cap64p1_2_8_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p1_2_9_valid,leaf_Hlawka330_advB2Span2Cap64p1_2_10_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p1_2_11_valid,leaf_Hlawka330_advB2Span2Cap64p1_2_12_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p1_2_13_valid,leaf_Hlawka330_advB2Span2Cap64p1_2_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p1_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p1_2.orders model_Hlawka330_advB2Span2Cap64p1_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p1_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p1_2.orders model_Hlawka330_advB2Span2Cap64p1_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p1_2.orders model_Hlawka330_advB2Span2Cap64p1_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p1_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_1_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p1_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p1_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p1_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p1_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p1_2.signs i (model_Hlawka330_advB2Span2Cap64p1_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p1_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p1_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p1_2 valid_Hlawka330_advB2Span2Cap64p1_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![true,false,true]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p1_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p1_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p1_2 p ha hb X h

#print axioms solution
