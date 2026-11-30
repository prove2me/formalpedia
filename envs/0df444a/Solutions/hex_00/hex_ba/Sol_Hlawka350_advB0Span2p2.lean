-- Prove2me | solution 1 for Hlawka350.advB0Span2p2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:44:51.138082+00:00
-- url     : https://prove2.me/submissions/b5b8f1d0-e64b-48fe-806e-1b2afeeceae6

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10218188848498, 10218188848501), (10437698091100, 10437698091103), (10658515530170, 10658515530173),
  (10880629261682, 10880629261685), (11104027663924, 11104027663927), (11328699386796, 11328699386799), (11554633341661, 11554633341664),
  (11781818691713, 11781818691716), (12010244842831, 12010244842834), (12239901434882, 12239901434885), (12470778333457, 12470778333460),
  (12702865621994, 12702865621997), (12936153594288, 12936153594291), (13170632747346, 13170632747349), (13406293774572, 13406293774575),
  (13643127559271, 13643127559274), (13881125168442, 13881125168445), (14120277846845, 14120277846848), (14360577011341, 14360577011344),
  (14602014245461, 14602014245464), (14844581294229, 14844581294232), (15088270059188, 15088270059191), (15333072593648, 15333072593651),
  (15578981098122, 15578981098125), (15825987915954, 15825987915957), (16074085529126, 16074085529129), (16323266554233, 16323266554236),
  (16573523738611, 16573523738614), (16824849956627, 16824849956630), (17077238206111, 17077238206114), (17330681604917, 17330681604920),
  (17585173387627, 17585173387630), (17840706902370, 17840706902373), (18097275607764, 18097275607767), (18354873069972, 18354873069975),
  (18613492959856, 18613492959859), (18873129050251, 18873129050254), (19133775213319, 19133775213322), (19395425418007, 19395425418010),
  (19658073727593, 19658073727596), (19921714297314, 19921714297317), (20186341372078, 20186341372081), (20451949284254, 20451949284257),
  (20718532451538, 20718532451541), (20986085374885, 20986085374888), (21254602636517, 21254602636520), (21524078897990, 21524078897993),
  (21794508898328, 21794508898331), (22065887452216, 22065887452219), (22338209448252, 22338209448255), (22611469847250, 22611469847253),
  (22885663680601, 22885663680604), (23160786048686, 23160786048689), (23436832119331, 23436832119334), (23713797126317, 23713797126320),
  (23991676367932, 23991676367935), (24270465205566, 24270465205569), (24550159062348, 24550159062351), (24830753421827, 24830753421830),
  (25112243826685, 25112243826688), (25394625877494, 25394625877497), (25677895231506, 25677895231509), (25962047601475, 25962047601478),
  (26247078754522, 26247078754525)
]

def supportGridAdverse375BLowerB0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB0Span2N64 : supportGridAdverse375BLowerB0Span2N64.Valid (71/51:ℚ) (71/51:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩
private def cap_adv350B0Span2_2_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_2_0_valid : cap_adv350B0Span2_2_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_2_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_2_1_valid : cap_adv350B0Span2_2_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_2_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_2_2_valid : cap_adv350B0Span2_2_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_2_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_2_3_valid : cap_adv350B0Span2_2_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_2_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_2_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_2_4_valid : cap_adv350B0Span2_2_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_2_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_2_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_2_5_valid : cap_adv350B0Span2_2_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_2_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_2_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_2_6_valid : cap_adv350B0Span2_2_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_2_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_2_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_2_7_valid : cap_adv350B0Span2_2_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_2_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_2 : ChartReplay 64 120 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 18506840635460091123165189544906726822181059184830072621257303641208566294886429237755610731913785893707901954063067495956462345000359095115584397357906571144846580033067505140640176778877803990201466323797630949404249838512613495232167872345778946328984046560002594465041409198458134914319255602936213822633261389504122176444307588161182379787327133664628776581143710511547081659792025871424038492844974841490704141075191338213918894788263849634479461777178298259518674331272132613399298998089833095389140854794684783212318852209813079533519469113098966444477055625240772322301208486949886072664643063376029323217673496737913196888689661385328178098418352994423695484506024609359707818023196434318846089079069305017123085087418001248266112167377322097050135872320593750519060005660693135254384195338132236222877881661404050708158157790963667306529445628088582514515994534275449861281882105604140491003088568917887210000256844038516244297842778195755430914697152767303522435738746124323497789277085173970029297645483444481922141515569123606595283650169046748815877456720178851589105735494621048049207191991211170419753961135946027470309975492668693086610517238149685802876648142659291755434329316246702186207405036664663059535711922047857837581052308507281943870205302152667321327080482499968070654111995697325909477830097719546703589817863360574639679453815808621141780159969133469796731633205682944125114608365750175926613560905881245597630268669091000244460163940244460481883771623123910751705566497787104470611466692785640927552278179816096912558809558442641468789420828605679040699335880007534845366418181028267447210392394532199694408811904714838012636876577882047175318898251970058303819409490316294964194090103112277600417309192121676231267494753137531239759743983200315364805599172525179500440920696851064488971835828038957143254917930624353656015610387431212565203033261854350123394055019072074751809678425789386914595427630014947029705263443177311443554207293903833091734023728011248908480929288278877543739527718358824601462606069166948158232788457344815779445972099672019492550281909016724429481958883654362557438727599918285411700664436191286697337617687296166523124375731757933437416934885728325496725807318481431827139125959884145120069076010714437206367638831016626828062624775745147737073860671357765092696981438174760383775706128547034607876557208645000338424258231461083143850473217345121246577949250606906843509367182062897778249916768735775778513667983863245953326224440478986533861134242530404750342523775000275385867630086694051074398154885769525416217607095302914005508820359451017920037719974454260991497304629002961000216223511788777991707019704744965695332848205583656118693618678399992638845982385476000520015351795776950595429166428775007174786709684973536134995966949943866586994118649991113935900689957983722867856682780806281331163963210681765179074739436073983053547648057415106910121926686238590460284345754262496903637796435149713179261419444531906597143803862511077224136871116953312912104478773167987395820463189043759181431547969957020249640918415296826993006098731447 j.val
  caps := ![cap_adv350B0Span2_2_0,cap_adv350B0Span2_2_1,cap_adv350B0Span2_2_2,cap_adv350B0Span2_2_3,cap_adv350B0Span2_2_4,cap_adv350B0Span2_2_5,cap_adv350B0Span2_2_6,cap_adv350B0Span2_2_7]
  extra := asRow 0 0

private def leaf_adv350B0Span2_2_0 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 374343971937132119711898447558787140065149331307683443196966642352793760693780176495467534870072748039588721402318780377590662869862114545523363340138657277618755539546451822517896284858278755450208005994210512670720418709598984047846455538082048 (-1159837237255828524261/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_1 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 368289831582979303867695240903825984158141342997385363736018927822782036210788226877759393802448011705788427301136004071574639799600237632823982523522480278703376884913600933399416685038575485455026093560512578445131220125108823559307582587617409 (-1141679141684913537573/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_2 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 449637471815740130801606018539083082829937852783694091827803780516992512635974151587130843750010958479491411062524205981278228728945068729383427631499365237734589225631806075945164927156868541679872631582048239950373818088009030247233732199055616 (-231660119134476108549/50000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_3 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 455548874985939454357059897471457402080148003693650267401625882351493673537873925913739405904483744185384298779068735031829177731238886657374524628555837852512074096603998195254564790807976622610228913300307145817702871676743393381437572222386305 (-1141766225503002094131/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_4 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1340370062395188523946350991655648027682960856167260419475303427199897454492903061192014535155431197451850804621179952377453400529925492219344813585512488672586870080610306120287588597994834956578361317322361620046799873760618003100103853264322690 (-1159361358396984141231/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_5 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1973803875865376478119805876556623360811325996512345338327280930944638442722298911133765499537727860853701288622454151296761022836872454324724573856278950319004435749524939758765414496183787227913308799440226719841349936173562966001679430232289409 (-70222244837072080911/15625000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_6 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1252251079552769234792974671902454720735012792795470135531958845641667093680791659439841358546979057828838920605073330740220103276846897687135992302892642202588960933239024163854815434899370653273800262332836594730961637215768234113371810889379970 (-1140614836748474852853/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_7 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1678587460730476091442513036441724926579656785719808522608147133899710779411529116636078211226151850380718690045103109787563047284429890057365783108757485270197367344642091510617137268306667104912330435435634775455194107690564825332215864688738433 (-559617242363621364417/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_8 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1387989114435109492610047607867634396900137558258037728911656671294234262929262450834004549787371890291636694676115794562209352694349063480537150860102902495012108747376594644322839456795975508894935119613332291253127143785573020037276283234779398 (-9012829588258543419/1953125000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_9 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 988732633840445884539101637429440570588359683579782451306419545116827889559178672577515992256635444565117275276415698120658980869686016765317464095294238005890892712761405226137303272329162859046753280444730145893693680752716986524635468878369030 (-1154203932265429593837/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_10 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1137885463509034515945775852842649184199493674564269741810170729976376956378862484715041040707202470263061930757746584793539036492093647836062023659229335615223038363993545495547626384851654336636447959702758659548268861757139905736722914745614598 (-574476104760256617/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_11 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1033912494944502239464316277511724433007068122530020281622396707065441832855113873950881240978385348691224027358689278179583335847506557779326057715286420682005470933204718458684114198600387796445742259995170107442735621594992199109719621099548934 (-144679360393353759039/31250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_12 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1991049106333206103692769783239833028412472415669639564588523296050394083188382939806935811004474580055447493864414022121799270616157917443003636016928965568734635745732276150743464567427830286307072494729174341159779681680485576903825850260095239 (-114864143625329770731/25000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_13 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1428878394767852708038418582067375122242945400836172057798917274163366147370811593368165784640026615734989672545844304585949092445398159086823932773379077098621109059387920772376943393276271333728848792741574364214375923188147631957396032978088199 (-2286841574708991975201/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_14 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1283519925780886555666049429850860706393711775245889414101758413389997758381708230402873098093565526218175662227578243833879864095666636056990329596669402012575561713139475687883519650277846337139705787205583244804788547376532693591379553174933767 (-2297536894203895945797/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_15 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 642646874286635089435863996325691661390826104277454193002819957014780705284957134568658705414677398866508815598444846842717193612160841825474661053752440578013597910717506825417775245935582518439151430929697554183055702317863694552374328178884871 (-14410440493928561031/3125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_16 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 857077429404744346073700327699858828833310943759867982420105771619830290854367232875598754988765165350686476115886744020178224809671011082315663635833918327245928132609948632574120448396390622977931253587087987971857571574665587398232632211054855 (-71826932231944024287/15625000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_17 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 532190485891901331714330188423838173921049578845588124639974981712697721982605107231215318624091101102697992284628559701031261071026436752920263823175738293487829579396180620834273467670871268642437056280854114752319367858694521159809897033457927 (-36222979799655178959/7812500000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_18 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 546835841904192305849763567193534279350703687904985930839669183792475176200290207757615624117211952225623981543956692614137726972743428595988197274438624567395191527455027664359302243379405243176414786053103645033124127341879413414332185453887750 (-18202783344615095379/4000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_19 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 906245127796701901841232878775330146513472378528129025941138371851103638206219821829745207162098822516498384927186731001363880837246943360043551338365313205019694828766504722389092465589997885634821022841166720659825622269982356101934838674129158 (-288752838142954706433/62500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_20 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 942460468622103933446957908177442342511288959862548944349738012910146975961630935953159450261372509620017222636980642978446869277447607531644376691065692300850318243208240462325629949930428102367500855557102432346798915973673233497545631626006790 (-2307895829419339659627/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_21 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 809436393754739803577338300804511268650747558265789386099010301824275805674857507066478573138568156109489985589460578084482781192585261527838756146273816261448277334886707268916587680671103034117064106263999673415072844734124941129256831403815175 (-462808185193301384451/100000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_22 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 432566026474067678101207396574374721389614635694151216356326865554003024594939939883882558809986097731194053121040122057593099438912866076175469043773204802113862387146142159668000453031042604888033139290983554183384245498524714488891393457840391 (-1144511536207245030129/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_23 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 564292651595609206526998523066524527028529775536823547685934271635455952285462956663886511004645204539807211380026721068156472982154544679749183530046505351653880631647188697563942120959578421740565658582659349937594851438243444475665776686457095 (-1153083188462587572093/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_2_24 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 376893836284424645624176360591325789650449450027338625643496633696168168825286321534123917085384328206310083595087888880150851073623800298350232689211434313029415621553725061200543004786180348488177755620078376900880001134033321202889727563735303 (-572942898189612657507/125000000000000000000:ℚ) true)

private def tree_adv350B0Span2_2 : ChartTree 120 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.leaf leaf_adv350B0Span2_2_0)
          (.leaf leaf_adv350B0Span2_2_1))
        (.split 0 true
          (.leaf leaf_adv350B0Span2_2_2)
          (.leaf leaf_adv350B0Span2_2_3)))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_adv350B0Span2_2_4)
          (.leaf leaf_adv350B0Span2_2_5))
        (.split 0 true
          (.leaf leaf_adv350B0Span2_2_6)
          (.leaf leaf_adv350B0Span2_2_7))))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv350B0Span2_2_8)
            (.leaf leaf_adv350B0Span2_2_9))
          (.split 1 false
            (.leaf leaf_adv350B0Span2_2_10)
            (.leaf leaf_adv350B0Span2_2_11)))
        (.split 2 false
          (.split 2 true
            (.split 1 false
              (.leaf leaf_adv350B0Span2_2_12)
              (.leaf leaf_adv350B0Span2_2_13))
            (.leaf leaf_adv350B0Span2_2_14))
          (.split 2 true
            (.split 1 false
              (.leaf leaf_adv350B0Span2_2_15)
              (.leaf leaf_adv350B0Span2_2_16))
            (.leaf leaf_adv350B0Span2_2_17))))
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350B0Span2_2_18)
          (.split 2 false
            (.leaf leaf_adv350B0Span2_2_19)
            (.leaf leaf_adv350B0Span2_2_20)))
        (.split 2 false
          (.split 2 true
            (.leaf leaf_adv350B0Span2_2_21)
            (.leaf leaf_adv350B0Span2_2_22))
          (.split 2 true
            (.leaf leaf_adv350B0Span2_2_23)
            (.leaf leaf_adv350B0Span2_2_24)))))

private theorem support_adv350B0Span2_2 : ∀ j, ((model_adv350B0Span2_2.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_2_0_valid : leaf_adv350B0Span2_2_0.Valid model_adv350B0Span2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_adv350B0Span2_2_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_1_valid : leaf_adv350B0Span2_2_1.Valid model_adv350B0Span2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_adv350B0Span2_2_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_2_valid : leaf_adv350B0Span2_2_2.Valid model_adv350B0Span2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_adv350B0Span2_2_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_3_valid : leaf_adv350B0Span2_2_3.Valid model_adv350B0Span2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_adv350B0Span2_2_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_4_valid : leaf_adv350B0Span2_2_4.Valid model_adv350B0Span2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_adv350B0Span2_2_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_5_valid : leaf_adv350B0Span2_2_5.Valid model_adv350B0Span2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_adv350B0Span2_2_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_6_valid : leaf_adv350B0Span2_2_6.Valid model_adv350B0Span2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_adv350B0Span2_2_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_7_valid : leaf_adv350B0Span2_2_7.Valid model_adv350B0Span2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_adv350B0Span2_2_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_8_valid : leaf_adv350B0Span2_2_8.Valid model_adv350B0Span2_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_adv350B0Span2_2_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_9_valid : leaf_adv350B0Span2_2_9.Valid model_adv350B0Span2_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_2_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_10_valid : leaf_adv350B0Span2_2_10.Valid model_adv350B0Span2_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_adv350B0Span2_2_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_11_valid : leaf_adv350B0Span2_2_11.Valid model_adv350B0Span2_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_adv350B0Span2_2_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_12_valid : leaf_adv350B0Span2_2_12.Valid model_adv350B0Span2_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_adv350B0Span2_2_12 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_13_valid : leaf_adv350B0Span2_2_13.Valid model_adv350B0Span2_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_2_13 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_14_valid : leaf_adv350B0Span2_2_14.Valid model_adv350B0Span2_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 2 true true) leaf_adv350B0Span2_2_14 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_15_valid : leaf_adv350B0Span2_2_15.Valid model_adv350B0Span2_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_adv350B0Span2_2_15 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_16_valid : leaf_adv350B0Span2_2_16.Valid model_adv350B0Span2_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_2_16 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_17_valid : leaf_adv350B0Span2_2_17.Valid model_adv350B0Span2_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true true) leaf_adv350B0Span2_2_17 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_18_valid : leaf_adv350B0Span2_2_18.Valid model_adv350B0Span2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350B0Span2_2_18 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_19_valid : leaf_adv350B0Span2_2_19.Valid model_adv350B0Span2_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv350B0Span2_2_19 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_20_valid : leaf_adv350B0Span2_2_20.Valid model_adv350B0Span2_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv350B0Span2_2_20 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_21_valid : leaf_adv350B0Span2_2_21.Valid model_adv350B0Span2_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true false) leaf_adv350B0Span2_2_21 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_22_valid : leaf_adv350B0Span2_2_22.Valid model_adv350B0Span2_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 2 true true) leaf_adv350B0Span2_2_22 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_23_valid : leaf_adv350B0Span2_2_23.Valid model_adv350B0Span2_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 2 true false) leaf_adv350B0Span2_2_23 (by decide +kernel)
private theorem leaf_adv350B0Span2_2_24_valid : leaf_adv350B0Span2_2_24.Valid model_adv350B0Span2_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 2 true true) leaf_adv350B0Span2_2_24 (by decide +kernel)

private theorem valid_adv350B0Span2_2 : tree_adv350B0Span2_2.Valid model_adv350B0Span2_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B0Span2_2_0_valid,leaf_adv350B0Span2_2_1_valid⟩,⟨leaf_adv350B0Span2_2_2_valid,leaf_adv350B0Span2_2_3_valid⟩⟩,⟨⟨leaf_adv350B0Span2_2_4_valid,leaf_adv350B0Span2_2_5_valid⟩,⟨leaf_adv350B0Span2_2_6_valid,leaf_adv350B0Span2_2_7_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350B0Span2_2_8_valid,leaf_adv350B0Span2_2_9_valid⟩,⟨leaf_adv350B0Span2_2_10_valid,leaf_adv350B0Span2_2_11_valid⟩⟩,⟨⟨⟨leaf_adv350B0Span2_2_12_valid,leaf_adv350B0Span2_2_13_valid⟩,leaf_adv350B0Span2_2_14_valid⟩,⟨⟨leaf_adv350B0Span2_2_15_valid,leaf_adv350B0Span2_2_16_valid⟩,leaf_adv350B0Span2_2_17_valid⟩⟩⟩,⟨⟨leaf_adv350B0Span2_2_18_valid,⟨leaf_adv350B0Span2_2_19_valid,leaf_adv350B0Span2_2_20_valid⟩⟩,⟨⟨leaf_adv350B0Span2_2_21_valid,leaf_adv350B0Span2_2_22_valid⟩,⟨leaf_adv350B0Span2_2_23_valid,leaf_adv350B0Span2_2_24_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_2 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_2.orders model_adv350B0Span2_2.signs := by
    simpa only [model_adv350B0Span2_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_2.orders model_adv350B0Span2_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_2.orders model_adv350B0Span2_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_2.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_2_0_valid
    · exact cap_adv350B0Span2_2_1_valid
    · exact cap_adv350B0Span2_2_2_valid
    · exact cap_adv350B0Span2_2_3_valid
    · exact cap_adv350B0Span2_2_4_valid
    · exact cap_adv350B0Span2_2_5_valid
    · exact cap_adv350B0Span2_2_6_valid
    · exact cap_adv350B0Span2_2_7_valid
  have hExtra : model_adv350B0Span2_2.extra.eval (chartPoint p X)≤model_adv350B0Span2_2.extra.bound := by
    simp only [model_adv350B0Span2_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_2.signs i (model_adv350B0Span2_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_2 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_2 valid_adv350B0Span2_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_2 p ha hb X h

#print axioms solution
