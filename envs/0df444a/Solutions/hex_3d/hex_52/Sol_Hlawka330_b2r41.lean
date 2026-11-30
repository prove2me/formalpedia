-- Prove2me | solution 1 for Hlawka330.b2r41
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:43:58.095864+00:00
-- url     : https://prove2.me/submissions/81a1ae64-cc85-4dff-ac28-5d74811783d6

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

def gridExponentsRelative55d16n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221056666353, 10221056666356), (10443513018559, 10443513018562), (10667356509787, 10667356509790),
  (10892574891864, 10892574891867), (11119156203862, 11119156203865), (11347088761280, 11347088761283), (11576361145790, 11576361145793),
  (11806962195497, 11806962195500), (12038880995684, 12038880995687), (12272106870025, 12272106870028), (12506629372212, 12506629372215),
  (12742438277988, 12742438277991), (12979523577568, 12979523577571), (13217875468395, 13217875468398), (13457484348247, 13457484348250),
  (13698340808650, 13698340808653), (13940435628591, 13940435628594), (14183759768503, 14183759768506), (14428304364528, 14428304364531),
  (14674060723013, 14674060723016), (14921020315252, 14921020315255), (15169174772450, 15169174772453), (15418515880891, 15418515880894),
  (15669035577314, 15669035577317), (15920725944474, 15920725944477), (16173579206879, 16173579206882), (16427587726708, 16427587726711),
  (16682743999880, 16682743999883), (16939040652279, 16939040652282), (17196470436130, 17196470436133), (17455026226510, 17455026226513),
  (17714701017989, 17714701017992), (17975487921401, 17975487921404), (18237380160732, 18237380160735), (18500371070127, 18500371070130),
  (18764454090997, 18764454091000), (19029622769237, 19029622769240), (19295870752545, 19295870752548), (19563191787826, 19563191787829),
  (19831579718697, 19831579718700), (20101028483069, 20101028483072), (20371532110823, 20371532110826), (20643084721554, 20643084721557),
  (20915680522395, 20915680522398), (21189313805918, 21189313805921), (21463978948095, 21463978948098), (21739670406334, 21739670406337),
  (22016382717574, 22016382717577), (22294110496445, 22294110496448), (22572848433478, 22572848433481), (22852591293385, 22852591293388),
  (23133333913382, 23133333913385), (23415071201566, 23415071201569), (23697798135345, 23697798135348), (23981509759915, 23981509759918),
  (24266201186780, 24266201186783), (24551867592318, 24551867592321), (24838504216393, 24838504216396), (25126106361005, 25126106361008),
  (25414669388976, 25414669388979), (25704188722678, 25704188722681), (25994659842802, 25994659842805), (26286078287153, 26286078287156),
  (26578439649484, 26578439649487)
]

def supportGridRelative55d16n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative55d16n64[i.val]!⟩

theorem supportGridValidRelative55d16n64 : supportGridRelative55d16n64.Valid (55/39:ℚ) (55/39:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (137/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (448623229371/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (384667255523/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2448623229371/2000000000000 : ℝ) ^ (137/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2448623229371/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(137/40:ℚ)) ⟨2448623229371, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13781785168947/10000000000000 : ℝ) ^ (137/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13781785168947/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(137/40:ℚ)) ⟨13781785168947, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (137/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(28994111/23290000:ℚ),(4972372431/2329000000:ℚ),(361943/500000:ℚ),(448623229371/2000000000000:ℚ),(384667255523/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0410_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0410_0_valid : cap_relativeHlawka330Band2Box0410_0.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0410_0) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0410_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(188461/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0410_1_valid : cap_relativeHlawka330Band2Box0410_1.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0410_1) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0410_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(252179/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0410_2_valid : cap_relativeHlawka330Band2Box0410_2.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0410_2) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0410_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(94177/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0410_3_valid : cap_relativeHlawka330Band2Box0410_3.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0410_3) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0410_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1244872908287/1250000000000:ℚ),(1829077/100000000:ℚ),(1829077/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0410_4_valid : cap_relativeHlawka330Band2Box0410_4.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0410_4) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0410 : ChartReplay 64 95 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative55d16n64 (by decide) (55/39:ℚ) 151281582662213498280729545244608475829311605861569986952136673346111911108181681546973428800753427883820279308405123450330500336011893591888770246208796195692087583559908985975953137913693667933577229865808832242493418571724932517146353500168031132283668213551192486703473606464873211025606297776337200254810791736830366689379998516710009368239325998900121430681770335908761741639393688608228450248747631224358333912535508221746418116998801390540202817185224751041815053539883008594429723815495104357962967079677335588240578384771631927789250841984544557623083027425833274677921207979084442399868076154166232146554691667184047153229431519677173693541406957886914956909816031310854518538029389688561702482967845411798760627502993964889698396044154712197029859466739072283638022183255147792124536486014357285983822691372281501977820001329194523543389119562211276209937020005401997652971821404039239174845073451173760300284211678717213841821140099654538045819714770931010903501442327470697738032690074016771206038157338562757237381436563763321828251623268976044569988036232099758086837911697351637912999933690493829511483258171702000803348405328989703656403402854344704825750480741457914066203953750105630917496561881718765904801035091171925314171286767791174637354670317073959460645242289543105683996051709483588424175403618821200427554852050119158612149200931004093661313314803933655316165076118496570792933930330739833255584927222294425434994004659458513453327683316530453584017459071109297899305683009680146077946591658750402368731115750927950670697368000839825687730584685078759876036272111850536882045369428420504920893239066511843887965816711455010671013487587068247454004266674173238882619068273128144411502534416090152749016715519671352590466505349604229522486413524520006037346345203585904986808096128317207310234217874720878747498617512902425360912662642700907222660963374495726829318776756537732879532435612279398647845146608475395126133824664225994711052442573924933680989632757971634222293225876581740770142664190666215252703296899395928476404850170496454920538614513362382618874774352395374049039887028800516831019160383536822275215060890568125439617362223745562684680836759029363223070230097995041597532563933613744999435680172408876734160458758580093481318039032410360971262591542170982905121431252151132523943559370990230144454680082697548588018052531590675370365983609003448806191898427650051071587142073530658945808614184455043660579054485141 j.val
  caps := ![cap_relativeHlawka330Band2Box0410_0,cap_relativeHlawka330Band2Box0410_1,cap_relativeHlawka330Band2Box0410_2,cap_relativeHlawka330Band2Box0410_3,cap_relativeHlawka330Band2Box0410_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0410_0 : ReplayLeaf 95 5 := (decodeReplayLeaf 16 3880473478434791057227351247606297768160416736300045458117968351990489132643391217430943458983716855250137510293108068927774759631437741271804521804599459397721352387631357962263388252531997764385209734933061503001839309657332056946888957392171264 (-104092374629554324755069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0410_1 : ReplayLeaf 95 5 := (decodeReplayLeaf 16 3878626386343020354131611870311420237974948140390974076304401542524388148383923972775189180187455740194300419934653603565467139325647770145321257306406386419187185182041915497108329997175840253052291052851480953823055837995028495011656167826534529 (-104042825749600200105069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0410_2 : ReplayLeaf 95 5 := (decodeReplayLeaf 16 3879664590980833771936164350197914997551785627668421095758867588949437938699523017473648975737080228373057864214465992765706650092915968097973655053931945131760753402242193135189243044308586640133128152626192185089056141141084928343720071257501954 (-104070674313032325666069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0410_3 : ReplayLeaf 95 5 := (decodeReplayLeaf 16 3880194073001894400580474905025195648685206025683203022654231052901333857221215957813706417141665866297952015728800220770753310651191931977312972318567427045911354722001422262307929004410004968201689331836307904480000635745093945847640551511879809 (-52042439564252637061023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0410_4 : ReplayLeaf 95 5 := (decodeReplayLeaf 16 3879568816414154841683299664301365899387150305062158303968389371985659808310202209679631687072762806856946491215779940006852465620024682175933997799552406891460062099598091182913873045589842315248133052729149080265927370353784308619390187656773761 (-20813621402978186118543/4658000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0410_5 : ReplayLeaf 95 5 := (decodeReplayLeaf 16 3879468613869142559106106087729109811119983753083361347716772161392428602670666078023040688124196008238303448298398389565834762717608636043451628007818599964887367028815952793426760493904389892750623485026143536563545692413777771304760088042471553 (-104065419243813101872023/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0410_6 : ReplayLeaf 95 5 := (decodeReplayLeaf 16 3879268260872979326262713674815229039699861297013008317133800342312247504799113924525581789806885348312564446310017420618449995109895727917205010643817618252845458877253226082266721183979511575762090014411192228299287181029381845949990135094141057 (-104060045063085132499407/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0410_7 : ReplayLeaf 95 5 := (decodeReplayLeaf 16 3878899358183866778359946247584217067162843084689860424473373332200602519523901770717987699749453547266263047164404318848714405576024247411422307256576701105108719373227847678240471574076901483698728396499996334752934836146141674338385885195251971 (-104050148485922563944069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0410_8 : ReplayLeaf 95 5 := (decodeReplayLeaf 16 3879131462389380094250899883623756320904470868147465554994705873731091776380948469294375679069727403544529423964990131309516659925369606740410243888086300287568758803590833252878464505893963563520432299999547970599874527747003845960824843321061636 (-52028186577738157768869/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0410_9 : ReplayLeaf 95 5 := (decodeReplayLeaf 16 3880008827225931139539341859451587515555940612495949661781258828190463341317035385105030635504974177821714947925097262229840724501548267369130559189170152348160150344875086038561863666943106191943248656799627246371110951992964720966536684629504258 (-52039955469413868601869/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0410_10 : ReplayLeaf 95 5 := (decodeReplayLeaf 16 3879865048164722148242919533841912354292737112111310487504669255801173789525048589865402094653357917068633622780453700890632537701992494546779037983563190820811743356952821222179125054695570287027245250483305795437525481331026834497499051863945474 (-52038026479553310447369/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0410_11 : ReplayLeaf 95 5 := (decodeReplayLeaf 16 3879626692695678023312871091975715797190011176783897818565391559505813061384954934073526327135359455353281368561745695690018129887100885696470175488577227542657296947685049980177886124906093878943968881246962844405655021853218093448494087627452674 (-104069660052875630032407/23290000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0410 : ChartTree 95 5 :=
  .split 1 false
    (.leaf leaf_relativeHlawka330Band2Box0410_0)
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0410_1)
        (.leaf leaf_relativeHlawka330Band2Box0410_2))
      (.split 0 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0410_3)
            (.leaf leaf_relativeHlawka330Band2Box0410_4))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0410_5)
            (.leaf leaf_relativeHlawka330Band2Box0410_6)))
        (.split 1 true
          (.split 2 true
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band2Box0410_7)
              (.leaf leaf_relativeHlawka330Band2Box0410_8))
            (.leaf leaf_relativeHlawka330Band2Box0410_9))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0410_10)
            (.leaf leaf_relativeHlawka330Band2Box0410_11)))))

private def supportIndex_relativeHlawka330Band2Box0410 {n : ℕ} (start : ℕ) (h : start+n≤95)
    (j : Fin n) : Fin 95 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0410_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0410.support (supportIndex_relativeHlawka330Band2Box0410 0 (by decide) j)).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0410_through95 : ∀ j : Fin 31, ((model_relativeHlawka330Band2Box0410.support (supportIndex_relativeHlawka330Band2Box0410 64 (by decide) j)).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0410 : ∀ j, ((model_relativeHlawka330Band2Box0410.support j).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0410 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0410_through64 a
    rwa [hEq] at hValid
  by_cases ht95 : j.val<95
  · let a : Fin 31 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0410 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0410_through95 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0410_0_valid : leaf_relativeHlawka330Band2Box0410_0.Valid model_relativeHlawka330Band2Box0410 ((tailRatioRanges (1/4:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0410) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 false false) leaf_relativeHlawka330Band2Box0410_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0410_1_valid : leaf_relativeHlawka330Band2Box0410_1.Valid model_relativeHlawka330Band2Box0410 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0410) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0410_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0410_2_valid : leaf_relativeHlawka330Band2Box0410_2.Valid model_relativeHlawka330Band2Box0410 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0410) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0410_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0410_3_valid : leaf_relativeHlawka330Band2Box0410_3.Valid model_relativeHlawka330Band2Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0410_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0410_4_valid : leaf_relativeHlawka330Band2Box0410_4.Valid model_relativeHlawka330Band2Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0410_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0410_5_valid : leaf_relativeHlawka330Band2Box0410_5.Valid model_relativeHlawka330Band2Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0410_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0410_6_valid : leaf_relativeHlawka330Band2Box0410_6.Valid model_relativeHlawka330Band2Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0410_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0410_7_valid : leaf_relativeHlawka330Band2Box0410_7.Valid model_relativeHlawka330Band2Box0410 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0410) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band2Box0410_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0410_8_valid : leaf_relativeHlawka330Band2Box0410_8.Valid model_relativeHlawka330Band2Box0410 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0410) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0410_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0410_9_valid : leaf_relativeHlawka330Band2Box0410_9.Valid model_relativeHlawka330Band2Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0410_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0410_10_valid : leaf_relativeHlawka330Band2Box0410_10.Valid model_relativeHlawka330Band2Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0410_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0410_11_valid : leaf_relativeHlawka330Band2Box0410_11.Valid model_relativeHlawka330Band2Box0410 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0410) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0410_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0410 : tree_relativeHlawka330Band2Box0410.Valid model_relativeHlawka330Band2Box0410 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0410_0_valid,⟨⟨leaf_relativeHlawka330Band2Box0410_1_valid,leaf_relativeHlawka330Band2Box0410_2_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0410_3_valid,leaf_relativeHlawka330Band2Box0410_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0410_5_valid,leaf_relativeHlawka330Band2Box0410_6_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0410_7_valid,leaf_relativeHlawka330Band2Box0410_8_valid⟩,leaf_relativeHlawka330Band2Box0410_9_valid⟩,⟨leaf_relativeHlawka330Band2Box0410_10_valid,leaf_relativeHlawka330Band2Box0410_11_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0410 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(55/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0410.orders model_relativeHlawka330Band2Box0410.signs := by
    simpa only [model_relativeHlawka330Band2Box0410,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0410.orders model_relativeHlawka330Band2Box0410.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0410.orders model_relativeHlawka330Band2Box0410.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0410.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0410_0_valid
    · exact cap_relativeHlawka330Band2Box0410_1_valid
    · exact cap_relativeHlawka330Band2Box0410_2_valid
    · exact cap_relativeHlawka330Band2Box0410_3_valid
    · exact cap_relativeHlawka330Band2Box0410_4_valid
  have hExtra : model_relativeHlawka330Band2Box0410.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0410.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0410,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0410.signs i (model_relativeHlawka330Band2Box0410.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0410 p (137/40 : ℝ) (55/16:ℚ) (55/39:ℚ) supportGridRelative55d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative55d16n64,support_relativeHlawka330Band2Box0410,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0410 valid_relativeHlawka330Band2Box0410
private def cap_relativeHlawka330Band2Box0411_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0411_3_valid : cap_relativeHlawka330Band2Box0411_3.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0411_3) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0411_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(252179/25000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0411_4_valid : cap_relativeHlawka330Band2Box0411_4.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0411_4) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0411 : ChartReplay 64 30 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative55d16n64 (by decide) (55/39:ℚ) 249347409968097532312937088803849240159014454836553403799013589969872451318338107442097405857631298446215611407295547200300625218441349316130593054901754851230357005984138299152135682659936016622570557000291513795769737583920335575798742747239010403417399427847404591277843803018594738931011209464994759366514285170118866398241132802451775661933050011506490384244751952718659869263047244459333706321317952158677072080947515495501309050387572443517315702470970411318136850183562697273317725727673065060694553153803711127616391207749216513915988754687763633410700152042463177375091120747894074156337894550818791145818441087074696012191801917683026379903699481557040375047223405687802512064510142483773520195867324631872348246274475406134260939130825251620751490900368705635263699 j.val
  caps := ![cap_relativeHlawka330Band2Box0410_0,cap_relativeHlawka330Band2Box0410_1,cap_relativeHlawka330Band2Box0410_2,cap_relativeHlawka330Band2Box0411_3,cap_relativeHlawka330Band2Box0411_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0411_0 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 3880557219319173079702321806178743055556059503181035334816502036445739939428480204959905083327035303682543073532349908157898415721927002631090212863735921222962056562119999880771067148391071528508711179960677759669413829292253187298316661298934016 (-104094620718037532793069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0411_1 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 3880303313832096050840701268877232789032740686837949254084280190913508678479536811869225330872691872391391977700091734449646801200339453049242714363023222255138129429474846705721480363712219000545466283643242779156636415789581413896357832654696705 (-52043905319749067258523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0411_2 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 3878406367913666773295026601075689844015957287347248655776381613821432684871580322585014553887143500772346152617147835513359143070042722260291745348777165245303023310910430682308089145814677716367591156807918705981352537315786454834527407993741440 (-52018461954148833395523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0411_3 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 3879648129320202384513832248265059240992798126004141267744457850259376325894114001544976132814650316850758559293180624885260142608906610706256385804575032327010755232337668056263709644748111006796532115822285646762893214166146708948565162072846595 (-52035117919722840877023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0411_4 : ReplayLeaf 30 5 := (decodeReplayLeaf 16 3877802834466697099953272353074378119141372743690490160336020014897445026234123341879463729669925643525842559086640817765021297687921635095512162275720585203062722131839578415515303299091607299256399348040179502716209200611080590957846491670950018 (-104020735117010062863069/23290000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0411 : ChartTree 30 5 :=
  .split 2 false
    (.leaf leaf_relativeHlawka330Band2Box0411_0)
    (.split 1 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0411_1)
        (.leaf leaf_relativeHlawka330Band2Box0411_2))
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band2Box0411_3)
        (.leaf leaf_relativeHlawka330Band2Box0411_4)))

private theorem support_relativeHlawka330Band2Box0411 : ∀ j, ((model_relativeHlawka330Band2Box0411.support j).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0411_0_valid : leaf_relativeHlawka330Band2Box0411_0.Valid model_relativeHlawka330Band2Box0411 ((tailRatioRanges (1/4:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0411) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 false false) leaf_relativeHlawka330Band2Box0411_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0411_1_valid : leaf_relativeHlawka330Band2Box0411_1.Valid model_relativeHlawka330Band2Box0411 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0411) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0411_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0411_2_valid : leaf_relativeHlawka330Band2Box0411_2.Valid model_relativeHlawka330Band2Box0411 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0411) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0411_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0411_3_valid : leaf_relativeHlawka330Band2Box0411_3.Valid model_relativeHlawka330Band2Box0411 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0411) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0411_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0411_4_valid : leaf_relativeHlawka330Band2Box0411_4.Valid model_relativeHlawka330Band2Box0411 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0411) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0411_4 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0411 : tree_relativeHlawka330Band2Box0411.Valid model_relativeHlawka330Band2Box0411 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0411_0_valid,⟨⟨leaf_relativeHlawka330Band2Box0411_1_valid,leaf_relativeHlawka330Band2Box0411_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0411_3_valid,leaf_relativeHlawka330Band2Box0411_4_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0411 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(55/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0411.orders model_relativeHlawka330Band2Box0411.signs := by
    simpa only [model_relativeHlawka330Band2Box0411,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0411.orders model_relativeHlawka330Band2Box0411.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0411.orders model_relativeHlawka330Band2Box0411.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0411.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0410_0_valid
    · exact cap_relativeHlawka330Band2Box0410_1_valid
    · exact cap_relativeHlawka330Band2Box0410_2_valid
    · exact cap_relativeHlawka330Band2Box0411_3_valid
    · exact cap_relativeHlawka330Band2Box0411_4_valid
  have hExtra : model_relativeHlawka330Band2Box0411.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0411.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0411,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0411.signs i (model_relativeHlawka330Band2Box0411.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0411 p (137/40 : ℝ) (55/16:ℚ) (55/39:ℚ) supportGridRelative55d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative55d16n64,support_relativeHlawka330Band2Box0411,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0411 valid_relativeHlawka330Band2Box0411
private def cap_relativeHlawka330Band2Box0412_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000453/1250000000000:ℚ),(188461/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0412_3_valid : cap_relativeHlawka330Band2Box0412_3.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0412_3) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0412_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(94177/50000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0412_4_valid : cap_relativeHlawka330Band2Box0412_4.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0412_4) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0412 : ChartReplay 64 66 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative55d16n64 (by decide) (55/39:ℚ) 12531721921147402062989928800160989235648784031604790155573487297827133873228030793359101700408699867630932796841329182723714849799732231456546174952565814928393117594176721859807897786738946405420355416355723340505756308266414508536286514549140013460790353846792269756190264220713927016758532694706960122190148678254363920336432953126109835074673081999279345963685003580397111497609450438943062361581282078478685085311665733751112843361718610080932246208302159811882131437163873170183683632043972154720609910506499195729744269372078321131249647084584297770510853423078386733720775908630529641377413703255896780371132740320795674593351126527002772677613672009516401944444772055178625311163603717321319033981930482981262344581281871335235270458784191358286419943584695371590125462801595633658710024955474663078655691117662266427354648656970879739276151595297336581964350955963447003730051755647243757621327719057962106547573693002883415985702064033725090964513341598593287606923632554149296232370386991119666351159249744637940770335141601677705404881229517588610538478070674759356163724609308122575603791834527735850322842928066671472314009251955798438418766479114530808605162412382541057093814552138979604938214141466361654402041266779190578446931037821633526454591122375868566321884219152341266650979822727837893099603451971932165161714717603808372742201983256356314186583155794129289477135561655332875119019099876726347653456034354366210664469715214802089129858879692622108610306466928896247614468059784055004719467380961555231769721251877835706265760598770545637381943274871167598646965893382532523100175915588643007268398793478706163017173100040758141928748301758764461750693273246590250444477567892616319 j.val
  caps := ![cap_relativeHlawka330Band2Box0410_1,cap_relativeHlawka330Band2Box0410_0,cap_relativeHlawka330Band2Box0410_3,cap_relativeHlawka330Band2Box0412_3,cap_relativeHlawka330Band2Box0412_4,cap_relativeHlawka330Band2Box0410_4,cap_relativeHlawka330Band2Box0410_2,cap_relativeHlawka330Band2Box0411_3,cap_relativeHlawka330Band2Box0411_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0412_0 : ReplayLeaf 66 9 := (decodeReplayLeaf 16 3880366243218305724534518287796767627211930576875296496321507526284330878332777349335328986998767102386782944069149000641380466697586786450518328705768096534881913761661263103773446172555374912734961123449989017286782737129825746941300116992020609 (-104089497747580792386069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0412_1 : ReplayLeaf 66 9 := (decodeReplayLeaf 16 3880509918091789670132293054801937479478850082441607221151336707869180922672236388136613901822301378769896665024222752808392467281142442525053032675873223479848795902949308415244869601853555807342815291321368667867714015932587836005602554554200322 (-26023337634792465635037/5822500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0412_2 : ReplayLeaf 66 9 := (decodeReplayLeaf 16 3880497389517796090450697060937443133643649683934752483692445202640931378125431955968400396607403971402951601466358673164246525846801448299898565638959847950400379004601813467550792625429004153085934506594180219958176590651970357419026499761713410 (-52046507121943908158097/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0412_3 : ReplayLeaf 66 9 := (decodeReplayLeaf 16 3875814776382306490330843830164765529859585961152626388520664813301715556504605280706538740653289673214021006356054490288957367619246598147849587154191945585943514009461864877084079600787265633408427342755364766824805191571786141404986259847885058 (-103967406517689366888069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0412_4 : ReplayLeaf 66 9 := (decodeReplayLeaf 16 3878998701180143857821709078291138730886854655335376614920880141263264250989739878411419887013123889995561503901447355157269703174432723764714624518578033277036563791777372417147796142366021522458567844635630705407930460069900299825573924755386498 (-104052813735610026277863/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0412_5 : ReplayLeaf 66 9 := (decodeReplayLeaf 16 3879758021323688098417462900276630419501282590252739643895040152177502179730527446129182015297798744562076558658759095160639225888745334042104234908150642496962395907171341662777733389920407447210585469493452067223488503467391522898428409942941826 (-52036591228686389349369/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0412_6 : ReplayLeaf 66 9 := (decodeReplayLeaf 16 3879412039934188476556099348560463076777494829085809335466875545850812395857546629246484779036853544944186284716364386946742734692463880816231006258966312306580401467294381130356432651492653193869466844693013296425934059987391294481589910172709126 (-104063901091927704204069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0412_7 : ReplayLeaf 66 9 := (decodeReplayLeaf 16 3880556307676574289196964745597110132244514173108068002436703354232697863744901977444416218301714808451987130802903790801925219653442367751699584188379023907819647452813236709281392881828109875831303715272447065551261234156865306662676482649338114 (-104094596455711387249023/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0412_8 : ReplayLeaf 66 9 := (decodeReplayLeaf 16 3879755260348962238286548263233730531762191714899375495506944743575096596792242101416521953454036357550673651514352191945282183297994991377259935498619717690309442284039629299013562750753282772815809680829883424249773674493258035478941768253677698 (-20814621375843217892943/4658000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0412_9 : ReplayLeaf 66 9 := (decodeReplayLeaf 16 3879670868291295741580139479244996579288448923346270177704507507045385366680830181846030284207517096645506392220623044941634776343654508039289654805109752526402536363434176949644651742239954940416648643674123919071687526602874692861322238365380870 (-104070843230910162111069/23290000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0412 : ChartTree 66 9 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band2Box0412_0)
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0412_1)
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band2Box0412_2)
              (.leaf leaf_relativeHlawka330Band2Box0412_3)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0412_4)
            (.leaf leaf_relativeHlawka330Band2Box0412_5)))
        (.leaf leaf_relativeHlawka330Band2Box0412_6))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0412_7)
          (.leaf leaf_relativeHlawka330Band2Box0412_8))
        (.leaf leaf_relativeHlawka330Band2Box0412_9)))

private def supportIndex_relativeHlawka330Band2Box0412 {n : ℕ} (start : ℕ) (h : start+n≤66)
    (j : Fin n) : Fin 66 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0412_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0412.support (supportIndex_relativeHlawka330Band2Box0412 0 (by decide) j)).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0412_through66 : ∀ j : Fin 2, ((model_relativeHlawka330Band2Box0412.support (supportIndex_relativeHlawka330Band2Box0412 64 (by decide) j)).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0412 : ∀ j, ((model_relativeHlawka330Band2Box0412.support j).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0412 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0412_through64 a
    rwa [hEq] at hValid
  by_cases ht66 : j.val<66
  · let a : Fin 2 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0412 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0412_through66 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0412_0_valid : leaf_relativeHlawka330Band2Box0412_0.Valid model_relativeHlawka330Band2Box0412 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0412) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band2Box0412_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0412_1_valid : leaf_relativeHlawka330Band2Box0412_1.Valid model_relativeHlawka330Band2Box0412 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0412) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0412_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0412_2_valid : leaf_relativeHlawka330Band2Box0412_2.Valid model_relativeHlawka330Band2Box0412 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0412) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band2Box0412_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0412_3_valid : leaf_relativeHlawka330Band2Box0412_3.Valid model_relativeHlawka330Band2Box0412 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0412) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0412_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0412_4_valid : leaf_relativeHlawka330Band2Box0412_4.Valid model_relativeHlawka330Band2Box0412 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0412) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0412_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0412_5_valid : leaf_relativeHlawka330Band2Box0412_5.Valid model_relativeHlawka330Band2Box0412 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0412) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0412_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0412_6_valid : leaf_relativeHlawka330Band2Box0412_6.Valid model_relativeHlawka330Band2Box0412 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0412) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0412_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0412_7_valid : leaf_relativeHlawka330Band2Box0412_7.Valid model_relativeHlawka330Band2Box0412 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0412) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0412_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0412_8_valid : leaf_relativeHlawka330Band2Box0412_8.Valid model_relativeHlawka330Band2Box0412 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0412) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0412_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0412_9_valid : leaf_relativeHlawka330Band2Box0412_9.Valid model_relativeHlawka330Band2Box0412 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0412) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0412_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0412 : tree_relativeHlawka330Band2Box0412.Valid model_relativeHlawka330Band2Box0412 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0412_0_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0412_1_valid,⟨leaf_relativeHlawka330Band2Box0412_2_valid,leaf_relativeHlawka330Band2Box0412_3_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0412_4_valid,leaf_relativeHlawka330Band2Box0412_5_valid⟩⟩,leaf_relativeHlawka330Band2Box0412_6_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0412_7_valid,leaf_relativeHlawka330Band2Box0412_8_valid⟩,leaf_relativeHlawka330Band2Box0412_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0412 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(55/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0412.orders model_relativeHlawka330Band2Box0412.signs := by
    simpa only [model_relativeHlawka330Band2Box0412,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0412.orders model_relativeHlawka330Band2Box0412.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0412.orders model_relativeHlawka330Band2Box0412.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0412.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0410_1_valid
    · exact cap_relativeHlawka330Band2Box0410_0_valid
    · exact cap_relativeHlawka330Band2Box0410_3_valid
    · exact cap_relativeHlawka330Band2Box0412_3_valid
    · exact cap_relativeHlawka330Band2Box0412_4_valid
    · exact cap_relativeHlawka330Band2Box0410_4_valid
    · exact cap_relativeHlawka330Band2Box0410_2_valid
    · exact cap_relativeHlawka330Band2Box0411_3_valid
    · exact cap_relativeHlawka330Band2Box0411_4_valid
  have hExtra : model_relativeHlawka330Band2Box0412.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0412.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0412,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0412.signs i (model_relativeHlawka330Band2Box0412.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0412 p (137/40 : ℝ) (55/16:ℚ) (55/39:ℚ) supportGridRelative55d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative55d16n64,support_relativeHlawka330Band2Box0412,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0412 valid_relativeHlawka330Band2Box0412
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (137/40 : ℝ)≤p) (hb : p≤(55/16 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0410 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0411 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0412 p ha hb X h he ht

#print axioms solution
