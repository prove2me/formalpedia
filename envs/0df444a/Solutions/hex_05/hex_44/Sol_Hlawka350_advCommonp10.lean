-- Prove2me | solution 1 for Hlawka350.advCommonp10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:29:02.099299+00:00
-- url     : https://prove2.me/submissions/46268b9c-0cdb-4997-a4f4-846f1c72a139

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerCommonN64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerCommonN64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerCommonN64[i.val]!⟩

theorem supportGridValidAdverse375BLowerCommonN64 : supportGridAdverse375BLowerCommonN64.Valid (15/11:ℚ) (15/11:ℚ) := by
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
private def cap_adv350Common_28_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_28_0_valid : cap_adv350Common_28_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_28_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_28_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_28_1_valid : cap_adv350Common_28_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_28_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_28_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_28_2_valid : cap_adv350Common_28_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_28_2) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_28_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_28_3_valid : cap_adv350Common_28_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_28_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_28_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_28_4_valid : cap_adv350Common_28_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_28_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_28_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_28_5_valid : cap_adv350Common_28_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_28_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_28_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_28_6_valid : cap_adv350Common_28_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_28_6) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_28_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_28_7_valid : cap_adv350Common_28_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_28_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_28 : ChartReplay 64 98 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 49062833106194034484697378027099069197895987572919783556723704431832856932208920951453896103303695049254792833413148215496829795955476715029750186915514205690447438257916097197544087237234856607333539177587833673680108318508503093873249205294451102906792483325711310037381008053975773845934290853824333474790456940967996778750998104737930985799634081411170009308464570049072034655156297080288833292332427321200110526908631232439579503673923436370257459321662291050822409202738158938329152227438905700786483103304033297626728146657237449856289854882798008845221113195350920752486377338444667674905706608776442955750757106106324496134465557745737395487746297689916257904103296561114211766460133946402139482211335941551961767611349607632956277235340361016669978112191281862251613466943473739354120786490719741581462223753873924907411886499367379475914187411506704256424559548630513135801418688472373087666920684487258879431549368271633686704324171851208907254075939635928122413614247244135341621161773457478900807371696629448519145641559718407653258231317645231248024579650181884581145486059802778584728329797039240090785623731794378063825083709518502794846792886179012953721798859140186554850379593650678685021786637887387886691532422893330695092334143346509421458764686690349623694499081742211879659311639665668780709096075411063140021018413706702812443333712072373898596248507814069402517896930474702987005454557028797495097159939751763225945202162685168375668546302080957641109668627239027600826414088815649423423406698400053835660919768926259668404417679175550801262456461708070042824539027414289640774286017983596313272197553858198774194905774495692144840901359889563162379427402853925149475452451372453316624012386985958393129204780168036944332632914468890769880116092242278360786930213993692134141602925779617770294505321847490789960185400813478830518107871601579240926775338516967240158360236974551453305822667565727841922092827184517935759556341192587835455309519484801151632016715635560938480701543671756099088661681253321009409565083019221593620040355866673838237417950629316976187897153157739766289407743662761692188821284847170636595789794949600867727425142668552514547633739689726087363209091588483483967903689668656984112476472732514096350102213220313341023977672544386944431163693765472476653561530981518361241308387117359590846964085949916150909339359595437267456710967703359972378544934008448941278934086095901044932011630271995919961645454033201165975955101067810287677795181030392260355385112052197038048288255293986727 j.val
  caps := ![cap_adv350Common_28_0,cap_adv350Common_28_1,cap_adv350Common_28_2,cap_adv350Common_28_3,cap_adv350Common_28_4,cap_adv350Common_28_5,cap_adv350Common_28_6,cap_adv350Common_28_7]
  extra := asRow 0 0

private def leaf_adv350Common_28_0 : ReplayLeaf 98 8 := (decodeReplayLeaf 11 2391489605676532228848044161489264881026341305649076135382276254986453792644601523881615740133890052043205895788352128012866536826244998442327766308341418712277290418432 (-1126497687813535793073/250000000000000000000:ℚ) true)
private def leaf_adv350Common_28_1 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 980130061720227421675872108539993015914910217164667423402529686936966283048014954829962273776688068051349412836476329525471531239345160016778998229157718110887684854125437560142007709766781196464884378356905448280455004530885279996416953718767872 (-1113869169644302848363/250000000000000000000:ℚ) true)
private def leaf_adv350Common_28_2 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3497975046503454427229839645386366280632200972190484222530463865054987160768791743135092009387799513810199642825610665938225370493856208159866109493711421011655617517923378408736901436924736871963892239452961985448437135381210187745138718010343682 (-2293383652336555479/500000000000000000:ℚ) true)
private def leaf_adv350Common_28_3 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 2478248362279514196587866972230608383087193659407375475886736422558183925220561068885102146610886328576600997298708670085204161590432433074560008267635897762013057060555158405863651479591067654318998337273741871584254801557224475346710351651635458 (-2263736354804271461553/500000000000000000000:ℚ) true)
private def leaf_adv350Common_28_4 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3485374530885958984190082681609059594155977057919230093103201180126153583946932468981256229214948380392785258761047178099055486621662952462421203215190523615229946841979670114451324721824966627802013723490980283660977644065179336156254137083855104 (-458222444893549389/100000000000000000:ℚ) true)
private def leaf_adv350Common_28_5 : ReplayLeaf 98 8 := (decodeReplayLeaf 11 529654031649517938972994693989915772878797377039468446171926061565863121798035558555712087010982942520673379642399731582507853756992446684157549341528323389575828439298 (-1153306316856327169389/250000000000000000000:ℚ) true)
private def leaf_adv350Common_28_6 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 2727419715390761185963115462327189768179599467906365598356319936016790955359404966045124816373958243880211733847064306122766465951070275809242866829430080501917064706235335253666158637990605849010795718990403107148558180883935603125996993490551040 (-2316279600124271889/500000000000000000:ℚ) true)
private def leaf_adv350Common_28_7 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 477720543913892433554425144315645891982084852826800990667024809620864890092653790661260506285872425616270638446479304209362381679654021595252613988574991503739139811036880850005343013658097364654397826321054990297476622101548646964347243255746818 (-1155737868064276924953/250000000000000000000:ℚ) true)
private def leaf_adv350Common_28_8 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 1931821171400298229492019316320121893800009052681917333616481785539347172776219887670252497368794545875257598285591756553619654054038175734141313950616641548808309578868786200263674142694559055462654073029151853418265134334560230491126108486250754 (-231971680732274220759/50000000000000000000:ℚ) true)
private def leaf_adv350Common_28_9 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 851114088653376411799439411339494744716906640919348834575328723654329253389876098336957202998347138801199409008911938985659931101007837974256728606202590800230688034890517084386530396537918361805585053527000350100465108281042360989626545564852355 (-2231739958918860881613/500000000000000000000:ℚ) true)
private def leaf_adv350Common_28_10 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 400559244633068647266114284365675287015073149423833207699990359957551391811343259128403626594825211574988500870987313914157790989879093030488883786707820254309364041210173026884914311619623936526125991646307022970927431288946687055317342426120323 (-1073013334787092358019/250000000000000000000:ℚ) true)
private def leaf_adv350Common_28_11 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 2709930737739091648371838339240763503256124237296754897032371100771994128377634355304597059621493766820678508530768562304271365651923404241685138554204020709006509543232473241814174176634844487740749930416655822095652697885506904666881296318226561 (-55985834699162580657/12500000000000000000:ℚ) true)
private def leaf_adv350Common_28_12 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 1395998493740116320142138363463674125873152869820232415125833473385215457277558357893982636947663974422023123619785309383949333486670878164287251971292741811249680862535862186093943760048710574260971345229061299334520747769683899054603604092244097 (-71046338213482984617/15625000000000000000:ℚ) true)
private def leaf_adv350Common_28_13 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 3278815853322109483609038288602566776614357759607608081736312855619772115812967308303573382037058521027478970295480313376388276652682943751627039070424165305725208359235645813298069069273802118554468741149509320397712000017410292054371246244200708 (-579176234831758931031/125000000000000000000:ℚ) true)
private def leaf_adv350Common_28_14 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 739848630476166487044804475522207456251441886899627969564692491400627567574285183924788459204995653769280070113516181022660142986288129519624914095871013827959063365182922900882090216815652395461458674199656065296316535095020704345224331229614341 (-577926313733893349043/125000000000000000000:ℚ) true)
private def leaf_adv350Common_28_15 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 1944534366042936793265043273978038396223235354696290400552659995281913632228522043780723342068104607750524894542639488596071377655962902792292299573238455288902544792472280583446830801269844271940545421702671613538647584463228342478061790318133510 (-579930959141083671/125000000000000000:ℚ) true)
private def leaf_adv350Common_28_16 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 864053474848105332725543624409102141777721464082377536541975285002732179450743939778236018523645778346620934634194691033944075909485144226209118164472229009398099943291871469852726715615372767355022276859493066141615055190109718250262778189791492 (-278887328137645245447/62500000000000000000:ℚ) true)
private def leaf_adv350Common_28_17 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 417423668964144881437233755666941808916760987618010562141397002377011607377279916519961702846543650531418575394071618272938519534688243599154755173341251088828330656410115777155612349032544441989574651005676877435099893147576379714149014312726788 (-2146316555594678941479/500000000000000000000:ℚ) true)
private def leaf_adv350Common_28_18 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 465429830498212442543524056909190610590292220339790050148667674040897251812431575754806731032819531921168640655750483222624492212544862946385351188458235242527332622815734019980099652640425878401124533949310492937900953506608883090709225868984583 (-463767864318629623911/100000000000000000000:ℚ) true)
private def leaf_adv350Common_28_19 : ReplayLeaf 98 8 := (decodeReplayLeaf 16 1092069354012197989758845554322752058834797856418931221913464580396635502347064162858436210226406620611400900793540010540834083035109705459910004852930804333776054932797795163989764238877513619877888670268777777821003468129641991974585281295478914 (-228569816309909425539/50000000000000000000:ℚ) true)
private def leaf_adv350Common_28_20 : ReplayLeaf 98 8 := (decodeReplayLeaf 11 729675626708601651472722617825421650551540614560137008922771674957539982883641261809188407173371363864459672293560079284762252451484666689071348281445564232914430951684 (-144614170425874931283/31250000000000000000:ℚ) true)

private def tree_adv350Common_28 : ChartTree 98 8 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_28_0)
          (.leaf leaf_adv350Common_28_1))
        (.split 1 true
          (.leaf leaf_adv350Common_28_2)
          (.leaf leaf_adv350Common_28_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_28_4)
          (.leaf leaf_adv350Common_28_5))
        (.split 0 false
          (.leaf leaf_adv350Common_28_6)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_adv350Common_28_7)
                (.leaf leaf_adv350Common_28_8))
              (.leaf leaf_adv350Common_28_9))
            (.leaf leaf_adv350Common_28_10)))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_28_11)
          (.leaf leaf_adv350Common_28_12))
        (.split 1 false
          (.leaf leaf_adv350Common_28_13)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_28_14)
                (.leaf leaf_adv350Common_28_15))
              (.leaf leaf_adv350Common_28_16))
            (.leaf leaf_adv350Common_28_17))))
      (.split 1 false
        (.leaf leaf_adv350Common_28_18)
        (.split 0 false
          (.leaf leaf_adv350Common_28_19)
          (.leaf leaf_adv350Common_28_20))))

private theorem support_adv350Common_28 : ∀ j, ((model_adv350Common_28.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_28_0_valid : leaf_adv350Common_28_0.Valid model_adv350Common_28 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv350Common_28_0 (by decide +kernel)
private theorem leaf_adv350Common_28_1_valid : leaf_adv350Common_28_1.Valid model_adv350Common_28 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_28_1 (by decide +kernel)
private theorem leaf_adv350Common_28_2_valid : leaf_adv350Common_28_2.Valid model_adv350Common_28 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_28_2 (by decide +kernel)
private theorem leaf_adv350Common_28_3_valid : leaf_adv350Common_28_3.Valid model_adv350Common_28 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_28_3 (by decide +kernel)
private theorem leaf_adv350Common_28_4_valid : leaf_adv350Common_28_4.Valid model_adv350Common_28 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_adv350Common_28_4 (by decide +kernel)
private theorem leaf_adv350Common_28_5_valid : leaf_adv350Common_28_5.Valid model_adv350Common_28 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_adv350Common_28_5 (by decide +kernel)
private theorem leaf_adv350Common_28_6_valid : leaf_adv350Common_28_6.Valid model_adv350Common_28 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv350Common_28_6 (by decide +kernel)
private theorem leaf_adv350Common_28_7_valid : leaf_adv350Common_28_7.Valid model_adv350Common_28 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350Common_28_7 (by decide +kernel)
private theorem leaf_adv350Common_28_8_valid : leaf_adv350Common_28_8.Valid model_adv350Common_28 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350Common_28_8 (by decide +kernel)
private theorem leaf_adv350Common_28_9_valid : leaf_adv350Common_28_9.Valid model_adv350Common_28 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_28_9 (by decide +kernel)
private theorem leaf_adv350Common_28_10_valid : leaf_adv350Common_28_10.Valid model_adv350Common_28 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_adv350Common_28_10 (by decide +kernel)
private theorem leaf_adv350Common_28_11_valid : leaf_adv350Common_28_11.Valid model_adv350Common_28 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_28_11 (by decide +kernel)
private theorem leaf_adv350Common_28_12_valid : leaf_adv350Common_28_12.Valid model_adv350Common_28 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_28_12 (by decide +kernel)
private theorem leaf_adv350Common_28_13_valid : leaf_adv350Common_28_13.Valid model_adv350Common_28 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv350Common_28_13 (by decide +kernel)
private theorem leaf_adv350Common_28_14_valid : leaf_adv350Common_28_14.Valid model_adv350Common_28 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_28_14 (by decide +kernel)
private theorem leaf_adv350Common_28_15_valid : leaf_adv350Common_28_15.Valid model_adv350Common_28 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_28_15 (by decide +kernel)
private theorem leaf_adv350Common_28_16_valid : leaf_adv350Common_28_16.Valid model_adv350Common_28 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_28_16 (by decide +kernel)
private theorem leaf_adv350Common_28_17_valid : leaf_adv350Common_28_17.Valid model_adv350Common_28 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv350Common_28_17 (by decide +kernel)
private theorem leaf_adv350Common_28_18_valid : leaf_adv350Common_28_18.Valid model_adv350Common_28 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_adv350Common_28_18 (by decide +kernel)
private theorem leaf_adv350Common_28_19_valid : leaf_adv350Common_28_19.Valid model_adv350Common_28 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv350Common_28_19 (by decide +kernel)
private theorem leaf_adv350Common_28_20_valid : leaf_adv350Common_28_20.Valid model_adv350Common_28 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_28) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_adv350Common_28_20 (by decide +kernel)

private theorem valid_adv350Common_28 : tree_adv350Common_28.Valid model_adv350Common_28 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_28_0_valid,leaf_adv350Common_28_1_valid⟩,⟨leaf_adv350Common_28_2_valid,leaf_adv350Common_28_3_valid⟩⟩,⟨⟨leaf_adv350Common_28_4_valid,leaf_adv350Common_28_5_valid⟩,⟨leaf_adv350Common_28_6_valid,⟨⟨⟨leaf_adv350Common_28_7_valid,leaf_adv350Common_28_8_valid⟩,leaf_adv350Common_28_9_valid⟩,leaf_adv350Common_28_10_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv350Common_28_11_valid,leaf_adv350Common_28_12_valid⟩,⟨leaf_adv350Common_28_13_valid,⟨⟨⟨leaf_adv350Common_28_14_valid,leaf_adv350Common_28_15_valid⟩,leaf_adv350Common_28_16_valid⟩,leaf_adv350Common_28_17_valid⟩⟩⟩,⟨leaf_adv350Common_28_18_valid,⟨leaf_adv350Common_28_19_valid,leaf_adv350Common_28_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_28 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_28.orders model_adv350Common_28.signs := by
    simpa only [model_adv350Common_28,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_28.orders model_adv350Common_28.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_28.orders model_adv350Common_28.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_28.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_28_0_valid
    · exact cap_adv350Common_28_1_valid
    · exact cap_adv350Common_28_2_valid
    · exact cap_adv350Common_28_3_valid
    · exact cap_adv350Common_28_4_valid
    · exact cap_adv350Common_28_5_valid
    · exact cap_adv350Common_28_6_valid
    · exact cap_adv350Common_28_7_valid
  have hExtra : model_adv350Common_28.extra.eval (chartPoint p X)≤model_adv350Common_28.extra.bound := by
    simp only [model_adv350Common_28,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_28.signs i (model_adv350Common_28.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_28 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_28,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_28 valid_adv350Common_28
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_28 p ha hb X h

#print axioms solution
