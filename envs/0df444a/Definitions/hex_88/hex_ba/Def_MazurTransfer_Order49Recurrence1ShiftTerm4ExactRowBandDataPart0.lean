-- Prove2me | Definitions.hex_88.hex_ba.Def_MazurTransfer_Order49Recurrence1ShiftTerm4ExactRowBandDataPart0
-- name    : MazurTransfer_Order49Recurrence1ShiftTerm4ExactRowBandDataPart0
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:45:04.359042+00:00
-- url     : https://prove2.me/theorems/88bafc0a-afa1-4fc9-b7f4-a65241dff1e6
-- title:
--   Exact first-recurrence ShiftTerm4 data: part 0
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for ShiftTerm4 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 4 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

 def recurrence1ShiftTerm4Row0Band0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 0 * (
    (36360) * X ^ 1 +
    (-72002112) * X ^ 2 +
    (-282095064528) * X ^ 3 +
    (77929642251638) * X ^ 4 +
    (246731731619840602) * X ^ 5 +
    (-91199761988332359988) * X ^ 6 +
    (1106403535444359620804) * X ^ 7 +
    (1788038409389068021641579) * X ^ 8
  )

 def recurrence1ShiftTerm4Row0Band1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 9 * (
    (-62190697248329941820843099) +
    (-12232635961523695516862648402) * X ^ 1 +
    (368937997118963741967029211092) * X ^ 2 +
    (36360902474638960009164354592385) * X ^ 3 +
    (-588368421414952900382898818703247) * X ^ 4 +
    (-62270689574832415846868671271085980) * X ^ 5 +
    (250284452084708628600191220325205300) * X ^ 6 +
    (56382791126070043808638396292782845523) * X ^ 7 +
    (267395191673474837927446882396085857947) * X ^ 8
  )

 def recurrence1ShiftTerm4Row0Band2 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 18 * (
    (-26014782482077131884268024726585705393199) +
    (-299559118050028112718915542030373895064665) * X ^ 1 +
    (5831223273547683530560360812459732052397973) * X ^ 2 +
    (101895734308876929801444086032552511071012264) * X ^ 3 +
    (-381555064618952080818714272986315507315020207) * X ^ 4 +
    (-20223532474491753985078016087264208094739181358) * X ^ 5 +
    (-2756173950670947695254160628866146441183560575) * X ^ 6 +
    (1750893475265293127872118030105332059471788033385) * X ^ 7 +
    (10023839511055845018975277345183391148326113711226) * X ^ 8
  )

 def recurrence1ShiftTerm4Row0Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (-149452996069511986467437310394635557145591880227664) +
    (-738445123907119827480375782356310683953697045677873) * X ^ 1 +
    (5953918974777367760200756558840563129519424920067972) * X ^ 2 +
    (58534186881340067751010448761831426365216179126324682) * X ^ 3 +
    (-284818128588571471725686473088972185249895701797782404) * X ^ 4 +
    (-2422343845409550593992290275563389706165223678906549044) * X ^ 5 +
    (8896160458513463212827578669999686672504036932638414516) * X ^ 6 +
    (90504325165458698981745095861514677654598268608383518252) * X ^ 7 +
    (-313796795205338698988949132050324931310817668341075196892) * X ^ 8
  )

 def recurrence1ShiftTerm4Row0Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (-2459834800251077194660948506379140709168160956336342608351) +
    (9634742219780083588928837124807136521090564627313272451446) * X ^ 1 +
    (53482626854405489607509609894768954622703664767446054730383) * X ^ 2 +
    (-271237382151007044546952757301601491822523044423061526370858) * X ^ 3 +
    (-816814408401294209815378114101349477713775340415447244891793) * X ^ 4 +
    (6333980597440223021708666801996006248653422569876762986483584) * X ^ 5 +
    (5884501053200484292206632292226703858906618082878302578117210) * X ^ 6 +
    (-116675060318714210553732217972086864979133006859538235857641997) * X ^ 7 +
    (101605846001058031830716575175612509496034977967990789146946501) * X ^ 8
  )

 def recurrence1ShiftTerm4Row0Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (1553634383750644546972184069613602529952444970548144774814899789) +
    (-4343288039503443211431266478355197260269768914463030555327434709) * X ^ 1 +
    (-11762331268695979087557377722240095518014535914191047245512810097) * X ^ 2 +
    (77700167621068800707084765791289487367704483390616716570587427827) * X ^ 3 +
    (-30018890047775662885330604473999989457878455948985256770800472239) * X ^ 4 +
    (-779367785500781040950158478369724236613949853007228211977522300858) * X ^ 5 +
    (2077242674699857974405174853288156464461117955155023210126706701483) * X ^ 6 +
    (2663635313080849920219810590540533520901382284944511061829213448663) * X ^ 7 +
    (-25119583332296840367960230527333428114226487120696225249155751531444) * X ^ 8
  )

 def recurrence1ShiftTerm4Row0Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (38309454081463301432970992651793667147846708562346792281293250499087) +
    (105555106420246571184587612191530338829705076159469809262710039565955) * X ^ 1 +
    (-550027031069654508673684462289187608909832559853719603105535663603730) * X ^ 2 +
    (657324097096809389564052884795837410539118930589138469373763396683333) * X ^ 3 +
    (1902408190699462620150850804165330462123947293141539056437285634375656) * X ^ 4 +
    (-8914378820256169781594717694091640718627646163504379185408698727339052) * X ^ 5 +
    (12450356311416977358654593480159737343223815245617117246217246944736446) * X ^ 6 +
    (14188642184393978568692977805039623037132081628653177762198955754827406) * X ^ 7 +
    (-97625524943583735188432559673725648500637941514899030261320452229150622) * X ^ 8
  )

 def recurrence1ShiftTerm4Row0Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    (192819075345278783807824793212453069020254800473358912698022090548493104) +
    (-104860813997694533401650075199768376170190471279317934890041416243407516) * X ^ 1 +
    (-446467874910975850210682427522846664878849464263685735397177573712196329) * X ^ 2 +
    (1500721604237970875689486971829946923351951566310446572713286691213918299) * X ^ 3 +
    (-2443970933906821557264731838353449032812269941573278478381636227432500349) * X ^ 4 +
    (2026166609236769422295872954475514018899408561634981129867369809544079138) * X ^ 5 +
    (805142490798538318305940302719554391989920646399945091488673191715007827) * X ^ 6 +
    (-5669941866962546994591989987379459802963982695893144307754540717736419986) * X ^ 7 +
    (10305245664191870578485527820474975896460741782556330683750085350629038956) * X ^ 8
  )

 def recurrence1ShiftTerm4Row0Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    (-11749991454020653864257232358813567132524641892353328017399843461923987177) +
    (8524812045696934606849202723081265880740500749846148480638396713236488483) * X ^ 1 +
    (-1964292272463143830072969160285578191089167523131266219497070804086563410) * X ^ 2 +
    (-4591958908056133176787957687208015939553550112191078734772006761616232516) * X ^ 3 +
    (8119751038692802786115733259712607130998004509792503571738753013834003244) * X ^ 4 +
    (-7779321403155131549916740644784173514234086068343918663523214607933114132) * X ^ 5 +
    (4952099320605675814132812911473279111907293513249272836183059203805250272) * X ^ 6 +
    (-1798354656254138960249554280894123810058514172904945048150133953734911419) * X ^ 7 +
    (-233392134480535052261771419219081431921491891735365392641134729036390339) * X ^ 8
  )

 def recurrence1ShiftTerm4Row0Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    (903798541281068188828523263851638240136227712998373188470078040766290244) +
    (-741165363286453732631471683297407927634441852322909529197057603762203153) * X ^ 1 +
    (360683772271685492273205471536701610666805182704021774075674342379254183) * X ^ 2 +
    (-92879926127621853259741886541540406418689919007142272236858173138335760) * X ^ 3 +
    (-12413455553494610256471933889085549778619428963374370624745732051018606) * X ^ 4 +
    (25275732237874229346381436867065338375906429581205121686459150089337141) * X ^ 5 +
    (-12652621513891751592474860500167959936298638055420482882777899955432245) * X ^ 6 +
    (3069893629100477972706333179555424743713591727988246590943537097460354) * X ^ 7 +
    (106093958789305036691902459424423830884957688538875368535980264189110) * X ^ 8
  )

 def recurrence1ShiftTerm4Row0Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    (-374519200897290144470771264338456656320183966282014062965315667346669) +
    (131976798669712442718795898948352492504182273027864016128344647111347) * X ^ 1 +
    (-14007501936301614145742071898954940480579774095762065275428223726215) * X ^ 2 +
    (-5073079704884238495667515403273828863910501332159635997288024470791) * X ^ 3 +
    (2132168962898779843219722866968659198467661794445019945877291009183) * X ^ 4 +
    (-208201414205195704735359354970357812543053946899621427431252058825) * X ^ 5 +
    (-52617721321814575454596115230503317131969140339706581474898345263) * X ^ 6 +
    (15025462225462743542344641902032109815155379109259623618614170438) * X ^ 7 +
    (-178753416437518318338605550174176557419260708948115247304947242) * X ^ 8
  )

 def recurrence1ShiftTerm4Row0Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    (-332260894916264745082122602210849464434567744217347454812740160) +
    (18752948612067812403145117052139230167716694952189484946989066) * X ^ 1 +
    (4414615294718953452434836934054315734797981982286073767365511) * X ^ 2 +
    (-135861910909634133180928222264832573319711377706127183014348) * X ^ 3 +
    (-41212896223677371607493678092213929675889364771321316397570) * X ^ 4 +
    (-2187951676489996499598648894399146298421182347670163032268) * X ^ 5 +
    (-51552062659951499554008130541192585507153034455415560749) * X ^ 6 +
    (-599820075455678853164220845167069004165390905421909590) * X ^ 7 +
    (-3358404725793418102270547221856731918099447038327322) * X ^ 8
  )

 def recurrence1ShiftTerm4Row0Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    (-7274649401164297809698881678461953983186898224197) +
    (3905357840774258638290379920924298219155639292) * X ^ 1 +
    (32178391785426385767752897774295547508696640) * X ^ 2 +
    (26641066562085293906082855227480164085264) * X ^ 3 +
    (4042591954100387635865552918778811800) * X ^ 4 +
    (56932744124828153580631133152520) * X ^ 5 +
    (11987737553872319479011448) * X ^ 6
  )

 def recurrence1ShiftTerm4Row0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band0 +
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band1 +
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band2 +
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band3 +
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band4 +
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band5 +
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band6 +
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band7 +
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band8 +
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band9 +
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band10 +
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band11 +
  MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band12

















































































































































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band0
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band1
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band10
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band11
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band12
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band2
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band3
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band4
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band5
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band6
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band7
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band8
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm4Row0Band9


