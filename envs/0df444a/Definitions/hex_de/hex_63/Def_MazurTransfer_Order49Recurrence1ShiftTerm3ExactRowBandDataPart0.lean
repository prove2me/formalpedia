-- Prove2me | Definitions.hex_de.hex_63.Def_MazurTransfer_Order49Recurrence1ShiftTerm3ExactRowBandDataPart0
-- name    : MazurTransfer_Order49Recurrence1ShiftTerm3ExactRowBandDataPart0
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:45:17.136599+00:00
-- url     : https://prove2.me/theorems/de639c98-d227-4aeb-9a49-c47edc076a7f
-- title:
--   Exact first-recurrence ShiftTerm3 data: part 0
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for ShiftTerm3 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 3 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

 def recurrence1ShiftTerm3Row0Band0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 0 * (
    (2613678) * X ^ 2 +
    (-10075811298) * X ^ 3 +
    (-7011705911348) * X ^ 4 +
    (13097525542368406) * X ^ 5 +
    (-1394832622973204857) * X ^ 6 +
    (-588958425649579033593) * X ^ 7 +
    (88113402667667883559882) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 9 * (
    (1918388888876831405183965) +
    (-669155972332045897471088637) * X ^ 1 +
    (20321651055368761971984571528) * X ^ 2 +
    (1078763979265857272669246375954) * X ^ 3 +
    (-73865378061924760861671356665399) * X ^ 4 +
    (-1006490540309520768200408846276017) * X ^ 5 +
    (146269585214432287004231569291756724) * X ^ 6 +
    (862325724615004403604461058407837113) * X ^ 7 +
    (-148017575015545866836618201378018673764) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band2 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 18 * (
    (-1145179486354456815222123017164137618064) +
    (75866601781471262531997129356967651233977) * X ^ 1 +
    (897893069987444023188883609603151872333114) * X ^ 2 +
    (-19446628496248836316086225962148606705705326) * X ^ 3 +
    (-304118788833871479847125673593790647810860516) * X ^ 4 +
    (2019516727015932727820903281326685665032157909) * X ^ 5 +
    (64196823518040407107792485459836092619976020600) * X ^ 6 +
    (-174333861070619230492197613904301275908629911695) * X ^ 7 +
    (-6180073844933525216386888567272484202916655655550) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (-12002853705508170594852094887335487138507882121587) +
    (629724437905356199606898551444522186046530422249554) * X ^ 1 +
    (645466025568358705275316188630767222263476995937187) * X ^ 2 +
    (-32841702680642444357132166390220846428028781889659466) * X ^ 3 +
    (-104662001961595384912230901864530050263558683779346167) * X ^ 4 +
    (1920709281633702453990074566025234648427301880252889004) * X ^ 5 +
    (3967547062244242120610426524977786408509132848338916005) * X ^ 6 +
    (-76617465427092103672744853481992529722439539762561392429) * X ^ 7 +
    (-157262617392964152122440391239397310633755762119094411855) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (2875130554102269216596527313571278952130961969987845973428) +
    (3052950121132426170264813633317831562006549398218163814189) * X ^ 1 +
    (-87070377124230401858376835943064791215855988105297342150963) * X ^ 2 +
    (-7257532386713480653847855088806897753140553322220910873380) * X ^ 3 +
    (2215246225651832232346149182219495575428598249045632592067815) * X ^ 4 +
    (-2450764771957946414021407151150287572036397847894994074952486) * X ^ 5 +
    (-44609613613064307138949549265672263014533667658162021447093741) * X ^ 6 +
    (111764951490713888431642402394227690297225135137508574482686062) * X ^ 7 +
    (659339778554136400262473455746087192586307715596601048540874765) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (-2995742159165633098772870379801549751342855882169386432171525712) +
    (-5464956393436927004687823425796724744872175918098360477346710759) * X ^ 1 +
    (54695903809549736934520059718160280245399625632268350291077995449) * X ^ 2 +
    (-26862476369232501431718718847314519648389048646773178012887412072) * X ^ 3 +
    (-660183923493946942574186731751745410560816660139618442358903344365) * X ^ 4 +
    (1674475596064492660092521041621556152867992553606177158734766306605) * X ^ 5 +
    (3979764595421881364197781483477124036346481770845103680529336903398) * X ^ 6 +
    (-26487538888482695154642169241507498259010933694971046326094965195261) * X ^ 7 +
    (19663096979468322477670151074576024708391713784199718900568994418791) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (201582345094846867501171093354574649475606821922204658420865990855658) +
    (-644760607603278036365994012469932114024464421067759231297530395051401) * X ^ 1 +
    (-96914982388962078333145068661868225669658744046575575416011923352572) * X ^ 2 +
    (5148088525104510009435108953196223083219726005689819464602357208421317) * X ^ 3 +
    (-12089395255235879753754581668157295232581575118710743160895053576568552) * X ^ 4 +
    (-3744970530077798440400756744824619177935939315786636666123134213760515) * X ^ 5 +
    (84376279083539499356397210969195000051961670513360928088462505388577760) * X ^ 6 +
    (-195733562007295432852289086293249167902455743069058096909743689792196925) * X ^ 7 +
    (56874966493679813382613523418751749339797885261156220811335022227927250) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    (820948118719536759077230336225308428716693868320037335076482531243057736) +
    (-2409224629967747335439505905756318266852838892002441004647192159320102895) * X ^ 1 +
    (2857357616027746249536960646377825456182165213016435937238525473795732821) * X ^ 2 +
    (1798313169358579381058349534678008010345487884281409030951177941682243157) * X ^ 3 +
    (-14591230602508997219433822760378416822546588593780924734461376681392080796) * X ^ 4 +
    (31504715605368087421597542457605814346265129436003794719267588036348153745) * X ^ 5 +
    (-37861977401567562367080048416410723809371410153390718013478511565520278920) * X ^ 6 +
    (14819737758145010583542527888259214584699699170992668721036140016252184336) * X ^ 7 +
    (43923743728273025296517307620278709918943918161469892667045264348539129179) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    (-118153512048852121866395323454487205009589059230167337053639968017854189887) +
    (166738412172273457277906996937679717781562807532534985437869736009296193653) * X ^ 1 +
    (-154710422133278709679886301695406525248804334755495123553689089777387882616) * X ^ 2 +
    (81382194210977210450561725188816418519910664116579480629236066259977479456) * X ^ 3 +
    (16202638669837410612730456476018069773857579361412526151170709780644624922) * X ^ 4 +
    (-89222678970485202890845800451735719709112936620412770403938812242189776918) * X ^ 5 +
    (110176703793583285296999331938915573261257574382508224281335571636276059125) * X ^ 6 +
    (-85918736822481216362558010379095839064590931579278882480177205987188442111) * X ^ 7 +
    (44207626649746364175857619543885729242430753841719474849588436864219916926) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    (-10394439499154332134869835253058653176865526144428260275087156878458604283) +
    (-5878952788135366603389082914158902580972927778308493068632766080817556196) * X ^ 1 +
    (8501957357116743650110670711120711760827985238116855022536501086360081475) * X ^ 2 +
    (-5522238943495513307593717825113865844410768184286095546253796384135595145) * X ^ 3 +
    (2372236173895071150732642823657985336381065115272567504349338914682970842) * X ^ 4 +
    (-684607946009911951052136842278034111655755656370460405333694343485807723) * X ^ 5 +
    (100924054701816405706593028536384367148571595173403245475807410984964075) * X ^ 6 +
    (24257134904079754363729999172209063517625142162050923827440509714128701) * X ^ 7 +
    (-31087044152874531301638782777962571814421927132874427130670794412145839) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    (20050055212750711977231226125885933735972653774267204926259376622553974) +
    (-9541106953035133492778524028448979509022329616590803645387109944007942) * X ^ 1 +
    (2965495790263798381818968687733424100445864576737323292105367244674078) * X ^ 2 +
    (-311267088106974855579202068892832435873924823636002614237034208476398) * X ^ 3 +
    (-197281081526768653575929513067722970087208078938669132524964378753448) * X ^ 4 +
    (108070732687608432841512725690243747674149903830255901762119334026613) * X ^ 5 +
    (-20976362706687611006288260832340377717482508762461657577046239897605) * X ^ 6 +
    (-996407819809102001868196182184020171385194590554726319262105375849) * X ^ 7 +
    (1343552352843719390303235770234381572272556587270083674387737456218) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    (-215487818837421573540734575113427701215846181035008464692140389779) +
    (-15333729403598755340464896990978847860199118024685355239894206990) * X ^ 1 +
    (8306367487199336697701852157774066680381585922979476798575617454) * X ^ 2 +
    (-363703662681180702436259263553266344817991971130848506614007812) * X ^ 3 +
    (-144008615041190077448183096332392564191391576274451773765627155) * X ^ 4 +
    (10414203351632786095888772554651243382772476466405906401530273) * X ^ 5 +
    (1756107198248375448159798430410799108988780511495838080157657) * X ^ 6 +
    (-64602705106693846345830151690451664189406137752610590664353) * X ^ 7 +
    (-15822483790723578286991809258537542634491632943363975062731) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    (-794986354401376230090673987539344027773393887520887596848) +
    (-18030656856095445109625301368350021507265500073155284930) * X ^ 1 +
    (-202769595057820985638121700957578565391215007093988173) * X ^ 2 +
    (-1092834716869511817856771735072508842740851617161088) * X ^ 3 +
    (-2214941865719901004663315705894191002010016528758) * X ^ 4 +
    (1616552415780080910302526345667097121761706080) * X ^ 5 +
    (10114292584453722800686885657634573798873285) * X ^ 6 +
    (7573012524664999237274370798595640900882) * X ^ 7 +
    (979912610490829054314367125614993322) * X ^ 8
  )

 def recurrence1ShiftTerm3Row0Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    (9840957286243709943910952983872) +
    (778356111044345207808516) * X ^ 1
  )

 def recurrence1ShiftTerm3Row0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band0 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band1 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band2 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band3 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band4 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band5 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band6 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band7 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band8 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band9 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band10 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band11 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band12 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band13



































































































































































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band0
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band1
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band10
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band11
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band12
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band13
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band2
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band3
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band4
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band5
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band6
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band7
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band8
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row0Band9


