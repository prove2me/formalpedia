-- Prove2me | Definitions.hex_2a.hex_01.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart5
-- name    : MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart5
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:55:37.323981+00:00
-- url     : https://prove2.me/theorems/2a010459-1c4e-45fa-86a5-3f86ae91a8ea
-- title:
--   Exact first-recurrence ExceptionalTerm2 data: part 5
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for ExceptionalTerm2 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 2 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_6c.hex_4a.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart0
import Definitions.hex_01.hex_41.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm2ExactRowBandDataPart4
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section









































































































































































































 def recurrence1ExceptionalTerm2Row5Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (13601380324663877635165276) * X ^ 2 +
    (309147046952761696025133118892) * X ^ 3 +
    (-164636512397004158264936045944416) * X ^ 4 +
    (253496034388585146254615644420551816) * X ^ 5 +
    (-101143175522551484627429798880937114608) * X ^ 6 +
    (27925741744908501066066911349356823892370) * X ^ 7 +
    (-4671719301445491327778785603992292000128729) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (523495403056418473941074625958943458251834941) +
    (-39823968496477395834222189386701091231812595988) * X ^ 1 +
    (2088533655690381559016607510460025036980331191505) * X ^ 2 +
    (-76429052785219885880705823547504599358026285558794) * X ^ 3 +
    (2102226982243674456015280839690302236880536758623610) * X ^ 4 +
    (-63605154526835640833867247893651177383269754744407247) * X ^ 5 +
    (3131593426661155049832947562604104525723094829314741943) * X ^ 6 +
    (-167647271089864421712637898573196868662272333638572427801) * X ^ 7 +
    (7271051630031573603882552082605715368819472891245807598325) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    (-249951633905263335498903837702236626825601608408129586049762) +
    (6965754861231826245590323191437272853874521369595992232999071) * X ^ 1 +
    (-158432381549977218743830629187811607052387146173007383877204093) * X ^ 2 +
    (2866379463847072278183029705487649437126875770334716943154149908) * X ^ 3 +
    (-37373348810460929698307069999312937299150409734793334571682121013) * X ^ 4 +
    (199755956885691885458432619955800306230084871453784983266657456952) * X ^ 5 +
    (5994690576036745000522206920297023655275417208943009169624126674425) * X ^ 6 +
    (-240305878503806037976968606083921289573992130310371970586989488460908) * X ^ 7 +
    (5352862088257187878847522414668357673407730723459892613813770534571487) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    (-91235536314243746773030452439582002794859297299905872699521169159104729) +
    (1290962277814339894494401314941574453866886983625566235601189935959131091) * X ^ 1 +
    (-15705642618914337897244807719827418982272331964942869808148240383473678216) * X ^ 2 +
    (167449567309144892975617489769851157190880931743974016136515057634740922178) * X ^ 3 +
    (-1583421303110606766387439514317967633369175435394472615819496655511178692563) * X ^ 4 +
    (13389562499091215551333069955882275760395525668164517359249810476859307894777) * X ^ 5 +
    -((1 * 10 ^ 77 +
      01858757290773967514960852286117472950776291938948300822209352235807979808677)) * X ^ 6 +
    ((7 * 10 ^ 77 +
      00214063796245359683000888584856438878591883171253388758730487537477398618808)) * X ^ 7 +
    -((43 * 10 ^ 77 +
      63751400878929376408671143211578102272530916468670476491075869966254445569628)) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    ((247 * 10 ^ 77 +
      04130665515265829725866850475618672579974470731494077971499109693712997292805)) +
    -((1271 * 10 ^ 77 +
      47751743640098492508685994647748018233462806539018909827191424548624489760345)) * X ^ 1 +
    ((5945 * 10 ^ 77 +
      99736005039854104796347593791235704873052200159673545594144759798734128483174)) * X ^ 2 +
    -((25205 * 10 ^ 77 +
      96588157317334233034915238579522312709991618524092061575626006773211890457556)) * X ^ 3 +
    ((96377 * 10 ^ 77 +
      17212863766810577379556317338370202243980320900970853534010880135085027871002)) * X ^ 4 +
    -((329109 * 10 ^ 77 +
      26381660091503153074565849779807618310624287363149720873308460644967328713952)) * X ^ 5 +
    ((983347 * 10 ^ 77 +
      76928652494017112307782089561128822049686191798915100106271717971559642603282)) * X ^ 6 +
    -((2450514 * 10 ^ 77 +
      67549013771375071087181741623633968534272805887364818779780791548717572810642)) * X ^ 7 +
    ((4388742 * 10 ^ 77 +
      26525522366306444680855067580186709975689851625019713696588365274400018645926)) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    -((1213872 * 10 ^ 77 +
      44340499968740008033450200683330715119718797344274830813424247573417890578367)) +
    -((34028944 * 10 ^ 77 +
      16209527195122986542580080828749778887952494071575535729006576108359294469218)) * X ^ 1 +
    ((195873901 * 10 ^ 77 +
      95967152141775891990651966226884907005884320559708109362600981207894570054193)) * X ^ 2 +
    -((762663108 * 10 ^ 77 +
      07434193171957067239756814490433669890420456452435635321613091209762655118235)) * X ^ 3 +
    ((2481661744 * 10 ^ 77 +
      77541071580212824408834038494574206069173099869157967696040631593666152389973)) * X ^ 4 +
    -((7239749695 * 10 ^ 77 +
      29271302235155138468469331908923459008341135755700790302697163269206567422287)) * X ^ 5 +
    ((19013123038 * 10 ^ 77 +
      22727021565683093270828163231385212077797586861383522732049199584573430009686)) * X ^ 6 +
    -((41522452878 * 10 ^ 77 +
      01476080783883417468480266515233902010063557857084651496834115975757841503695)) * X ^ 7 +
    ((59495573282 * 10 ^ 77 +
      07212724598511354475501019988510379901412304716663065334628546762658132688141)) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    -((5343958079 * 10 ^ 77 +
      32094399834923430744496914108491412976697479057821111416812886792351683291198)) +
    -((87632695508 * 10 ^ 77 +
      78226398759122544457465737503253885965988139591496674321130395936102776394931)) * X ^ 1 +
    -((1014980624167 * 10 ^ 77 +
      96028239096313395784865677708701138198639779831515081649406607525035235546389)) * X ^ 2 +
    ((7964014090130 * 10 ^ 77 +
      62913827375134193667044711803179953683633641896253626752391368514911715874382)) * X ^ 3 +
    -((22497143732646 * 10 ^ 77 +
      52207834788266092935239833586709633532282571079621675168957006208318247200794)) * X ^ 4 +
    -((12475460998005 * 10 ^ 77 +
      36515103503877472982881600687344070163982060574053159851545424217749549732716)) * X ^ 5 +
    ((364547899397839 * 10 ^ 77 +
      35161740685932626262917705817368377523063981885020998252209166273555058898208)) * X ^ 6 +
    -((1463460975838648 * 10 ^ 77 +
      20407772038244035844106507759483649278079706544703031230859984286698728542721)) * X ^ 7 +
    ((1945434633324162 * 10 ^ 77 +
      63467707006117993759091049178333633701465192978716873819128314922008778061514)) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    ((8932204017657636 * 10 ^ 77 +
      55579696182081341060731833568722685677688502074588320196159596209815174746835)) +
    -((62171791056847759 * 10 ^ 77 +
      57492007157720584314838192825465158086261656586482995563794009290421164647233)) * X ^ 1 +
    ((177894119371186796 * 10 ^ 77 +
      93654418575378860296936045528810345340971048090343269704428599091114382114644)) * X ^ 2 +
    -((131499681454467962 * 10 ^ 77 +
      16379976029777752346027968781350313506908754933241852007064616423154777941035)) * X ^ 3 +
    -((1232328411394350772 * 10 ^ 77 +
      38251319792986241649434100365046912326575315105043755801091202713005660860726)) * X ^ 4 +
    ((6806131820951165862 * 10 ^ 77 +
      18471335898608267970390170346399392574468482416577028719901645623503333474282)) * X ^ 5 +
    -((18859751339416159220 * 10 ^ 77 +
      24124704379302274099135950557851268713264216670407694733542506257180987162618)) * X ^ 6 +
    ((22867478659889535287 * 10 ^ 77 +
      61465074872198815729991664043456389537537138996288961372787199557806604430895)) * X ^ 7 +
    ((61709242426743879242 * 10 ^ 77 +
      99401079857297540509357345365536883889166894579971201693962705581563339364358)) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    -((469318953539320952777 * 10 ^ 77 +
      74684063833013391334954342194580798340676339700889935598652750824517773066114)) +
    ((1617473970161255551184 * 10 ^ 77 +
      24376735333645569553147436824692122667973002586653465975342510281482722380701)) * X ^ 1 +
    -((3663286600464718614480 * 10 ^ 77 +
      30792404287423417755078956577221708053659336172490047887699395528638910869645)) * X ^ 2 +
    ((4508646209757641193275 * 10 ^ 77 +
      05817836929383583052499430752362891813654197009455304365533936961689141415439)) * X ^ 3 +
    ((5824161836679710902161 * 10 ^ 77 +
      94181778046224765738375049561441031125867899612300975881103319715702710395395)) * X ^ 4 +
    -((57427401172913610324874 * 10 ^ 77 +
      91252984470287827113588316247167063177381611315859136702205830938103416347101)) * X ^ 5 +
    ((222080366068518516608139 * 10 ^ 77 +
      36733763025371184995198250481250052870543291373277259913219449719722531498179)) * X ^ 6 +
    -((643978207403657246980926 * 10 ^ 77 +
      49035283338401922715666834657159768720269549555173010473646644136211059495791)) * X ^ 7 +
    ((1572864040102157835124578 * 10 ^ 77 +
      40451770271604374978461293488874978428340414811544738933162878676361398975158)) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    -((3383595462261656965053252 * 10 ^ 77 +
      60852911014066094081628646067846248107085826982874250826172708914619431830075)) +
    ((6558592265787860254096700 * 10 ^ 77 +
      24458472208151835967083912444756786140639788977218013622694951532974307009012)) * X ^ 1 +
    -((11610570818809118236995707 * 10 ^ 77 +
      66256464531531644731040012507826362580946585031419346783753394946162419926440)) * X ^ 2 +
    ((18938535101518973431601744 * 10 ^ 77 +
      22541487906573728534856203047912164503715933864177339690506446607088592719089)) * X ^ 3 +
    -((28639998267497693398230877 * 10 ^ 77 +
      66596377853287005866721070027251452583955026908910639955063303077494968738053)) * X ^ 4 +
    ((40336618637452891971316892 * 10 ^ 77 +
      73994416264023564956614470951329964425411801345610614973030289527731798679728)) * X ^ 5 +
    -((53090425696983690106837834 * 10 ^ 77 +
      04342937602713118532262653728692316635418883897476609670804118015545463169555)) * X ^ 6 +
    ((65475981171765279527794317 * 10 ^ 77 +
      47181443938711356160196653581991533195227606838435187621100173651069766796837)) * X ^ 7 +
    -((75825579241972704204656335 * 10 ^ 77 +
      69563141480744621329418538250682225268365132127109539991533162324967119036198)) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band15 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 135 * (
    ((82595615496398008340095306 * 10 ^ 77 +
      02724625329178316099966039973877594075558399796710845216822999044404883310108)) +
    -((84743909566245408763562335 * 10 ^ 77 +
      74989728025223926900531167562410655372633802629075734453012588280834368357180)) * X ^ 1 +
    ((81991076933969310820010614 * 10 ^ 77 +
      20213198638000898160946266543766752505771849488555152842777940507399754097042)) * X ^ 2 +
    -((74876257340884458278452426 * 10 ^ 77 +
      70781784602988415957372059483945230774732840352495596623024172217861308558027)) * X ^ 3 +
    ((64593396113531435419915199 * 10 ^ 77 +
      95848881444302617764900011308522539470575463943835515280060000942327110994416)) * X ^ 4 +
    -((52673690959314576875482323 * 10 ^ 77 +
      77547996267107976133597197644660095364788075276419918954289221814763881977474)) * X ^ 5 +
    ((40627091291165762787752464 * 10 ^ 77 +
      66391473339437151075553355641672757077657296560741637710819653148815706548758)) * X ^ 6 +
    -((29653605019948584958549308 * 10 ^ 77 +
      65884841167093471917070049026228521843565409136493184034959754105896580481138)) * X ^ 7 +
    ((20491729330844540197943722 * 10 ^ 77 +
      46981281018193566760437643444802244883780902546767828579629318115626911219598)) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band16 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 144 * (
    -((13412207776651919627207283 * 10 ^ 77 +
      14264247988218456665370928448440704824713448380455071260657742644680590426353)) +
    ((8317807865840276628709446 * 10 ^ 77 +
      78855258353105583893803693834440515570604100586024932459608218243592817807284)) * X ^ 1 +
    -((4889419007978042210614560 * 10 ^ 77 +
      60679119161441703264842949045717432302767558202293687733589760627663326954328)) * X ^ 2 +
    ((2725104082234527555698647 * 10 ^ 77 +
      59236251662935945041550005706906280138907306536879565953918672890117174740439)) * X ^ 3 +
    -((1440470431801745698414365 * 10 ^ 77 +
      80330453704401265248619078474595541583942484836104638101772502499533405254248)) * X ^ 4 +
    ((722289316995241359413423 * 10 ^ 77 +
      80164360017806476698801925062908010285626455342106552002842306774273013452598)) * X ^ 5 +
    -((343601230632941740763325 * 10 ^ 77 +
      65820038750786660662201775068922747346658152976274379979607748519036067452659)) * X ^ 6 +
    ((155071821986660814420291 * 10 ^ 77 +
      38015422042137003988952398399805944300014777635841699402278305378413983896559)) * X ^ 7 +
    -((66385785041603791995357 * 10 ^ 77 +
      03840992251545273891894688619166718942314034882012923694210805483307109631811)) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band17 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 153 * (
    ((26948020361215102246458 * 10 ^ 77 +
      38124652681481456672554915370489790351303699913295494641668698417507950358741)) +
    -((10366620993427798449643 * 10 ^ 77 +
      34033301136649581355278206505546843348142956744628511440660007415564263988870)) * X ^ 1 +
    ((3776162833157107564706 * 10 ^ 77 +
      33689011641545580699884022321086816081789835598407667346312056988185252589796)) * X ^ 2 +
    -((1301086049279671932498 * 10 ^ 77 +
      66376363353340878301101712941512150854000320518701759662850585900646674151979)) * X ^ 3 +
    ((423488724403994638831 * 10 ^ 77 +
      81817428559547733319606010056465749391109531980847309183756108819879134865183)) * X ^ 4 +
    -((130019868771078271553 * 10 ^ 77 +
      30462227378488427139200828630833486502083290565923581258988841066501679417540)) * X ^ 5 +
    ((37591676178396941162 * 10 ^ 77 +
      34072403228872604317340824350046865545965131686702380441841473273362704727684)) * X ^ 6 +
    -((10216913491799080527 * 10 ^ 77 +
      71285663210741704351613659769998848952560050906421115897562892915719370709958)) * X ^ 7 +
    ((2605504624218216748 * 10 ^ 77 +
      20387229117334263037260691604766887124535880820497488530743552249766256957992)) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band18 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 162 * (
    -((622269533501562273 * 10 ^ 77 +
      39475088688152765147162134595136235095413847078317290481994878602793999282484)) +
    ((138902374962331985 * 10 ^ 77 +
      60922495197019106415309066269426306294719101885708399281338468025628933495349)) * X ^ 1 +
    -((28915355024218653 * 10 ^ 77 +
      42502465404346020149168367839664961137284318655809875707016903327236730088134)) * X ^ 2 +
    ((5598757006926751 * 10 ^ 77 +
      99123274785505823165703790857867963661779164840483549322645967718371405197323)) * X ^ 3 +
    -((1004801243430310 * 10 ^ 77 +
      91152483725079981998535526492702640944545401236784648481447586509140354540299)) * X ^ 4 +
    ((166288144980715 * 10 ^ 77 +
      87810685914879799135277057744061032506543551645897557979528902332255336166183)) * X ^ 5 +
    -((25169049474165 * 10 ^ 77 +
      30975516661187808862732038557870082796100395308988799126295841966590603198140)) * X ^ 6 +
    ((3435178167904 * 10 ^ 77 +
      63274957058244883643619332707295157373788090399683861301101412025560833009642)) * X ^ 7 +
    -((411567922395 * 10 ^ 77 +
      05632427612313863721103054810246863478287591460554589603832966637364327640223)) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band19 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 171 * (
    ((40748039494 * 10 ^ 77 +
      31871115030250773242267801920919541757514758121214017274382224578189888265867)) +
    -((2738392755 * 10 ^ 77 +
      62387883819058146918871104363480449709473760080726119879239057715022429189525)) * X ^ 1 +
    -((32546457 * 10 ^ 77 +
      52957173997708458076515649040433451899061970444391058084242361673125377705862)) * X ^ 2 +
    ((50709005 * 10 ^ 77 +
      77799165870475521502492563062854968983713141982502569302358540687300749082839)) * X ^ 3 +
    -((10702909 * 10 ^ 77 +
      01060445637505040256569727813570195694210260460666782855908783472161092291446)) * X ^ 4 +
    ((1572599 * 10 ^ 77 +
      85257841942163838149349694092967351423052885007293305159161955670291751258390)) * X ^ 5 +
    -((184768 * 10 ^ 77 +
      56661045845249525004573054677683592799268136074735969139416845617751737324533)) * X ^ 6 +
    ((17974 * 10 ^ 77 +
      63414872544730664289595258728878047660433633295945008868075746180555894608902)) * X ^ 7 +
    -((1455 * 10 ^ 77 +
      09852847209478809997413929725284356994224197828283622285597518679324905966030)) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band20 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 180 * (
    ((97 * 10 ^ 77 +
      13775298816707145862775352057434618027068265994947417702599950846217853618231)) +
    -((5 * 10 ^ 77 +
      24692034538391760828587183534002163604788900893433355428280126492981805511620)) * X ^ 1 +
    (22282266974562676909954793571678019986139114528530946790684341104371031433981) * X ^ 2 +
    (-714067752672980336537908145583797885503321744939476643725884567717365958140) * X ^ 3 +
    (16267131398040614172958035738208480110469884438698627106919733055576985136) * X ^ 4 +
    (-239376487911879946786073029749336206049180548271537385025892352074286239) * X ^ 5 +
    (1857432556977246706287815239449472289628346793629204871267285208357453) * X ^ 6 +
    (-1895570476084932543796376623740084512541185133194115265995082606480) * X ^ 7 +
    (-68735232575840533362285411948550554079971105700293381322424320030) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band21 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 189 * (
    (340186237594287302697998156824659861631313899364083127107023700) +
    (97948755878664404027533860703621672844397548731133201970740) * X ^ 1 +
    (-3650485697965158110391977812250816456156415038303209593871) * X ^ 2 +
    (8109770524619828366917100813614527072615986005737857282) * X ^ 3 +
    (-6709208435289133311821914257207145592145238258135030) * X ^ 4 +
    (2050678101737190165437265212742013540929242107027) * X ^ 5 +
    (-191856523257037011788722459177688025072172126) * X ^ 6 +
    (4052393558029198751986796080212117288328) * X ^ 7 +
    (-11835687461949895462163863913050308) * X ^ 8
  )

 def recurrence1ExceptionalTerm2Row5Band22 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 198 * (
    (1742797052192664317227894257) +
    (-1529830740233474154) * X ^ 1
  )

 def recurrence1ExceptionalTerm2Row5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band5 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band6 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band7 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band8 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band9 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band10 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band11 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band12 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band13 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band14 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band15 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band16 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band17 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band18 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band19 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band20 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band21 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band22























































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band10
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band11
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band12
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band13
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band14
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band15
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band16
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band17
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band18
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band19
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band20
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band21
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band22
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band5
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band6
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band7
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band8
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm2Row5Band9


