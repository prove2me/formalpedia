-- Prove2me | Definitions.hex_32.hex_74.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart4
-- name    : MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart4
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T08:33:45.793447+00:00
-- url     : https://prove2.me/theorems/3274729f-bcec-4344-bd85-a0cdc9b15ca7
-- title:
--   Exact first-recurrence shift data: part 4
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the fifth shift-product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The original unsharded data publication timed out after 300 seconds; its actual failed job is retained. This genuinely changed package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All 175 values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original 33 shift-product row and band identities, normalized inner5 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_2e.hex_e8.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart1
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1ShiftExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

























































































































 def recurrence1ShiftTerm5Row4Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (-15546076138527761344007510848981100357244092532) * X ^ 1 +
    (6437291419502787639078341761565622595700957657141) * X ^ 2 +
    (12168674062399786570331601984977804036058116572781849) * X ^ 3 +
    (-1550203034981023644121664514410375178934399449192117166) * X ^ 4 +
    (-100517705457752268918023105180649612942521173179243305258) * X ^ 5 +
    (6487988143875698980054901325482953866927435180826804189495) * X ^ 6 +
    (246232325527172493287389855786651108343911522423185500238269) * X ^ 7 +
    (-4955430634816721225182431071329363269048388950799234418259908) * X ^ 8
  )

 def recurrence1ShiftTerm5Row4Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (-217272896810723785512320139696196372423426756636498593961841095) +
    (-486750042152005401076018521531741852916572645532878279107426387) * X ^ 1 +
    (98219261125223290928780085193024931966833629668051792951697550702) * X ^ 2 +
    (427425918094703255944695656163786878772030653499978999072396272974) * X ^ 3 +
    (-8620906448827144317893045762733228694616019787472978317602567724905) * X ^ 4 +
    (-286315385495360304744247404780109788376126596124686538432280465753795) * X ^ 5 +
    (1774547921267537846210390956634211243715312240672333245690841469364630) * X ^ 6 +
    (20522200233378649309452326763398260794595252886270574766769108137252919) * X ^ 7 +
    (112742817279919566433083228197167521125338681658715678871030661741123035) * X ^ 8
  )

 def recurrence1ShiftTerm5Row4Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (-3281317004306696080326484039486004582599734597805924810308633241374112082) +
    (-4917899261693296202778501234283721501412445538490048162208841393054787976) * X ^ 1 +
    (131351068065257931756225286076981077352553634482824734676910228430081354797) * X ^ 2 +
    (1031113120677114191787142103821851107949494701288197061263340490512002061330) * X ^ 3 +
    (-8028549292015973476780852797842360195735586887818364745353936242950942591695) * X ^ 4 +
    (-49568671038503018942308694581769438838938900019070857511595129466400528557621) * X ^ 5 +
    ((2 * 10 ^ 77 +
      68789373078038087693509914712130404863290057352389433626330372784095498684595)) * X ^ 6 +
    ((23 * 10 ^ 77 +
      37390096485755960454781093745344154086501311325604860234577651471133763116044)) * X ^ 7 +
    -((96 * 10 ^ 77 +
      07908208863935041127405902772954521776906531930539389267655669239437777092177)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row4Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    -((788 * 10 ^ 77 +
      74350132235779379793310777351870609425706456011197770745739284534346869638609)) +
    ((3006 * 10 ^ 77 +
      02576591122372180221786897292760633149043475916888775833657770045478208953554)) * X ^ 1 +
    ((21975 * 10 ^ 77 +
      97845653485620450990646908340829986476704221777710864075061580353884041100317)) * X ^ 2 +
    -((90049 * 10 ^ 77 +
      17354745356649331533636411350542544011115160528484378630676773851162700703350)) * X ^ 3 +
    -((487124 * 10 ^ 77 +
      57685636937229460606791536413262509576432775513789198785213500932828436693742)) * X ^ 4 +
    ((2440153 * 10 ^ 77 +
      99658481290117062167310459138863336260020074722073703812999994368077567553482)) * X ^ 5 +
    ((8247974 * 10 ^ 77 +
      34874967675039373700044440945789835901999563879091444377586514488207496128017)) * X ^ 6 +
    -((57408664 * 10 ^ 77 +
      72218666370191776362302634040996359461240408007491899195514202782309888981588)) * X ^ 7 +
    -((89250841 * 10 ^ 77 +
      61973685299831825543312763318141170380306243403122345195888004934847796945153)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row4Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    ((1123781193 * 10 ^ 77 +
      22921536588023406157080831918757314220634589016205999375473577807263913796450)) +
    -((33095890 * 10 ^ 77 +
      78350562463731378774994111890760878750923017107411077220151565007085795638650)) * X ^ 1 +
    -((17477067488 * 10 ^ 77 +
      22378027737277782124983655252033492637263628859206534638058384735418034236650)) * X ^ 2 +
    ((26823939735 * 10 ^ 77 +
      32827667745051125427461093023348368849692716581207493313895080717176833838480)) * X ^ 3 +
    ((199764197440 * 10 ^ 77 +
      44806597473092739875574264991900695582215201053221527070282817830627277796529)) * X ^ 4 +
    -((676645710754 * 10 ^ 77 +
      79081313720719509380191988116458248537255066481574528677564772011705655381063)) * X ^ 5 +
    -((1319149741213 * 10 ^ 77 +
      56211940989976335814218028264183327345942383759870084681204766002349386637937)) * X ^ 6 +
    ((10140153686476 * 10 ^ 77 +
      57467015057851584636059594934666420469677254902068648559329355066859131508422)) * X ^ 7 +
    -((3500254800660 * 10 ^ 77 +
      48359387241988197116500903584750280635790517512444935082457327400757171233409)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row4Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    -((98318068582690 * 10 ^ 77 +
      91480169212625619739412294894959787358333424447830124735825081213810593893906)) +
    ((214087975864954 * 10 ^ 77 +
      36408894771604572496414452250682235851789046233392010396496543569803505468692)) * X ^ 1 +
    ((502631910636175 * 10 ^ 77 +
      58373495398135325345223467741083733149969189387641212174135215873966553672058)) * X ^ 2 +
    -((2788202134422513 * 10 ^ 77 +
      97021042784183419238549553006597172447030361912849591660368977076362778421189)) * X ^ 3 +
    ((1209999152659985 * 10 ^ 77 +
      16593829083987159631073581783603296197671853551180218991271436234341222583661)) * X ^ 4 +
    ((18952638674984140 * 10 ^ 77 +
      12243722695094195975618864787031337387811553062925001955752269530757545319017)) * X ^ 5 +
    -((45192709191370470 * 10 ^ 77 +
      69610334230920182672604716800691010822307394369602316800096940116450856004927)) * X ^ 6 +
    -((40182598303320833 * 10 ^ 77 +
      04207496639067481736450464992998844163550213331401956363151800493055892640806)) * X ^ 7 +
    ((365316380235748188 * 10 ^ 77 +
      87599130348073845942833393423804974251942528255742054045477384690969169100622)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row4Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    -((479350552586172244 * 10 ^ 77 +
      64405382069549174135444306527133353079477278453788463011124761346253848851434)) +
    -((1099756366435533743 * 10 ^ 77 +
      43048867427905964495027530727926616496504393707380077725805988632274042372227)) * X ^ 1 +
    ((4732865792354208120 * 10 ^ 77 +
      35857669807128286861437391377070654565678071531217343974883182586521276052130)) * X ^ 2 +
    -((4113085489267860443 * 10 ^ 77 +
      63061323460939246609055353135706448061306065593892282427553524888381197416696)) * X ^ 3 +
    -((13640077584045649054 * 10 ^ 77 +
      57175767170876637863074587405619180389531110765035660944967002286523757579921)) * X ^ 4 +
    ((46142851962720604735 * 10 ^ 77 +
      46024706961096203736885982795224915738666007826526699724815430632667812887789)) * X ^ 5 +
    -((40814554518452147587 * 10 ^ 77 +
      71431488329374339873544139711685925133999841048444096830271657586300166550663)) * X ^ 6 +
    -((88886103784662202996 * 10 ^ 77 +
      83310947485248408949647796459097165814215450092954573757221912212995333053541)) * X ^ 7 +
    ((332249913136472728976 * 10 ^ 77 +
      20356380017095150763111025413263827091674597100388328182162564442492464070035)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row4Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    -((422157812002255715167 * 10 ^ 77 +
      13867099344658054734894383469531570160004752065059108340980320049962413711036)) +
    -((79613649471244016253 * 10 ^ 77 +
      95790585694833039375569856565040450883976457758774725977623924236045140216776)) * X ^ 1 +
    ((1299812339372423235297 * 10 ^ 77 +
      97621390548125563979076943557115645400682750088264295086528947188562645579102)) * X ^ 2 +
    -((2544266905185628085581 * 10 ^ 77 +
      59268152096904679216015691667530491983056206604332497590514373123778877894582)) * X ^ 3 +
    ((2489586064362865476037 * 10 ^ 77 +
      63722279614481616855908247293356430409995648468448580511989441133663783755557)) * X ^ 4 +
    -((278554253531460075620 * 10 ^ 77 +
      61418999957209321746295698935741691952165975602658245565207541955113481390841)) * X ^ 5 +
    -((3392546418318038446744 * 10 ^ 77 +
      30318827465353673983352775173936609708745709515537343812000193559496878623260)) * X ^ 6 +
    ((6449495850253895403510 * 10 ^ 77 +
      82018042417069612800552096541847992345498669849497008736876998833129534070573)) * X ^ 7 +
    -((6973610413816075956892 * 10 ^ 77 +
      20070249059092181822281558329232492474474349874322382347555240784795175324324)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row4Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    ((4704707507654287244265 * 10 ^ 77 +
      05462861107463944517459959112435771671623557986988715048887596198330874001417)) +
    -((1111002365762022427451 * 10 ^ 77 +
      71805173960960436353913235766354662654070089046507022376123800484798723056756)) * X ^ 1 +
    -((1883659344427897888104 * 10 ^ 77 +
      66082669738955420192912213314623811422866589405615747133416030401902448520700)) * X ^ 2 +
    ((3205673775101895007841 * 10 ^ 77 +
      00561944849097338306485083398222724507554268443645491141474380690299217846053)) * X ^ 3 +
    -((2961060804665469547495 * 10 ^ 77 +
      01781244299582567945385583781350856121335691842780853892523890174742272813749)) * X ^ 4 +
    ((1910470727779489665179 * 10 ^ 77 +
      01663644149105295758252765992799807543965293557921934663173352046134230298504)) * X ^ 5 +
    -((809201392180737105551 * 10 ^ 77 +
      48743614026405688017184805514133347088253921520038228829645353038937517742171)) * X ^ 6 +
    ((73231683167207336484 * 10 ^ 77 +
      05672985722603775885697491405939999984760557786799909444712897556392829427037)) * X ^ 7 +
    ((229624496488900264145 * 10 ^ 77 +
      70738524280389200069316765874054564132093627145460054685495538887520704178928)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row4Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    -((237800927075534850747 * 10 ^ 77 +
      35256696648752226720552099265241944317714611155932643314412820202409838487006)) +
    ((135105014567379953775 * 10 ^ 77 +
      91142889176547128905274200359216412799028279544240108111794702620060792172544)) * X ^ 1 +
    -((43956287668579521372 * 10 ^ 77 +
      43233048242664789370381298873508647148335550364267996160151867409800468626056)) * X ^ 2 +
    ((1188146285737629139 * 10 ^ 77 +
      06089948654915445804869810653568657296218777148621614201688393259047217325163)) * X ^ 3 +
    ((7343954717843130517 * 10 ^ 77 +
      66865442430409258173629634291602616165036262272488487158353249888503649980866)) * X ^ 4 +
    -((4206870834934354639 * 10 ^ 77 +
      44140314514489240161101955065067994315392501370725982906517982163888067239065)) * X ^ 5 +
    ((1073610635746790822 * 10 ^ 77 +
      37371099503823159853464419704554043016092733355816031210728639678673116998245)) * X ^ 6 +
    ((4533607720756794 * 10 ^ 77 +
      62438854077585396290766762580690985505393519304805112932081283269083967888130)) * X ^ 7 +
    -((98455609175210658 * 10 ^ 77 +
      60828382691555423364891429594955696600046718727556165094778708315192865879819)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row4Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    ((30305481129042969 * 10 ^ 77 +
      51638260766959261843596653664383141257234405028412846543281527395389227341052)) +
    -((1913631576238967 * 10 ^ 77 +
      98030401655351054374646001455220859096280225098437178859402836598138151467523)) * X ^ 1 +
    -((1095228956395025 * 10 ^ 77 +
      80332654634289894155539553868553817335609090102529549285313766879960242633755)) * X ^ 2 +
    ((263988079908593 * 10 ^ 77 +
      90638756073293674497390067451386979457942008689921139309196209414729539975335)) * X ^ 3 +
    ((929706069067 * 10 ^ 77 +
      78203857305262239758415567607585685606320070279270477903235415625614443689053)) * X ^ 4 +
    -((6787223004076 * 10 ^ 77 +
      14129822209932434158862985126987046829423248151415356640785432833345390150584)) * X ^ 5 +
    ((349153435227 * 10 ^ 77 +
      63398596852850420277488434749463217861302402518568892000746823776035083666932)) * X ^ 6 +
    ((96569239949 * 10 ^ 77 +
      16595357599901232194217178893575137433908146253303650816130903824333247120089)) * X ^ 7 +
    -((2746260141 * 10 ^ 77 +
      54050881274755704786840660859607449058220661177466531753547684768766548059444)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row4Band15 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 135 * (
    -((939924183 * 10 ^ 77 +
      37056253627573048892891853611534408694666372205543704443608380808862774898858)) +
    -((52107215 * 10 ^ 77 +
      38224151035102273384576152085055789811284301321841971649057406008328858439446)) * X ^ 1 +
    -((1279153 * 10 ^ 77 +
      27398059482800750492925172334977464884864920517794286944188681946768517804676)) * X ^ 2 +
    -((15587 * 10 ^ 77 +
      41377678811481862227028896629775954104893723568738245351003102757794068254724)) * X ^ 3 +
    -((92 * 10 ^ 77 +
      61885066139124292376575544537475062180006311286667102387625104369536670593858)) * X ^ 4 +
    (-22307757072550363288134397762792777232215547716091181221189973676443606089044) * X ^ 5 +
    (5092527696574425895442843234854386489261793346489355713255999116792851701) * X ^ 6 +
    (93492372871503098740227300566602680412312021629922688399577509182609518) * X ^ 7 +
    (92119780914762406514383781639267160275085262742996308893852361009003) * X ^ 8
  )

 def recurrence1ShiftTerm5Row4Band16 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 144 * (
    (17950756196573688619832252630503091349181356274183766890037283007) +
    (397338693233313398719366213787766293610570991375978055082765) * X ^ 1 +
    (219704356313252983755459251262035817005963847902828502) * X ^ 2
  )

 def recurrence1ShiftTerm5Row4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band4 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band5 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band6 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band7 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band8 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band9 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band10 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band11 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band12 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band13 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band14 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band15 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band16



















































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ShiftExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band10
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band11
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band12
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band13
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band14
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band15
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band16
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band4
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band5
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band6
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band7
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band8
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row4Band9


