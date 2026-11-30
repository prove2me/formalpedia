-- Prove2me | Definitions.hex_9b.hex_3d.Def_MazurTransfer_Order49Recurrence1ShiftTerm3ExactRowBandDataPart9
-- name    : MazurTransfer_Order49Recurrence1ShiftTerm3ExactRowBandDataPart9
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:58:48.555795+00:00
-- url     : https://prove2.me/theorems/9b3d0f30-16ab-4f64-a920-0068b53558b8
-- title:
--   Exact first-recurrence ShiftTerm3 data: part 9
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for ShiftTerm3 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 3 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_98.hex_38.Def_MazurTransfer_Order49Recurrence1ShiftTerm3ExactRowBandDataPart1
import Definitions.hex_d8.hex_59.Def_MazurTransfer_Order49Recurrence1ShiftTerm3ExactRowBandDataPart2
import Definitions.hex_f1.hex_77.Def_MazurTransfer_Order49Recurrence1ShiftTerm3ExactRowBandDataPart4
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

































































































































































































































































































 def recurrence1ShiftTerm3Row9Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    (344417285078813229259622805774634552774008464) * X ^ 2 +
    (-1478004417558246912371311114034602083757675673199) * X ^ 3 +
    (94194131466674447458238403600067115397667882593807) * X ^ 4 +
    (57983764149948313852306777431359370218751352828891403) * X ^ 5 +
    (-5146798321176729034080053976199514125872057602141852453) * X ^ 6 +
    (130599024080222068468060335352882054212647861309223014160) * X ^ 7 +
    (4239403533623027887358512482735857211825896826475625315214) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    (-353744963694210993711169643490095136906926896754531425210827) +
    (-3581568472513131966370180288844412645279451876705006891299905) * X ^ 1 +
    (264021434730091484335252024419076169360267617087376759944520127) * X ^ 2 +
    (3540601227708917711798537614531399853957255323064117492352630480) * X ^ 3 +
    (-82953668816603839159721177805404411672261798875247364864173610402) * X ^ 4 +
    (-1276736107099677336616630696917544434166623027937035013788692353602) * X ^ 5 +
    (8044564134083385153154987302620303646158292296695624098642531825488) * X ^ 6 +
    (306450296993652942948144037730575170412413145974435866916789419841331) * X ^ 7 +
    (-850410241052287984732972325757944570105282886554267484945517719155769) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    (-28576351392864183018116267701831957841387489305506234875733237437447397) +
    (-73833321843259587326140991516389586677407327809234185055945511543572421) * X ^ 1 +
    (3116285225947502215105399079337766441422849078223472425601291258884835202) * X ^ 2 +
    (3492139945997715013026603462873989762694339859742663833279205127253434459) * X ^ 3 +
    (-159654159834305424076699897035532618408070663076228229087755113893770155430) * X ^ 4 +
    (-570840404273702148677042228155364013614564884988577055661736313344244745376) * X ^ 5 +
    (9607810862002902321901835203175901829204229473317935003899903310035708222420) * X ^ 6 +
    (21635771959383544647962481226497555430816359934918756337260877124480620299882) * X ^ 7 +
    -((3 * 10 ^ 77 +
      84430211825826486870064880262235692241485924001180168496068784441868844589676)) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    -((8 * 10 ^ 77 +
      73018191403685697973991713032884051427616715216739218932297133667213867248899)) +
    ((146 * 10 ^ 77 +
      18310112880716111085274553867141585257960599828019563057636301295950838733228)) * X ^ 1 +
    ((178 * 10 ^ 77 +
      82508264092614042643079784771315317152906162695366012176238317292893034634551)) * X ^ 2 +
    -((4471 * 10 ^ 77 +
      22999679487088075794682628454502698846287382503197374058701072243406784011174)) * X ^ 3 +
    -((977 * 10 ^ 77 +
      34957120318184901872593730307988211399014375612716574214704816159624991247708)) * X ^ 4 +
    ((115031 * 10 ^ 77 +
      59039018296284443534340217268078727255637060220655182176900059312921978693850)) * X ^ 5 +
    -((114154 * 10 ^ 77 +
      49214502531123672171414888018428128393431428722069463184264692535357513948114)) * X ^ 6 +
    -((2343751 * 10 ^ 77 +
      10286703669400198681615233260002386120297664308011397551690723647505498916565)) * X ^ 7 +
    ((5608834 * 10 ^ 77 +
      78891960764630671495307304170174498720711692513087015994566835211392633530118)) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    ((35165626 * 10 ^ 77 +
      75162825664912281181811015322950021128793567062439183631315662309712927414194)) +
    -((154333992 * 10 ^ 77 +
      96331076865003109841194208330213343852546152259523165844581019955875210249575)) * X ^ 1 +
    -((301511973 * 10 ^ 77 +
      26671414270133106135201929456703964245745888678873971045315701801021809448208)) * X ^ 2 +
    ((2863454088 * 10 ^ 77 +
      22820756130697624089861482168107328881692271889218886270916315376164211348484)) * X ^ 3 +
    -((1199660953 * 10 ^ 77 +
      81546035904355978155055039157031543864982791658395317340129690609378310300406)) * X ^ 4 +
    -((35064707862 * 10 ^ 77 +
      44282945679731947166016073177262757178655830246459466035104175381131179307535)) * X ^ 5 +
    ((86453012250 * 10 ^ 77 +
      01143493317819738477720198843349147691204592320718903303218616368510561920723)) * X ^ 6 +
    ((217041142256 * 10 ^ 77 +
      19991850355808495375620295054708098691832371266770411175157385254290172328712)) * X ^ 7 +
    -((1396294900705 * 10 ^ 77 +
      28448830576378825928652475366225498941095436206583014628126359060512772942114)) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    ((968262429702 * 10 ^ 77 +
      43499989766819355746094742240625197739582553162233289860117430575740360013713)) +
    ((10804777133590 * 10 ^ 77 +
      21009384427744987770987484314640643372426985026576866160697109162076322412927)) * X ^ 1 +
    -((33891579443039 * 10 ^ 77 +
      36747217075623231324019937555796024045965133522955121062686958356012936334546)) * X ^ 2 +
    -((6773649539717 * 10 ^ 77 +
      98291291104938295428807654205193790062607856719448077504066059943230337807647)) * X ^ 3 +
    ((275205385049352 * 10 ^ 77 +
      67725083950490034149753038320329332348591061990863471735764645923739036791664)) * X ^ 4 +
    -((636251613446172 * 10 ^ 77 +
      17558812475276985495218002350063682589393619766975163748950851796774931455441)) * X ^ 5 +
    -((225268640061138 * 10 ^ 77 +
      07651336386389993008078340095951619562906629948252627205699197272955212306903)) * X ^ 6 +
    ((4519399697123433 * 10 ^ 77 +
      69823185561761260887001787807923619051909727604167258088322253769802913057366)) * X ^ 7 +
    -((10359690003626116 * 10 ^ 77 +
      38869429665930843431117399620264293377222281728000903159587412840730888524492)) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band15 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 135 * (
    ((2734701598842829 * 10 ^ 77 +
      88264129556181854076733449747911677829836548934766132792781706586120865286740)) +
    ((44221119437819711 * 10 ^ 77 +
      59601557304867806678512179121319547639256959523229232499047226499969836792412)) * X ^ 1 +
    -((128442216659446116 * 10 ^ 77 +
      23985269373375261448324767637587228045231009190405818558394379360563402047671)) * X ^ 2 +
    ((150664449328675334 * 10 ^ 77 +
      59487283401138354965987773780922939051690201429210085137801766082189898663331)) * X ^ 3 +
    ((100183927328471444 * 10 ^ 77 +
      48686710786132477538982617502482965032920954229927746622887544781181236616266)) * X ^ 4 +
    -((783798420800557047 * 10 ^ 77 +
      15032696732695868644574643066529340223083408863034248003785620789112622045409)) * X ^ 5 +
    ((1682570794642414552 * 10 ^ 77 +
      23395945267221201799523922223892871102398130747452968447032429131359093137415)) * X ^ 6 +
    -((2011647565626935493 * 10 ^ 77 +
      76443370014794093135423546571444777605909853452963729378202693947454054877556)) * X ^ 7 +
    ((768699068066415829 * 10 ^ 77 +
      76758269859106213062098479522109972803121909968969991013128853221377560994091)) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band16 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 144 * (
    ((2373961678555205723 * 10 ^ 77 +
      35920088814105049699282570353104669135831137023399841338711830226901143852698)) +
    -((6328086508564402018 * 10 ^ 77 +
      05284166992353310415394103759843305187799518510382028812760346114121699041862)) * X ^ 1 +
    ((8895968989465647263 * 10 ^ 77 +
      55845508377193545461897366276650587041398457190697732283553096966090846746514)) * X ^ 2 +
    -((8220380187165938163 * 10 ^ 77 +
      77075000097991862349898339403570615363820714070131819255461038176234519119734)) * X ^ 3 +
    ((4281798181324556435 * 10 ^ 77 +
      98151910909834573911717826691340927852867854454480035977563238629460953998276)) * X ^ 4 +
    ((928136907586986933 * 10 ^ 77 +
      39451665101671094837515791208792524975068041960171773537421516652666524956546)) * X ^ 5 +
    -((4802080796770123008 * 10 ^ 77 +
      15366213669091127889605950058873586075995010022511320623615689078923212541330)) * X ^ 6 +
    ((5884939741592562129 * 10 ^ 77 +
      94253739659775330636977058483179231511757192903322401751779625911808238613562)) * X ^ 7 +
    -((4560729845306305836 * 10 ^ 77 +
      68110396733023174689315499071018099029849689136016899701939500495411913797186)) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band17 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 153 * (
    ((2322743590477628284 * 10 ^ 77 +
      30929490084745246546776153917193489842679229340498269605947314725203204853675)) +
    -((523563620411004825 * 10 ^ 77 +
      08148277248133671914868121402159429399573297077542388490169998669167017445292)) * X ^ 1 +
    -((331260306516072977 * 10 ^ 77 +
      71525995302411100195394541258340549586965509825958245574435614253254280761881)) * X ^ 2 +
    ((458859332702661191 * 10 ^ 77 +
      71054499280066208523530323756197695613061430697713404415620581205670014042095)) * X ^ 3 +
    -((293236372683208416 * 10 ^ 77 +
      11379869459593264285395935022801212511409853839079932876937297884305414679946)) * X ^ 4 +
    ((123646425003029856 * 10 ^ 77 +
      66163673642025377253747092238631561561056574920371222130636002062845154767308)) * X ^ 5 +
    -((34474780889297223 * 10 ^ 77 +
      40958307035890868581832791027441952060465851136541764771960491985525818644347)) * X ^ 6 +
    ((4470877477461370 * 10 ^ 77 +
      48235918158106199615313023943723833187335373237947192349103876183397910635763)) * X ^ 7 +
    ((1560761747280837 * 10 ^ 77 +
      50498708694313201293872617108753344117658818557351481354594497167869626971885)) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band18 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 162 * (
    -((1697341814932932 * 10 ^ 77 +
      72809507308061932460203159454145166786417188196412654251212978268372027767103)) +
    ((1061079738312453 * 10 ^ 77 +
      31075356112620818486478641016116942017465265220965446216842452191353119578562)) * X ^ 1 +
    -((498213184026640 * 10 ^ 77 +
      95995415019949579703117222370648191866143841655781520395161762531252845938281)) * X ^ 2 +
    ((151039202317962 * 10 ^ 77 +
      37987929392431068089523691513654696697761085797285918753917669307669753137676)) * X ^ 3 +
    -((12973209925042 * 10 ^ 77 +
      96330073980154930007853523820343359246956696928330642122538360746628312558334)) * X ^ 4 +
    -((11724546816722 * 10 ^ 77 +
      93575375524343090809577777635755890081627444504841295600358450798372109682660)) * X ^ 5 +
    ((5899134908056 * 10 ^ 77 +
      38697764211758381152313135926705752546909981755263723978671368629565119300431)) * X ^ 6 +
    -((1035391825244 * 10 ^ 77 +
      30173497863578824358642968123089771513038663208911229099038195884390907713974)) * X ^ 7 +
    -((99254405548 * 10 ^ 77 +
      83181462177226153446484125174053946016165621846618819927497003723550097465354)) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band19 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 171 * (
    ((80019542131 * 10 ^ 77 +
      76172050660691724701025109889061993031772713913675674187144998734810645413786)) +
    -((10701946426 * 10 ^ 77 +
      13566427279755587496003616214991112247411920585514959127573841381077942398360)) * X ^ 1 +
    -((1454788623 * 10 ^ 77 +
      28912637942930892147265662718751647317136650020099860698183665407766620476082)) * X ^ 2 +
    ((521928578 * 10 ^ 77 +
      21623391029625205647178981351753850674585351597359628935075803244787150993288)) * X ^ 3 +
    -((6346189 * 10 ^ 77 +
      35778112092303738857440082127574092196269547167837434484792259853700490239772)) * X ^ 4 +
    -((11582225 * 10 ^ 77 +
      81701765948422257245531443690492770529314493664652537566669909802591617063762)) * X ^ 5 +
    ((503392 * 10 ^ 77 +
      58356439523240808186863064304653635492678833508709758119438098277109466790711)) * X ^ 6 +
    ((181120 * 10 ^ 77 +
      42041464715998100412342251266348623181337971194862743934771456229648292658712)) * X ^ 7 +
    -((3938 * 10 ^ 77 +
      00557529011381456980831897705515536308867456672017413000268957164818130358156)) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band20 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 180 * (
    -((2142 * 10 ^ 77 +
      52760771218649507932692347700180460558047565369433483323641656549504767558883)) +
    -((84 * 10 ^ 77 +
      66896103846038128873666194504052191649821165848167736625447888519658532718356)) * X ^ 1 +
    ((9 * 10 ^ 77 +
      40968885875149938511492943979454469308750411547083946345817783716748690114807)) * X ^ 2 +
    ((1 * 10 ^ 77 +
      25433924459557658023971155904721220900641483460668413320072309685362524455668)) * X ^ 3 +
    (7099324061168952325510611271740487528555509729644640221030962288342160750118) * X ^ 4 +
    (246077542486202239180839383192823892344703948898765517242479001154351584913) * X ^ 5 +
    (5722420473246429460084496182548942160546943371036125558683925538180290019) * X ^ 6 +
    (92218398198540689526170600497394554872985627631406403712501739830105263) * X ^ 7 +
    (1037242280341089315225273682133828357734275992836487485785715320025454) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band21 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 189 * (
    (8048113160357306697766281642779358646933536847262215168101899633458) +
    (41544337885993947964913366298999713385616417610168738333713574333) * X ^ 1 +
    (130555847336564211954068604660001972134246253974999056292564610) * X ^ 2 +
    (184882659058024785434864939501805966553142002835902561602684) * X ^ 3 +
    (-163750743512357216618992172847847991947113174981229074441) * X ^ 4 +
    (-994651540255153075376945899836241454310413328029552117) * X ^ 5 +
    (-1307381101705313497009201348026212565158783207791086) * X ^ 6 +
    (-626579517604308030395112942408979255462147139992) * X ^ 7 +
    (-72610153278349188994678061635818534833493471) * X ^ 8
  )

 def recurrence1ShiftTerm3Row9Band22 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 198 * (
    (-722123377447597914516816918226208875638) +
    (-57110847673566510191460407231217) * X ^ 1
  )

 def recurrence1ShiftTerm3Row9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band9 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band10 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band11 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band12 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band13 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band14 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band15 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band16 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band17 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band18 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band19 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band20 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band21 +
  MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band22



































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band10
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band11
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band12
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band13
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band14
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band15
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band16
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band17
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band18
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band19
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band20
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band21
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band22
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm3Row9Band9


