-- Prove2me | Definitions.hex_6d.hex_42.Def_MazurTransfer_Order49Recurrence1QuotientTerm5ExactRowBandDataPart3
-- name    : MazurTransfer_Order49Recurrence1QuotientTerm5ExactRowBandDataPart3
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T08:59:23.919981+00:00
-- url     : https://prove2.me/theorems/6d4256bf-2ec2-432d-8fb5-5c8998ee77b8
-- title:
--   Exact first-recurrence shift data: part 3
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for QuotientTerm5 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The original complete certificate proof timed out after 300 seconds; its actual failed job is retained. This genuinely changed package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original 33 shift-product row and band identities, normalized inner5 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_a6.hex_9a.Def_MazurTransfer_Order49Recurrence1QuotientTerm5ExactRowBandDataPart1
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section





















































































 def recurrence1QuotientTerm5Row3Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (-186106405494006618998239582011494012664) +
    (-105958379818298732576640713921677946910560) * X ^ 1 +
    (1354386197190763440806850743009043001767399832) * X ^ 2 +
    (-311410051256164070781497715944908394136134091283) * X ^ 3 +
    (-18131452891194987270140458284023862638435389094126) * X ^ 4 +
    (3632822115368968218996373297106501286675025872224779) * X ^ 5 +
    (18197629537794454353370160008314248274064997414582103) * X ^ 6 +
    (-5769265770272916552855225661750244427041544683827101585) * X ^ 7 +
    (-73377166955346772312401331743852094779649862489860703788) * X ^ 8
  )

 def recurrence1QuotientTerm5Row3Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (3761853813969667331095911525840002582777070676968108444837) +
    (52801706392867101542106426396528091978660155331378068132196) * X ^ 1 +
    (-580492921450544231170290861205921590084535666355055977699431) * X ^ 2 +
    (-24485673652961219483548270598427076642314528567147829373230643) * X ^ 3 +
    (66796252370857095860289967675518574827138510032937710087506384) * X ^ 4 +
    (3360289748707226870692040093355951128680547091844313100227259825) * X ^ 5 +
    (18586247193181214260911503748249919412772361857722328683033567752) * X ^ 6 +
    (-442813552699794962705881449630461898727648263551400472360755278329) * X ^ 7 +
    (-2443202518182245801012216781937928256669861565911294458815832556701) * X ^ 8
  )

 def recurrence1QuotientTerm5Row3Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (26079008213013979157821254393942826730977512528878563849786274535923) +
    (284726587296026500285807017833645851520285016156684449866607607838678) * X ^ 1 +
    (-1436386783087480678006990330209386749077838838114212224943098011114914) * X ^ 2 +
    (-18598052644961288346801021002658545773622869627536089981746675695446798) * X ^ 3 +
    (52906116563203130064669454559597245875392937124218783138738885766095434) * X ^ 4 +
    (982316420213200585628389380580293179501312863743316190795143526133234914) * X ^ 5 +
    (-1807501465622503489494350680454728621373780067709192805084239261628206029) * X ^ 6 +
    (-41162580551338904479036697077293971972449853895480792614451029043490639286) * X ^ 7 +
    (59692895212361980378380407693557711390900252245444333997182348685788663509) * X ^ 8
  )

 def recurrence1QuotientTerm5Row3Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (1441623466974924429019665959519298634013011202981250072176324084377079633346) +
    (-2097827871897760343817909259852803030411499563065241621422394770822551633630) * X ^ 1 +
    (-42721417491730500395308550082751846242963716545354853010356524730003867388766) * X ^ 2 +
    (74873779918366523536231457996863401305136915517408312034321059312079340203300) * X ^ 3 +
    ((10 * 10 ^ 77 +
      67859387899849953967892684016940574721500524510026017759280147489004552143591)) * X ^ 4 +
    -((24 * 10 ^ 77 +
      37662777425207139700826401789778191858431405596671678436338587922938782084785)) * X ^ 5 +
    -((222 * 10 ^ 77 +
      94085677325026369678724373140887939884413549803892430321768601468097604589811)) * X ^ 6 +
    ((685 * 10 ^ 77 +
      43501157260542020195202966973457077578408833546846165400904078167436625353739)) * X ^ 7 +
    ((3763 * 10 ^ 77 +
      55069930351424113400643900823191191279289679801443596845719174060924967688996)) * X ^ 8
  )

 def recurrence1QuotientTerm5Row3Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    -((16119 * 10 ^ 77 +
      73753674540861499135840712650856585313369572358996781876825870831667211447221)) +
    -((47758 * 10 ^ 77 +
      28603642159946908014199719612722152706674086690053096518671906176298277148869)) * X ^ 1 +
    ((311629 * 10 ^ 77 +
      55618613648766170694046675493303426341379143935196024975821636400898297149809)) * X ^ 2 +
    ((348330 * 10 ^ 77 +
      46244640911154139050929859254321039786396790604775992928365681006770493357993)) * X ^ 3 +
    -((4842362 * 10 ^ 77 +
      73423306658113433449477026289056149329757415437904394979340156660937567978474)) * X ^ 4 +
    ((1838328 * 10 ^ 77 +
      35506573956743417134285954205230478367358116262548124994744054760007317869444)) * X ^ 5 +
    ((57916154 * 10 ^ 77 +
      04223129374961563412037508504481527704008383863308357077112927641998632944319)) * X ^ 6 +
    -((107097060 * 10 ^ 77 +
      96144538976397561528090163031404674905603769682350592638262055269694341400091)) * X ^ 7 +
    -((476441423 * 10 ^ 77 +
      51529864132340671285859072433604331229921621870222549215229070276032350423986)) * X ^ 8
  )

 def recurrence1QuotientTerm5Row3Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    ((1885700682 * 10 ^ 77 +
      84276145473848643163395660651016465047526315547716715089120639263709432625823)) +
    ((1530730693 * 10 ^ 77 +
      08057488335048117234965180204108312133147751543590428646111934278864098178388)) * X ^ 1 +
    -((20153407155 * 10 ^ 77 +
      25337789748489616910976566923190355658865504409780673110924695411708852141166)) * X ^ 2 +
    ((22862672193 * 10 ^ 77 +
      03260498946981655520850460784089141217164997057343909830826283655641582414545)) * X ^ 3 +
    ((123430482257 * 10 ^ 77 +
      66672758212212057552844410275549097865134483849733894380975303906130002508035)) * X ^ 4 +
    -((412881197718 * 10 ^ 77 +
      75387604778266849453470459191899749533561607474849042921488775734073610357206)) * X ^ 5 +
    -((88084234273 * 10 ^ 77 +
      60744571029990616967482866710488979749987021096576968265153944018089287290058)) * X ^ 6 +
    ((2996652419543 * 10 ^ 77 +
      14369839777150138514506093084391669808698657242213054382285039965172681913978)) * X ^ 7 +
    -((5587140472393 * 10 ^ 77 +
      14430266880056248455477637889612004959847686570033802715060563924828887853693)) * X ^ 8
  )

 def recurrence1QuotientTerm5Row3Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    -((6245498943062 * 10 ^ 77 +
      34401730156626854681044458860528253667934893335827788137175701578370329476423)) +
    ((44438457811777 * 10 ^ 77 +
      88630794683923737913664956470885531955841128718571921758489675033841621233835)) * X ^ 1 +
    -((63135590385476 * 10 ^ 77 +
      84119807600503306868688771799628016837904911123433758903473188358015872563648)) * X ^ 2 +
    -((76838592095844 * 10 ^ 77 +
      05688566504789166065148551936704450495265750343925855555320381025067983363691)) * X ^ 3 +
    ((448388293255521 * 10 ^ 77 +
      71980981142522765367385152777535072142151929283769326522351379151616394587501)) * X ^ 4 +
    -((666572304945206 * 10 ^ 77 +
      08629476998235822989660252356208168223161120140020362244572219705073199064953)) * X ^ 5 +
    -((222381843926042 * 10 ^ 77 +
      12214225763279885097125899207945678557758352396977705927841496251695396983671)) * X ^ 6 +
    ((2746804910800612 * 10 ^ 77 +
      60236147546355325020033611076190491029009713333745329104381330873106416048754)) * X ^ 7 +
    -((5181638535827298 * 10 ^ 77 +
      56331879980347570118316848503789810628642496894938159782978911635604994946846)) * X ^ 8
  )

 def recurrence1QuotientTerm5Row3Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    ((3292933597781810 * 10 ^ 77 +
      85042411056596748940189068813022502384681378048202108334027348340920744890306)) +
    ((5911169234886431 * 10 ^ 77 +
      33266356464553370640952699362346917434655052592262101369035867542064834896812)) * X ^ 1 +
    -((18478871774711051 * 10 ^ 77 +
      97210001340245033374331942366460891128940433631884025099653151163966288452223)) * X ^ 2 +
    ((22968689298897306 * 10 ^ 77 +
      29768617074322379925905269767950023987659226676793718278668316608830802005110)) * X ^ 3 +
    -((9495595004697862 * 10 ^ 77 +
      10444103816960014077008549262273214533770166626001638814402429137458121485155)) * X ^ 4 +
    -((18343432660052580 * 10 ^ 77 +
      71101943160728335240708440520505210008431093091645933196138518434208416470730)) * X ^ 5 +
    ((42368225569310462 * 10 ^ 77 +
      85975944429078340260956340974857010359579295255628123013700436395422056390061)) * X ^ 6 +
    -((44132548836596131 * 10 ^ 77 +
      04735497000614155371043710047698029125911123900353014664537332456925667990796)) * X ^ 7 +
    ((21709812669336248 * 10 ^ 77 +
      74797979613006334326629940176439296512808532567197292645372626293292793617689)) * X ^ 8
  )

 def recurrence1QuotientTerm5Row3Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    ((8530354323853876 * 10 ^ 77 +
      35379837855513177083041650361668293753591683560486495141343356070891782994522)) +
    -((26891107141391370 * 10 ^ 77 +
      03925198167320319041567301425351440801064229360825442387218367054806312809631)) * X ^ 1 +
    ((26218847471183187 * 10 ^ 77 +
      55009354603320403420999709266249597439923764215702505315427884592576951938624)) * X ^ 2 +
    -((13952167721661981 * 10 ^ 77 +
      65524963866622751128280239674825190619966110514990821560015761929423431535819)) * X ^ 3 +
    ((1910484374128153 * 10 ^ 77 +
      56597209949211766681497614560174035748946406993898931260056002515330323803790)) * X ^ 4 +
    ((3652252961148475 * 10 ^ 77 +
      80574263250821063375559679959866471977323163451865843881894488337906167926666)) * X ^ 5 +
    -((3636635715247834 * 10 ^ 77 +
      92751796221404497473791698551167326766387657040456686551119463892622193124220)) * X ^ 6 +
    ((1709871287128592 * 10 ^ 77 +
      28982549287786001840265314469482663552019781483561697841049270753632707940925)) * X ^ 7 +
    -((306033966926874 * 10 ^ 77 +
      66483511416172869233688244747001754921691751855308494078051292638829976199578)) * X ^ 8
  )

 def recurrence1QuotientTerm5Row3Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    -((149783257854763 * 10 ^ 77 +
      39465329062015932042095483971827175891879335366028453316456713560541756527822)) +
    ((131017576582289 * 10 ^ 77 +
      90116313738450918293822272445494673022173800079083619127918484483513619770205)) * X ^ 1 +
    -((41920047100225 * 10 ^ 77 +
      50902111203537300262311484789569459840689134656746880930089108451604988629831)) * X ^ 2 +
    ((2536102578522 * 10 ^ 77 +
      54997208997352445465327660485736316516551506271230568673140075522128739134616)) * X ^ 3 +
    ((3067564396916 * 10 ^ 77 +
      59234108057608476326796554359952014927174553016178441554092750540607510309604)) * X ^ 4 +
    -((1155423878722 * 10 ^ 77 +
      48504983686596633366893193655131534873388120584149593010009988898496842412303)) * X ^ 5 +
    ((105103509812 * 10 ^ 77 +
      38891174592846511885482327740609169987306891768513601854346004035807882575589)) * X ^ 6 +
    ((38196032757 * 10 ^ 77 +
      69143282971330908188828504999326854378260790097796641499646759821764608793132)) * X ^ 7 +
    -((11047136686 * 10 ^ 77 +
      28348264141376144609235441229726242493362372698963524197074878936934834996550)) * X ^ 8
  )

 def recurrence1QuotientTerm5Row3Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    ((130062675 * 10 ^ 77 +
      57493931436470260611645340027086409556706139471064189310875016123550452373926)) +
    ((288314155 * 10 ^ 77 +
      18003833947340523776437465834330879268392558913348613269120923270062927165547)) * X ^ 1 +
    -((18067203 * 10 ^ 77 +
      71486403092216192994985369580449667756663606594244387383631450059692082164758)) * X ^ 2 +
    -((4425792 * 10 ^ 77 +
      53247875109269554302349068383581466284732284288577003570817350912265590977884)) * X ^ 3 +
    ((153344 * 10 ^ 77 +
      82923082359981064435174931151490892461795276921149238134785245627486370590942)) * X ^ 4 +
    ((48454 * 10 ^ 77 +
      79837837136987474853993514213129488987758369099105844003544890706816293365108)) * X ^ 5 +
    ((2791 * 10 ^ 77 +
      24718938480692898436366407078284828368493599466193280874377688773813635879017)) * X ^ 6 +
    ((72 * 10 ^ 77 +
      62697720135339953965500686764671442731192401100401586396846372835562202769959)) * X ^ 7 +
    (95517165010253021903406806043414755057681474091932769568979850178415287937382) * X ^ 8
  )

 def recurrence1QuotientTerm5Row3Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    (628482491437740604520072208444058116699519240058324505658535136195953884770) +
    (1794697718262641204426524498119540033811994744077527179389508592071090162) * X ^ 1 +
    (459915374161564599548642518101734750565457972572933854390089740014110) * X ^ 2 +
    (-6798498568656568041778389624680221644442785074914709631029234786484) * X ^ 3 +
    (-8990127596331308912906958916220535180292159042833006693125599912) * X ^ 4 +
    (-2488859786566728537614388432514550003520683071096599117967741) * X ^ 5 +
    (-93036530452888373636712165146575985230517880631207718310) * X ^ 6 +
    (-127146411298552589947919413829195714612829607900096) * X ^ 7
  )

 def recurrence1QuotientTerm5Row3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band3 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band4 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band5 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band6 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band7 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band8 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band9 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band10 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band11 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band12 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band13 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band14





































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band10
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band11
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band12
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band13
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band14
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band3
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band4
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band5
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band6
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band7
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band8
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row3Band9


