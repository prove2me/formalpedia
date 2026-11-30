-- Prove2me | Definitions.hex_57.hex_5e.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart3
-- name    : MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart3
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T08:32:49.584981+00:00
-- url     : https://prove2.me/theorems/575e448b-b0d3-4391-a556-d8a7f2416e8e
-- title:
--   Exact first-recurrence shift data: part 3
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



























































































 def recurrence1ShiftTerm5Row3Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (25632954676317418156731461186121064346324) * X ^ 1 +
    (-10812124020940708903604273499896375054002029) * X ^ 2 +
    (-19983017712825955420355440575803862267089859281) * X ^ 3 +
    (2711437696255441624354597120265890252212454552268) * X ^ 4 +
    (146666112158936670845735508542722747234971763430672) * X ^ 5 +
    (-12065757911286144532744572798180326895719861924116461) * X ^ 6 +
    (-328872964110149022587725986799913438227762508243244095) * X ^ 7 +
    (11677608784237978601332723808128955588055372249064439365) * X ^ 8
  )

 def recurrence1ShiftTerm5Row3Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (308570299764801986096013833443849706887793716837234313686) +
    (-2261235898419633110527463185248566751480915932995964465808) * X ^ 1 +
    (-180162279167757620313579012653379793863711747969273452974873) * X ^ 2 +
    (535445606457997395861509935588068904983422149332904172517078) * X ^ 3 +
    (25311460827511062078080147389155743812005841735382915777534990) * X ^ 4 +
    (380442199635932155983486914552946861694592513226923353118578523) * X ^ 5 +
    (-7144461739221314004751206269757183103651720307912557243617809418) * X ^ 6 +
    (-26854817397299670072237293091790431288413794281763576798917663803) * X ^ 7 +
    (198061141829747181122662199545565703211531741902705060137326610197) * X ^ 8
  )

 def recurrence1ShiftTerm5Row3Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (8059611348033992082306019565019891134745924920538227836879322312382) +
    (-30223575968821529668207598872806122697268689328596348508530992146621) * X ^ 1 +
    (-481176726521463271264662276282394354346190753380161324376970348410272) * X ^ 2 +
    (-131136137163832608923770865616920081257662411237966315492864194793936) * X ^ 3 +
    (36370430259338140999948156764368905893181810978590495707905611701062759) * X ^ 4 +
    (27792833314917602859611120795975813716069337745431080619466561428817834) * X ^ 5 +
    (-1702210622051881944619060159715688162654816520913180107065414679795531012) * X ^ 6 +
    (-3150526058039740199530388466340337864389116765527321464895894012833829307) * X ^ 7 +
    (71354349608692140480637144014764253795513362059905260222788042557490398816) * X ^ 8
  )

 def recurrence1ShiftTerm5Row3Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (147940908481380145116058946105096659160324292596442945984802468575037953675) +
    (-2507731957623189899707637455033209012222590578890823227709325610708886512020) * X ^ 1 +
    (-4988404558217490435378021803188007785149027141890122596143967191340229500432) * X ^ 2 +
    (76808837866167648275511221359745046525767261650992221509856847490205464462205) * X ^ 3 +
    ((1 * 10 ^ 77 +
      23603803552095365325235340832520004296857561926991067121157499875582847305434)) * X ^ 4 +
    -((20 * 10 ^ 77 +
      74435300516886481755893868232936188914384761567657659354122825712860546751302)) * X ^ 5 +
    -((19 * 10 ^ 77 +
      80199582335624471646043876884249354616206237703235252310983583671579185290227)) * X ^ 6 +
    ((485 * 10 ^ 77 +
      56445716093451480807375025425874639153952583772132384820289114664620889826478)) * X ^ 7 +
    ((83 * 10 ^ 77 +
      87023077408186684914532604275448331665278853848740637119635689671615994976090)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row3Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    -((9781 * 10 ^ 77 +
      14677548967046023022516130925286051013596226831339100034697236757314530535267)) +
    ((7155 * 10 ^ 77 +
      84123902561066412090108283146239497034466109025676990141848790147142673777176)) * X ^ 1 +
    ((164443 * 10 ^ 77 +
      80946387598648950405799437968818674956494266742540063253743567196330528136166)) * X ^ 2 +
    -((290685 * 10 ^ 77 +
      18141815759187233880251538446276645160424239873757293586098029170800383775477)) * X ^ 3 +
    -((2209749 * 10 ^ 77 +
      83504969360118659541155628256921560759901698262211130953200501241348484286496)) * X ^ 4 +
    ((6872799 * 10 ^ 77 +
      46262948768622767407965977608442875962227110683474101041077439525830033764209)) * X ^ 5 +
    ((21351153 * 10 ^ 77 +
      40895278065346273747197258808671833262276147271162625445583595594751287936787)) * X ^ 6 +
    -((116742198 * 10 ^ 77 +
      02531279356006548326637522669142413650422022692882179531396920290868329127189)) * X ^ 7 +
    -((92914472 * 10 ^ 77 +
      38481372166512307842764988729039739277856435708974722973695750087108528436139)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row3Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    ((1462596640 * 10 ^ 77 +
      92276740689563146928559961753962559366149543104724044527606321068160171123941)) +
    -((1257774010 * 10 ^ 77 +
      99434358436192633846265120837802482419139881122376113182816861770591785352028)) * X ^ 1 +
    -((12719558149 * 10 ^ 77 +
      17323168216648480846481547115973330286753218391584817680393409112042972459345)) * X ^ 2 +
    ((33100726982 * 10 ^ 77 +
      41624357255924356772276464388252865263963301809709715187328845408555053519166)) * X ^ 3 +
    ((56666782697 * 10 ^ 77 +
      70260661190040986885357919177582140416863219820809145575199859077523537301621)) * X ^ 4 +
    -((379828732517 * 10 ^ 77 +
      30858538223985831118591846302415410715941031999971289783258448144248135514234)) * X ^ 5 +
    ((249867776920 * 10 ^ 77 +
      77702121554902393697801893031134671276632499812469009817288191548839170182437)) * X ^ 6 +
    ((2359599994242 * 10 ^ 77 +
      85358600037679742473165546990750141089095309508498297866231034191100311455360)) * X ^ 7 +
    -((6354170477259 * 10 ^ 77 +
      03988658164773297881179620726266092610310015914517902995170375053363632765097)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row3Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    -((2817110509613 * 10 ^ 77 +
      18752160101351720255759227884198966178076985346617864400205837565388180543428)) +
    ((45003372241923 * 10 ^ 77 +
      88454258833464931045662669777586358279700025108756892249748048199781912756067)) * X ^ 1 +
    -((78024490457507 * 10 ^ 77 +
      38776812099250156719048260736387976555835493206076054225237091778088466858647)) * X ^ 2 +
    -((76194199595982 * 10 ^ 77 +
      56971034152951337243218270116141580520102762234100911464454659887128843588825)) * X ^ 3 +
    ((558152530550113 * 10 ^ 77 +
      86017792048221824055226005842887007275634309055447864198567461359778880031178)) * X ^ 4 +
    -((875327273900818 * 10 ^ 77 +
      44383099445107374016377052723516547299968324550974720526487055470364045423967)) * X ^ 5 +
    -((461682455706769 * 10 ^ 77 +
      75822497420651820526445559872107775507065169298013393660261281007626542719120)) * X ^ 6 +
    ((4534909825912179 * 10 ^ 77 +
      63793509939942878449451724701748054935315966729796276154947333641289470875778)) * X ^ 7 +
    -((8579376622477456 * 10 ^ 77 +
      14802850995829089658587826983070260878392363374347946136057603168858468424026)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row3Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    ((4297209442320181 * 10 ^ 77 +
      34352076331078612938867659763498572964138898089463721736666945284550659831009)) +
    ((16254652970456810 * 10 ^ 77 +
      29385219662836356660074638938204862550808105869036989587210199495636414095716)) * X ^ 1 +
    -((48020407388435392 * 10 ^ 77 +
      27511733049514164345721111263424117020685941574170090422314177597146993723162)) * X ^ 2 +
    ((66418375190151452 * 10 ^ 77 +
      94538360306940609076045366987528389300465666904979915450502584623200509140638)) * X ^ 3 +
    -((41119534287328917 * 10 ^ 77 +
      07091883268149512686741603314673117327052005342594704694049077659222982604020)) * X ^ 4 +
    -((34941645565255288 * 10 ^ 77 +
      83951650134347232984119438844580987981354932820157444929863537146098507738341)) * X ^ 5 +
    ((128820792404649392 * 10 ^ 77 +
      32542680795494762966669757411048677646796759197535533679470647771148531556959)) * X ^ 6 +
    -((185666273479718912 * 10 ^ 77 +
      48687622664805121666623475202829984453349571735706286009485991200983628079840)) * X ^ 7 +
    ((170019295323545806 * 10 ^ 77 +
      52935089169397945005172315490560326044298680392599691110301257251898753862568)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row3Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    -((92554581274911919 * 10 ^ 77 +
      40093468362868342100252134497546587735582590409494396537595589936908380505925)) +
    -((1428903769354071 * 10 ^ 77 +
      51423327289569275041815949837369516195860215686597195494920886591047819782146)) * X ^ 1 +
    ((67378483359525924 * 10 ^ 77 +
      04745830351250698060947138092613657754274500402754347922103351898285497306056)) * X ^ 2 +
    -((87705513574739585 * 10 ^ 77 +
      70275247435625396566409870141523105890004076838763466811608981419894066010138)) * X ^ 3 +
    ((72223566118553390 * 10 ^ 77 +
      77373584385112893752517399523283186421625051610512307980422633945246117549753)) * X ^ 4 +
    -((42148398709106676 * 10 ^ 77 +
      73970528661129438127175815355180218113717348758290702740061309546320663868706)) * X ^ 5 +
    ((15049265913551340 * 10 ^ 77 +
      44332077742630714439186841892616947116156385390703235567332361223813781415897)) * X ^ 6 +
    ((1090557668428835 * 10 ^ 77 +
      50769511005470811699577615527828598525683327242871035285615428874189660943295)) * X ^ 7 +
    -((6531782053726211 * 10 ^ 77 +
      49282860109286302383142448481092454729539551999206252623960081745982199417501)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row3Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    ((5618062551597208 * 10 ^ 77 +
      27886338631275557572081184901158856334434628806952243940908052443636482207280)) +
    -((2857258329191959 * 10 ^ 77 +
      88788037461052313403263264527955283550105806536968240720724905126955138145056)) * X ^ 1 +
    ((796576258288424 * 10 ^ 77 +
      72005227948592200789156275897726608467397327935636555325104265981770374919585)) * X ^ 2 +
    ((53389371873266 * 10 ^ 77 +
      20813507230264654556018237238688009968432372924255913955068031264006587105638)) * X ^ 3 +
    -((173944085969554 * 10 ^ 77 +
      81530067397301716884106826202884474587355893610459631674404190214625326591793)) * X ^ 4 +
    ((86107732057254 * 10 ^ 77 +
      43123821919816663610698095703762344191559491377064587430631897092625863490495)) * X ^ 5 +
    -((19156620458466 * 10 ^ 77 +
      79326950593424643841321931594950705504593383369827556018349251308624712900746)) * X ^ 6 +
    -((1079109678963 * 10 ^ 77 +
      50666166870035079757162575950972691035913222761044076044783720230275867877926)) * X ^ 7 +
    ((2068719901313 * 10 ^ 77 +
      43618753558758811274972328835174701188699284509361748134239783728952917733476)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row3Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    -((561594842846 * 10 ^ 77 +
      63904329054353874302643893286012620659654643192978482271842540134332407747707)) +
    ((23106880080 * 10 ^ 77 +
      04828654314017682885367465188717153393330196637527049754245068250247021121512)) * X ^ 1 +
    ((22277936515 * 10 ^ 77 +
      74454697701413227240393593936938038947349005196651052989150254260885668027075)) * X ^ 2 +
    -((4712770871 * 10 ^ 77 +
      87800814038507741368354881263897762973359604829317137287914631113624871396703)) * X ^ 3 +
    -((85854760 * 10 ^ 77 +
      95454841039270933233360038037932824150474098103248291584546338309004281052114)) * X ^ 4 +
    ((124961521 * 10 ^ 77 +
      92328835621369205995119910630419413471999974882383316582319397471584336713596)) * X ^ 5 +
    -((5256655 * 10 ^ 77 +
      24004947201683086049995370292726092185953710847583040974053798146706687068661)) * X ^ 6 +
    -((1755158 * 10 ^ 77 +
      61219889958484466138482613611886897878027673919014113617906517198712064674044)) * X ^ 7 +
    ((39466 * 10 ^ 77 +
      12170561058571160597007963996736767749233265766021707632083966838022580918999)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row3Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    ((16272 * 10 ^ 77 +
      33391957336906419719614759513589619909639088391293410739429468192165992352182)) +
    ((918 * 10 ^ 77 +
      59023130760584153331787512833011058760169849352024373039334118642956402811481)) * X ^ 1 +
    ((22 * 10 ^ 77 +
      71191616499636571024643961262882121937759091621521142131586708364931254550055)) * X ^ 2 +
    (27775740583423949128133628570650444197642641890825308585813870758066216975534) * X ^ 3 +
    (165375568600231042565333038181613958531515356383779416828554545162750331446) * X ^ 4 +
    (398918012677813161589923832319839940247469292260909622399701607897129432) * X ^ 5 +
    (-90098458106179862043790783933843036172271869100236466034914038469993) * X ^ 6 +
    (-1670714342556315057531386735023063278324390254775063334080363071965) * X ^ 7 +
    (-1646931118506795522609563486376282266149404140600889204748232402) * X ^ 8
  )

 def recurrence1ShiftTerm5Row3Band15 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 135 * (
    (-320958009987718091519392885092381903652333553107458798056855) +
    (-7104470137835664570188806568149061645483954465132687331) * X ^ 1 +
    (-3928345160106721406898559599698625144985169975082) * X ^ 2
  )

 def recurrence1ShiftTerm5Row3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band3 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band4 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band5 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band6 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band7 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band8 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band9 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band10 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band11 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band12 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band13 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band14 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band15

















































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ShiftExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band10
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band11
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band12
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band13
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band14
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band15
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band3
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band4
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band5
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band6
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band7
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band8
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row3Band9


