-- Prove2me | Definitions.hex_05.hex_50.Def_MazurTransfer_Order49Recurrence1QuotientTerm2ExactRowBandDataPart1
-- name    : MazurTransfer_Order49Recurrence1QuotientTerm2ExactRowBandDataPart1
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:45:07.231411+00:00
-- url     : https://prove2.me/theorems/0550b77d-07aa-4339-8d54-469c190ad72d
-- title:
--   Exact first-recurrence QuotientTerm2 data: part 1
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for QuotientTerm2 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 2 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

































 def recurrence1QuotientTerm2Row1Band1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 9 * (
    (-287718318780420073729192) * X ^ 2 +
    (1242137462888759230061512220) * X ^ 3 +
    (-110426333170935687540427976817) * X ^ 4 +
    (-47329763525445528500185430087625) * X ^ 5 +
    (5614119118249695504951580756361075) * X ^ 6 +
    (-183922376954810735375346144499660358) * X ^ 7 +
    (-4033189438286375100026307068870633830) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band2 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 18 * (
    (468329636826232420900121844748411417842) +
    (-1567254176340145056301272817635380005091) * X ^ 1 +
    (-536260457182348334843618329521594652840682) * X ^ 2 +
    (236291835958823702452326223313858094830452) * X ^ 3 +
    (357862380721091782045046910405124333575207063) * X ^ 4 +
    (2026723725563861689484557353468438148727929674) * X ^ 5 +
    (-125349192047071786936174337230809817315735197081) * X ^ 6 +
    (-1586349897155715765800844537279145330652567918218) * X ^ 7 +
    (24495722876543839923650375110713248055021948780251) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (523772055564730395843794602885926385460200250538965) +
    (-2003850826256742550229341828470695530137204338323669) * X ^ 1 +
    (-101111246220126178333700265412122304686985289286968860) * X ^ 2 +
    (-188735353692938074670741065267077624845220671185965274) * X ^ 3 +
    (12977727748866696195161845021844545730460070130854728230) * X ^ 4 +
    (67072337798697909383899248236186315508085433972081417592) * X ^ 5 +
    (-1139286377519089420279621762806944496429691775942219534688) * X ^ 6 +
    (-8799724219073961487338882642346811008079474685854799895609) * X ^ 7 +
    (69599582491209358111511591987641459852417754897094756106556) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (822094826916413950372134893958348064158321415760024472308391) +
    (-4094948148059344867216719768314380615604013233229540843594644) * X ^ 1 +
    (-48040706594690222742017046969893353764435930516116155421025149) * X ^ 2 +
    (153825739990924816098780866851929609731992761763343158132108650) * X ^ 3 +
    (2635315732530280569478423052748124352327666498740487746485767539) * X ^ 4 +
    (-7602647227387784775709864873741485545591368697379382949219471721) * X ^ 5 +
    (-102037584635675229318841544218122530376378356460004007508789245679) * X ^ 6 +
    (285487061121638974008729167787206226126769710549317848993795863253) * X ^ 7 +
    (3510240849769292100852933353482946051372193528541450433337808092645) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (-11570408910612709767744295724996232918336332685449556679250260473538) +
    (-93142083727917538206681237161365218529837779203758535596638189367572) * X ^ 1 +
    (394302558464226307930299466353591936922954081054921594402756422642110) * X ^ 2 +
    (1943576284662905240219073373292849891845618223123578280216872522133321) * X ^ 3 +
    (-11495786684262790138064891931921149692577538786008131830500426108377135) * X ^ 4 +
    (-27165534322333918954030209381295275995778575342135811992659152271780984) * X ^ 5 +
    (269400056818057253627218790912300617147325584239145123795650101347933027) * X ^ 6 +
    (102029730217340029909585725653041182710070514640335342533437464342263820) * X ^ 7 +
    (-4871516167084199103727443630065036021725139834697118818891407960888434487) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (6665524391724091312219477346527687674774943915591575539022345125765135409) +
    (62169544843223037112066132177486971448709971707075409195155395320934796370) * X ^ 1 +
    (-211993854613939303009125736928522985666530399583391781525400554700983841194) * X ^ 2 +
    (-411336032788524099819091151707532007508379154428567968889976607542722164526) * X ^ 3 +
    (3480541610837184735492368269738723582454581341169654276651595378896260127130) * X ^ 4 +
    (-2541679376284930108687774042969990307298349522985745170065009657544396566034) * X ^ 5 +
    (-32524988004656572524019298482747653216990916711961438971193499932216302692366) * X ^ 6 +
    (98814169865506579081746426904573672767056214644177676848747200867647546965502) * X ^ 7 +
    (85497084523941858064699358121466230683367169174997738405716297454615705935674) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    -((10 * 10 ^ 77 +
      89917422891255622926262355115580853552161365592832704867919042773846139046997)) +
    ((18 * 10 ^ 77 +
      93346218289563324528603131304784924746794300122907872619369109032513617173793)) * X ^ 1 +
    ((39 * 10 ^ 77 +
      77274846274388927531815265405979055320977894803787236521126151525681580006932)) * X ^ 2 +
    -((238 * 10 ^ 77 +
      75105923987606191923949859130005290994028659609412513402673335989033307013019)) * X ^ 3 +
    ((327 * 10 ^ 77 +
      46799709443226209765440654471567509877242550542459076062382036808035748652902)) * X ^ 4 +
    ((704 * 10 ^ 77 +
      17161067368968765433352314172845445940664555490538040656155378662907186455113)) * X ^ 5 +
    -((3790 * 10 ^ 77 +
      92050005087007242691430543804380688336904033662563693467036616754844540874918)) * X ^ 6 +
    ((5935 * 10 ^ 77 +
      22959034542850301255919170175498235501978881448487100581340141697558062911412)) * X ^ 7 +
    ((4162 * 10 ^ 77 +
      53224135963613750835325444749905569350491761144563808147624596278096048021469)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    -((39596 * 10 ^ 77 +
      20924053511279573547217151450892687491262233870919605494280853236163552432614)) +
    ((86005 * 10 ^ 77 +
      62139094479315235671341906036808610799355872434873233301585997949867996884352)) * X ^ 1 +
    -((64809 * 10 ^ 77 +
      77298668029041812860367100109930151005496225583908616654433830059068234774527)) * X ^ 2 +
    -((151086 * 10 ^ 77 +
      09896677150495184957490190810941310416973443669479415606814368620589811117399)) * X ^ 3 +
    ((610641 * 10 ^ 77 +
      58314233385302972877423006491988902301443888882477163634405263991325850083979)) * X ^ 4 +
    -((1098016 * 10 ^ 77 +
      83021869829176604954104052738085685231102470166969597132620576434657851242224)) * X ^ 5 +
    ((1090439 * 10 ^ 77 +
      66507137768961599478701525803307974804116233836338724356623951597361328637309)) * X ^ 6 +
    -((56448 * 10 ^ 77 +
      60597253755403037856224501673967838226372040541470052968748721687982613887724)) * X ^ 7 +
    -((2006751 * 10 ^ 77 +
      60650200656196243000983145567732868503455147047498274045556200278550310663958)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    ((4262645 * 10 ^ 77 +
      20119485591887585751619496941543160137171191628971730540472468413162740167485)) +
    -((5394470 * 10 ^ 77 +
      59842712123364245360613756371751261059372772183785798514230249300772055600594)) * X ^ 1 +
    ((4515689 * 10 ^ 77 +
      66154450683422062195345744139348492823959434508979974641959374173789297810933)) * X ^ 2 +
    -((1905900 * 10 ^ 77 +
      21356752748443979652101243106977564994022788460892030872725051810269758629275)) * X ^ 3 +
    -((1113622 * 10 ^ 77 +
      78295250756805688201899165235374800290309801689171145802755806948465356614829)) * X ^ 4 +
    ((3100374 * 10 ^ 77 +
      68398275033341966763716804985719792519879484110149168802839186861818616813091)) * X ^ 5 +
    -((3424679 * 10 ^ 77 +
      19348473113452903364231434320523700213876458884514321459487729819399207606637)) * X ^ 6 +
    ((2484016 * 10 ^ 77 +
      02996341162816584362033084256931739782177805184548377874210852504281394709324)) * X ^ 7 +
    -((1175620 * 10 ^ 77 +
      48818248323046133315874348076546845208475111932581725190996898330068889508837)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    ((207052 * 10 ^ 77 +
      88250409984294168703985435804001215712688352877051942691299418861372646997037)) +
    ((215513 * 10 ^ 77 +
      43039373052937925496763973480391754609828030904722356279271061150993254689123)) * X ^ 1 +
    -((255089 * 10 ^ 77 +
      46093062670863456917931741091294725498792923466352616673042483656330516980590)) * X ^ 2 +
    ((155431 * 10 ^ 77 +
      10383730941268728333851854596486998862368735382967158496726448589663936705118)) * X ^ 3 +
    -((63915 * 10 ^ 77 +
      27001516894967786813976902687589547433055449326539577247884700130802576651208)) * X ^ 4 +
    ((17619 * 10 ^ 77 +
      00139523684562980661567480780889555389633431031934291032355833702138648592489)) * X ^ 5 +
    -((2267 * 10 ^ 77 +
      02892192172124121637103312016481360773752589268736749178076030961192699645078)) * X ^ 6 +
    -((855 * 10 ^ 77 +
      42385816077712121584612373043404321033659314393052618000680629137269973099844)) * X ^ 7 +
    ((930 * 10 ^ 77 +
      83815907208611454125520243830361119383505202503437371543993878391892967126834)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    -((572 * 10 ^ 77 +
      30576872371776234328238263111124255762593291781254283014302302395618567706807)) +
    ((259 * 10 ^ 77 +
      03180664485437792716181227796377740356529440911509265336947702805805426805779)) * X ^ 1 +
    -((75 * 10 ^ 77 +
      25672329273446133805805816042611603128808061409152918042813927128265322398414)) * X ^ 2 +
    ((5 * 10 ^ 77 +
      90367246511886129360415257173767461242304909539595595271409515281356592392827)) * X ^ 3 +
    ((5 * 10 ^ 77 +
      76388997839088568257310257584616077750514977348300450330158382009015788437183)) * X ^ 4 +
    -((2 * 10 ^ 77 +
      82431661582517259416975953335644620072877058041137602405890721396973459508128)) * X ^ 5 +
    (50367162973527021522813863120861426136163538045492749495311439784740035466053) * X ^ 6 +
    (3616951185741041280432228960053448008899460932941921926964738464748601304487) * X ^ 7 +
    (-3470903518209247394440049749318057865203073409401055488503354427787423635913) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    (512471197818579609215504963436251272830155152866706011590892866566820385866) +
    (44804097124712424075692682453501637868454977137990810516991164574946359824) * X ^ 1 +
    (-20595685651033877060314543072136483924786929487793240950885322811709301504) * X ^ 2 +
    (759072168247094087456464180234731344429673234636727503271697849166361293) * X ^ 3 +
    (360692404256191422855143194315660946091676773392936902355807352545447064) * X ^ 4 +
    (-23835974637285701363806184516553094177270104851821736348314130000210198) * X ^ 5 +
    (-4342267004781748753597469430519100364018313271919581334012349894285239) * X ^ 6 +
    (143373265828250801288616269631106203036827710168872664360181930704794) * X ^ 7 +
    (37881369298939274529320041019233450445495582149771330233890935022840) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    (1922957044753562431304759198805241293047713201596152616334463362102) +
    (43798146782119927545703364523478805032263384270202199726898140375) * X ^ 1 +
    (493608746309630457121497609153187288147574102989586030212778457) * X ^ 2 +
    (2663610700728457720011751364843185942863021989926403904521148) * X ^ 3 +
    (5404028319308864384958196269599711060418759501157095726680) * X ^ 4 +
    (-3933974367874488119919299596100649218033436249154633482) * X ^ 5 +
    (-24663535810832470837922203812807629959523611117819075) * X ^ 6 +
    (-18470860232404647070978003898096134295574011800146) * X ^ 7 +
    (-2390148012213942421980580609324634849471259039) * X ^ 8
  )

 def recurrence1QuotientTerm2Row1Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    (-24003600073050687719496588372658695640788) +
    (-1898529665580261401433285257197200) * X ^ 1
  )

 def recurrence1QuotientTerm2Row1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band1 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band2 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band3 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band4 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band5 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band6 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band7 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band8 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band9 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band10 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band11 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band12 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band13 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band14









































































































































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band1
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band10
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band11
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band12
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band13
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band14
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band2
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band3
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band4
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band5
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band6
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band7
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band8
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row1Band9


