-- Prove2me | Definitions.hex_40.hex_93.Def_MazurTransfer_Order49Recurrence1QuotientTerm4ExactRowBandDataPart0
-- name    : MazurTransfer_Order49Recurrence1QuotientTerm4ExactRowBandDataPart0
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:44:50.75072+00:00
-- url     : https://prove2.me/theorems/40931e10-e07c-4bbb-810e-8c474cd11b05
-- title:
--   Exact first-recurrence QuotientTerm4 data: part 0
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for QuotientTerm4 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 4 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

 def recurrence1QuotientTerm4Row0Band0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 0 * (
    (-35872) * X ^ 1 +
    (-43844712) * X ^ 2 +
    (296736040716) * X ^ 3 +
    (-75896455074942) * X ^ 4 +
    (-196909838417580695) * X ^ 5 +
    (40300925512612494572) * X ^ 6 +
    (5042263622098947713399) * X ^ 7 +
    (-1023040201643043816129083) * X ^ 8
  )

 def recurrence1QuotientTerm4Row0Band1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 9 * (
    (-39837767635058749576271553) +
    (6540572713929500236892634836) * X ^ 1 +
    (202909722974604227356488064931) * X ^ 2 +
    (-16903537420380336423089840509377) * X ^ 3 +
    (-598207807129286081162228203661273) * X ^ 4 +
    (18901379434428596207152568064801055) * X ^ 5 +
    (818612983015281735019379048746914909) * X ^ 6 +
    (-6199812213863979196814748884188223703) * X ^ 7 +
    (-524227264058625336299900068554015787362) * X ^ 8
  )

 def recurrence1QuotientTerm4Row0Band2 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 18 * (
    (-2942075461139133714604503293380628449666) +
    (167880351168957886728385170977591252692789) * X ^ 1 +
    (1580726893919201904420688080652525597321658) * X ^ 2 +
    (-11495922722165216807748849867665516281092784) * X ^ 3 +
    (-533565826147746008405920096491930446457001610) * X ^ 4 +
    (1169493391050499828623722268803002172476154239) * X ^ 5 +
    (39177333902799960780861793427486284864555889741) * X ^ 6 +
    (330135746924379627690856538329593450679280030357) * X ^ 7 +
    (-4490919404708340800613986242563947282178615873331) * X ^ 8
  )

 def recurrence1QuotientTerm4Row0Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (-21722891295993945689900185697904432236452947283366) +
    (127101590197072124885208940374495328460232436957827) * X ^ 1 +
    (2175157534361450761149028403039545406344006092122017) * X ^ 2 +
    (-5814465957064655408191008615681849963074498661656551) * X ^ 3 +
    (-94057019526552639854267039311042229010408188066901032) * X ^ 4 +
    (67415177258135248661419661079453336528276654611197712) * X ^ 5 +
    (3842381299920344484320586987642888157587220323009795622) * X ^ 6 +
    (-792392218752336637948651812692242604497873090104777328) * X ^ 7 +
    (-116980136800141229790878197775784843481281392699836340269) * X ^ 8
  )

 def recurrence1QuotientTerm4Row0Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (-3223964569426054323430183477616061799172676478825515030) +
    (3070895258645830479074639217397236563231119322579316342274) * X ^ 1 +
    (-746559464199216639346014746683713467489567479213057972111) * X ^ 2 +
    (-67312473475274959856127632116931352605693940470491246448887) * X ^ 3 +
    (54726947234106551805731907240091448106667825639273457018144) * X ^ 4 +
    (1228671762119625250886938173474417336332585448441565195114669) * X ^ 5 +
    (-2046356762352593192596589840212993337464839425794368902809255) * X ^ 6 +
    (-17828021654872798991137842241653423883542144283953369274672191) * X ^ 7 +
    (51187092498871936217862947509618068002688189240359131170836105) * X ^ 8
  )

 def recurrence1QuotientTerm4Row0Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (185375051503002743554475950608112318818361309570320464180045119) +
    (-920751188329000339631696806743950925288745679968743975160261283) * X ^ 1 +
    (-902874598261890623062397510467622295899095705789309585734396727) * X ^ 2 +
    (11838399496860466301254728028276573114831336276624175209799270794) * X ^ 3 +
    (-9963100558963293261901978991468251150324563482753311089709450311) * X ^ 4 +
    (-99422754469426901839686086651658882243652939795755600229820787216) * X ^ 5 +
    (271016804689756907907738880769776613397412854132762858085972692238) * X ^ 6 +
    (343887440345180430195862955032657775547408614160789099416579089256) * X ^ 7 +
    (-2833057408516960042831719237847281289949258181246934524608532812231) * X ^ 8
  )

 def recurrence1QuotientTerm4Row0Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (3109550162425566046849054944030608895627561481283776365508951921703) +
    (13239438346207655153023042443406390330498303486154874406075887245832) * X ^ 1 +
    (-47933905572003546166723518905625132964866901392035690871690313891560) * X ^ 2 +
    (23932529343679154022414949566159250889873381902958731435775654910759) * X ^ 3 +
    (213408732678875635667004060095666899919192036179322817176413168717190) * X ^ 4 +
    (-597883106878274515509467414873954171357248929955306499023341526351147) * X ^ 5 +
    (338434824369326579834963225783805575556780512210132892199870655854556) * X ^ 6 +
    (1829095847309413636925978674748899860231522560657971776705892500798671) * X ^ 7 +
    (-5535281368166165615864379874379834806110967235850470811060930671982869) * X ^ 8
  )

 def recurrence1QuotientTerm4Row0Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    (6080337892540807047268493603508063953874962897588650711735391777881550) +
    (4197214090229180617682224965117009653128485847783980752368857543424435) * X ^ 1 +
    (-27347477554274361921992501128948137186343342703593204779761033578206274) * X ^ 2 +
    (50146547524666508010818937049192365010534555943963592390243386912104330) * X ^ 3 +
    (-47037833640664232147511114417374169054696686867381718537580791117447932) * X ^ 4 +
    (859139328987477328914693397761903785800808792865409430797873925466011) * X ^ 5 +
    (75053121026119858917138181058745235961525162394942897903973013311924246) * X ^ 6 +
    (-138781213931696658143893076871118382475502538417724089885412781429271703) * X ^ 7 +
    (150050310229022256975266165471552344067569062221975391798869673796252482) * X ^ 8
  )

 def recurrence1QuotientTerm4Row0Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    (-102059859239512579830470079411798439427619941735315659654688605141259206) +
    (24841823735021180183403844636513851237528950136434728370665982225915841) * X ^ 1 +
    (40490656567575507148218287960755905077427342614924351138220059966167873) * X ^ 2 +
    (-70038816050144557031945905323152400395160779958659808482472503983811540) * X ^ 3 +
    (65336934234659620768060471230886486229342689746989180807762208989810401) * X ^ 4 +
    (-42626625686424412778460245591161096891749974785419402448210758728774370) * X ^ 5 +
    (18438027743733618477342002959569130057048535147694154081057591331061547) * X ^ 6 +
    (-2040597244350647860542536562128968611476134656088347074843482913472281) * X ^ 7 +
    (-4894889646754498477230843312287103561417669594300354559756997976673325) * X ^ 8
  )

 def recurrence1QuotientTerm4Row0Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    (5264737121345964253806266460220197109040822124492660941044283687022931) +
    (-3063558874112092524502208529655553697787009324186965495724371697296620) * X ^ 1 +
    (1031328893982930804226005646582330414937839707578400176319573769087452) * X ^ 2 +
    (-48378293371395909795100811381077832345879260185567088767958370569581) * X ^ 3 +
    (-161573467983401267016170777912546166741840353401171390715109587495723) * X ^ 4 +
    (96606784525742280782768965909669892549594091954925956474678487784798) * X ^ 5 +
    (-25598238882912824133705785367153685679638017994572261544851320196977) * X ^ 6 +
    (236677923573488314861041412731587605674201696291226760393408927374) * X ^ 7 +
    (2244247321636024259608032154880907056036165028372239160888806533023) * X ^ 8
  )

 def recurrence1QuotientTerm4Row0Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    (-718706141780155420717483749440433441520884686374333325249541912914) +
    (50207145342441952799061883657224003277187356948843192484382338357) * X ^ 1 +
    (25224392741111273035363415587159348492422583619269106562062414357) * X ^ 2 +
    (-6347605223308639292237043531989569040670475853237187990246504283) * X ^ 3 +
    (6750895074804482633959021285409565383870363457286184012790326) * X ^ 4 +
    (161776238424240601811064161139333638761985508007119735731734616) * X ^ 5 +
    (-8838817181702544913395005953560363871036924289757350383036421) * X ^ 6 +
    (-2312985483882482025930719195925924335768695679994914479158083) * X ^ 7 +
    (70545895912758667290908401461416794607328413503358982771604) * X ^ 8
  )

 def recurrence1QuotientTerm4Row0Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    (22894994117343873945824398071553457791415532976347625346938) +
    (1261915235672859988002614164465586142426485270959047821808) * X ^ 1 +
    (30906857942874016215809804210006588410730080966573853667) * X ^ 2 +
    (376186715176329416329213201912342701250459381202439936) * X ^ 3 +
    (2233803289416950885326064052231886062053833766135180) * X ^ 4 +
    (5377617395820249112366551141216620572637056839292) * X ^ 5 +
    (-1231845364833727287547518836556800925485624170) * X ^ 6 +
    (-22542791804023903488370943753910172755802819) * X ^ 7 +
    (-22208592828515121201519136978399472946987) * X ^ 8
  )

 def recurrence1QuotientTerm4Row0Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    (-4327499702752223385266842131100122580) +
    (-95788512074417308236930508369599) * X ^ 1 +
    (-52965270178478319922735350) * X ^ 2
  )

 def recurrence1QuotientTerm4Row0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band0 +
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band1 +
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band2 +
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band3 +
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band4 +
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band5 +
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band6 +
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band7 +
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band8 +
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band9 +
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band10 +
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band11 +
  MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band12

















































































































































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band0
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band1
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band10
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band11
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band12
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band2
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band3
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band4
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band5
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band6
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band7
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band8
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm4ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm4Row0Band9


