-- Prove2me | Definitions.hex_2e.hex_e8.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart1
-- name    : MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart1
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T08:30:59.731273+00:00
-- url     : https://prove2.me/theorems/2ee83c81-f0bc-436a-b998-1d6a868efbcd
-- title:
--   Exact first-recurrence shift data: part 1
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the fifth shift-product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The original unsharded data publication timed out after 300 seconds; its actual failed job is retained. This genuinely changed package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All 175 values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original 33 shift-product row and band identities, normalized inner5 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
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































 def recurrence1ShiftTerm5Row1Band1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 9 * (
    (550364962964739305176768) * X ^ 1 +
    (-244183745321490370448420768) * X ^ 2 +
    (-424458042877439032666681875108) * X ^ 3 +
    (67799449214290220286686767481736) * X ^ 4 +
    (2251679524549137063792270693474296) * X ^ 5 +
    (-375682987741678107134344170677502118) * X ^ 6 +
    (-4568525623870432726059293827704041563) * X ^ 7 +
    (610481661567869275372891651093130166740) * X ^ 8
  )

 def recurrence1ShiftTerm5Row1Band2 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 18 * (
    (9296640781607374432679741831850507602658) +
    (-368331678071497656458150300456811477926740) * X ^ 1 +
    (-10855124862521699240488764878531551774740337) * X ^ 2 +
    (93562745587873543573882288110438897925663325) * X ^ 3 +
    (4502655889346087284430483555977013792115273423) * X ^ 4 +
    (18812398847682710731511249088621550588635784340) * X ^ 5 +
    (-1089122127484159627211041418352032535702915581428) * X ^ 6 +
    (-12109924931555063846517563857950214521971125617898) * X ^ 7 +
    (123554118731159517693557490714220752709589647451850) * X ^ 8
  )

 def recurrence1ShiftTerm5Row1Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (2789093960330573642308986546766257991264642370379985) +
    (-853439111078054739377924715612544698502663388788332) * X ^ 1 +
    (-374530021892161464857771626648609260582201511935641821) * X ^ 2 +
    (-1707661548591844137875363893071513663346309492376979982) * X ^ 3 +
    (31412363471107859757104635836741887049322587278662678423) * X ^ 4 +
    (259385384821466262541092022936775287730625286690196538698) * X ^ 5 +
    (-1357277845382103710801385191207907200512326850615947878406) * X ^ 6 +
    (-26336177888618410982327190822512691456193052837042991438394) * X ^ 7 +
    (49341372503394074948299742553974417231246045619697994873155) * X ^ 8
  )

 def recurrence1ShiftTerm5Row1Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (1429910887767485692368273218285862575618991535512734052874836) +
    (1740096271523883031840103385169178438886034215417160098305339) * X ^ 1 +
    (-75953084836927025243761994113602336683257256147452319360160140) * X ^ 2 +
    (-126690126145560247020473622889048590060905496622726899910402751) * X ^ 3 +
    (2684327861532317706882430288807389643439415144879974880128693882) * X ^ 4 +
    (7757827241252599427422147311837526734038804377567457066801526120) * X ^ 5 +
    (-90050534406836935287024871857314967941545425137799615298018054410) * X ^ 6 +
    (-255082601948377547642744663061122139016514225207624618886033721663) * X ^ 7 +
    (2490782661323259933628720160207255689340929753391052996310277926984) * X ^ 8
  )

 def recurrence1ShiftTerm5Row1Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (6626454974630668975364359137986802167595713003281958777975981857899) +
    (-62504714088553390547882533669573830383694553569999310947988931903646) * X ^ 1 +
    (-121041434932448524931195337273974818779697159345600143295485683100827) * X ^ 2 +
    (1369545459443168915443200366924969599997014657061580819568292367174790) * X ^ 3 +
    (1338174378396828444434003622872050782957058480775658717836752998875893) * X ^ 4 +
    (-25760693716650147077253006542159524995293711386661794413225005274831474) * X ^ 5 +
    (3422464540509544663084796900064511683236279534408979079884647248336247) * X ^ 6 +
    (396895899780695339558785058222048430604292540956129887352005785463351357) * X ^ 7 +
    (-539278969597435781728580651512392428333005685755035495470321770939992623) * X ^ 8
  )

 def recurrence1ShiftTerm5Row1Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (-4646810440768274587527375753304510988205367563916298002274884925662505759) +
    (13498798509390204267334633213916477021262835915250080699711741154009571205) * X ^ 1 +
    (34104335366125571718529041077978263666642266795552560659496620799306264506) * X ^ 2 +
    (-203946331492915460823856545215350776631011372493025556169219541903700340805) * X ^ 3 +
    (-3853411008042624405948475004846591022190913083312682787397947662566286065) * X ^ 4 +
    (1967793722861810314470547340738334968090606697881220875732455266801897510959) * X ^ 5 +
    (-3605748599946315117003673847433000950554325797013401023981430152125250195202) * X ^ 6 +
    (-9594988035728647688961620392152066326168209618719801522684695870744412484279) * X ^ 7 +
    (47208972137445128185508969109178861452184400931933160873480232997437877893601) * X ^ 8
  )

 def recurrence1ShiftTerm5Row1Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    (-26011351579727656546016153621002748443005606032903212030835386842317329488348) +
    -((2 * 10 ^ 77 +
      66918340545715666076197099464067875251811358462906601456898956220452743251523)) * X ^ 1 +
    ((7 * 10 ^ 77 +
      34512161322214701535525115330160959691383855935922898892891489197797375667576)) * X ^ 2 +
    (-28627223398697881101693502611515253269015326475847657212783781809303459550510) * X ^ 3 +
    -((39 * 10 ^ 77 +
      45223006373300694666737366825208454225887585725254354294628945858822245392495)) * X ^ 4 +
    ((90 * 10 ^ 77 +
      08414392765294915222740878481664547405818332591517190181343042898980935434307)) * X ^ 5 +
    -((20 * 10 ^ 77 +
      92647248936926058195130487101203712478265123735525531068503157442849449610264)) * X ^ 6 +
    -((337 * 10 ^ 77 +
      89139037789843986122648532762266835571913555343152478166646485397165678953338)) * X ^ 7 +
    ((860 * 10 ^ 77 +
      49595344528776227080481285453502504477527058709054899685814771092266663209518)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row1Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    -((779 * 10 ^ 77 +
      21659539290136024085628855998713386526319006555432230497127829062490258251385)) +
    -((983 * 10 ^ 77 +
      39153335229577415939778528380847278662601111554253540129485878634837337275708)) * X ^ 1 +
    ((4486 * 10 ^ 77 +
      64659122382745003086242658141558489915520126159024229754347081070242318983214)) * X ^ 2 +
    -((7518 * 10 ^ 77 +
      11145546478286411115640456059935045622083653548936867046234770014592306214631)) * X ^ 3 +
    ((6351 * 10 ^ 77 +
      66026727652481141973616673549595890196363871396293129709427784550729307499519)) * X ^ 4 +
    ((1083 * 10 ^ 77 +
      09361896414927815728633287074120382554733281403585903438316866968935558145995)) * X ^ 5 +
    -((12279 * 10 ^ 77 +
      07648134772813041695514471433446483356396987910166701443018903548604603728628)) * X ^ 6 +
    ((20949 * 10 ^ 77 +
      00582975077423030569166811269272021845448065821638450104244653075291513688691)) * X ^ 7 +
    -((21621 * 10 ^ 77 +
      45078088948893349070000554863528501892371834713855283622112916675510843417176)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row1Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    ((13928 * 10 ^ 77 +
      19740028697632396268023268844115520756583240038835932390408227971593335872730)) +
    -((2578 * 10 ^ 77 +
      74702587365558842943327633094053248549380638716240227154508711109253961872772)) * X ^ 1 +
    -((6565 * 10 ^ 77 +
      38938044326613650469928789930377873313220478030966698270147549265613074430499)) * X ^ 2 +
    ((10378 * 10 ^ 77 +
      49284041910738012332735287611067267775834836323778598119822604281573841176347)) * X ^ 3 +
    -((9355 * 10 ^ 77 +
      83004822276045987648756628062618371490888358272622707649271985687497421603570)) * X ^ 4 +
    ((5934 * 10 ^ 77 +
      66313916802187685386520814279670375975858338287899336552969153992945718230044)) * X ^ 5 +
    -((2458 * 10 ^ 77 +
      39848322297711429509809221953407045692201970772469100721789400345994392082730)) * X ^ 6 +
    ((177 * 10 ^ 77 +
      65140352149413047480967346505472046974228304363778238671228867599379976565033)) * X ^ 7 +
    ((739 * 10 ^ 77 +
      71851380574361692243096683889456521203729473406682232443736477195638332513979)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row1Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    -((747 * 10 ^ 77 +
      32284327900962523854018353578801495715835238456755705737698156100870010780780)) +
    ((420 * 10 ^ 77 +
      63243788320800160413062225183268370716089602247684221916303231265562424872607)) * X ^ 1 +
    -((135 * 10 ^ 77 +
      83099712843327147175552108894916560070929696944356079241349797666229108829394)) * X ^ 2 +
    ((3 * 10 ^ 77 +
      18423180124689110937391799124296100000989645931336896536126056531558793170730)) * X ^ 3 +
    ((23 * 10 ^ 77 +
      00506814226076096265448153761947106035792071132011323363700927251046107406165)) * X ^ 4 +
    -((13 * 10 ^ 77 +
      12288227341562711816657425379067558709639787105758059911673457800983422891703)) * X ^ 5 +
    ((3 * 10 ^ 77 +
      34655439750028258014619415928147132495561882978927150127375317884877128653197)) * X ^ 6 +
    (1414108053529473791952422916133554870096580498030045742682407468613524769619) * X ^ 7 +
    (-30732562397922836447565746828083655815559488635750007237643346728016176834506) * X ^ 8
  )

 def recurrence1ShiftTerm5Row1Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    (9476923711519192359460932039820548066716257690781005344926375158088434528670) +
    (-603237590171294956410902189227018316378981333218852236721105141247142031029) * X ^ 1 +
    (-341952332527955109992833623376495817668739347254817407251540918339453143488) * X ^ 2 +
    (82772113311411982799298979181925598336063843391917647026839715585767997741) * X ^ 3 +
    (247510770101461261106426573098210454503984056620992683363516638868580261) * X ^ 4 +
    (-2127168016731365764331370144193200951227486145262613903901810825286614121) * X ^ 5 +
    (110368015946750424042590398596299587055798590213898214007218653720460446) * X ^ 6 +
    (30293828497322516432623613570154893695946006683585542592292825041421064) * X ^ 7 +
    (-871158214204297210882477600182536818676176205158833709657512280762795) * X ^ 8
  )

 def recurrence1ShiftTerm5Row1Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    (-295702886344462845231192156345012374358323961899533494334484573358671) +
    (-16379440914365368550886926637969099666552155635484928236325228183794) * X ^ 1 +
    (-401962476240588709383354804652158089543409251820384963981145972345) * X ^ 2 +
    (-4897438505556601600039496978280764032489518757174812136182679380) * X ^ 3 +
    (-29097550091223354522362725610042559676818065928222597012225026) * X ^ 4 +
    (-70078518373646826997403858246319822316325799444752316451350) * X ^ 5 +
    (16005153823830463915373861449448204423601111907382198485) * X ^ 6 +
    (293709625014180976017733844566104808173676016071513858) * X ^ 7 +
    (289391998654493524627709599586577687367716060274593) * X ^ 8
  )

 def recurrence1ShiftTerm5Row1Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    (56391616318889254194406063144788551905402489816) +
    (1248223701844160891583509179203863242142226) * X ^ 1 +
    (690192487977798740350097170326119052) * X ^ 2
  )

 def recurrence1ShiftTerm5Row1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band1 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band2 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band3 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band4 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band5 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band6 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band7 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band8 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band9 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band10 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band11 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band12 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band13













































































































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ShiftExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band1
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band10
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band11
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band12
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band13
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band2
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band3
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band4
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band5
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band6
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band7
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band8
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row1Band9


