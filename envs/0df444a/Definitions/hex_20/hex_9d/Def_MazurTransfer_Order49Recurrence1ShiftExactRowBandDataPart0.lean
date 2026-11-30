-- Prove2me | Definitions.hex_20.hex_9d.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart0
-- name    : MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart0
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T08:30:32.723005+00:00
-- url     : https://prove2.me/theorems/209d61b1-0767-4bb3-a62c-81b31b1e61e2
-- title:
--   Exact first-recurrence shift data: part 0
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

 def recurrence1ShiftTerm5Row0Band0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 0 * (
    (2717304) * X ^ 1 +
    (68018706) * X ^ 2 +
    (-5563044121886) * X ^ 3 +
    (742432185200702) * X ^ 4 +
    (2397841334831124114) * X ^ 5 +
    (-449192802142834687049) * X ^ 6 +
    (-28731300349156459804137) * X ^ 7 +
    (6795116119251038057563897) * X ^ 8
  )

 def recurrence1ShiftTerm5Row0Band1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 9 * (
    (169950200289769767250174589) +
    (-33396164691791236267419413590) * X ^ 1 +
    (-731583951383840669612982237429) * X ^ 2 +
    (70392238287642425620931732469534) * X ^ 3 +
    (1965840606585601888447851208401880) * X ^ 4 +
    (-66924343102657275671295636227388700) * X ^ 5 +
    (-2545815861564261274231969103798655640) * X ^ 6 +
    (20969608754314785466338944351318331628) * X ^ 7 +
    (1557570368950735767387273162804277833469) * X ^ 8
  )

 def recurrence1ShiftTerm5Row0Band2 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 18 * (
    (7286211158417348108588969072133001476825) +
    (-473329458033121917437283196172531726255760) * X ^ 1 +
    (-4462876181500088618340798001564381900363892) * X ^ 2 +
    (36857669506029595820773906034188263909037831) * X ^ 3 +
    (1430240602133414816904208879489072134789250627) * X ^ 4 +
    (-3255461033180932812506774155002384517273812215) * X ^ 5 +
    (-110323751697095516147780294488062093923435811993) * X ^ 6 +
    (-842134941358530345648668105952043859587153584940) * X ^ 7 +
    (12177166400127169416035938777129757523564805449926) * X ^ 8
  )

 def recurrence1ShiftTerm5Row0Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (57680274311994802125182267043293077345728565816287) +
    (-362073365522632185606498093360195686653402290887333) * X ^ 1 +
    (-5750636992672962995460510977601261657073288723502282) * X ^ 2 +
    (16346979569915942702256302233076225576897695271220996) * X ^ 3 +
    (250312321590924493451134774904065230386352397040439286) * X ^ 4 +
    (-217381763089677934441897885315616111571545324978575170) * X ^ 5 +
    (-10213351245009535490384046113315447222579044749282902501) * X ^ 6 +
    (3269544960345637814645822817028894748155260144538594795) * X ^ 7 +
    (310807668712523763852792061764276154380433810835128444072) * X ^ 8
  )

 def recurrence1ShiftTerm5Row0Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (-23013499639211807106965827826312273102229131914664092484) +
    (-8139933116049515766252745952427563727705999279888318118779) * X ^ 1 +
    (2686185771237064569870353804064269982358434364898534741561) * X ^ 2 +
    (177839548592683774403468396118103091443564416814391316529844) * X ^ 3 +
    (-158142159800142765238490472082194377575263153577097084927550) * X ^ 4 +
    (-3232038592299926079129953439030751780838616057516450656756685) * X ^ 5 +
    (5611596188509203443884931489137965329730413616501309351099354) * X ^ 6 +
    (46625422827935930619069708712507920857791240591848454662682593) * X ^ 7 +
    (-137480173678195460679265544305031939952084424053722357086600778) * X ^ 8
  )

 def recurrence1ShiftTerm5Row0Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (-480155100994050725275687581288615239255906898362022940316682729) +
    (2445058933478440066330189422978388679237441011512404005054646169) * X ^ 1 +
    (2254553285381095004366908771392271952085603224634258049316920576) * X ^ 2 +
    (-31181584061969268243148183651543815010371496574001561931705642587) * X ^ 3 +
    (27455392615416206112180159369751000323200434278446219945390278972) * X ^ 4 +
    (259638111214694962688648675560497084003404420682451745659154253998) * X ^ 5 +
    (-719929329109894408066336732069470814913907450471256338447018856097) * X ^ 6 +
    (-875994614651928166237092876093960022230456908366174491981618579156) * X ^ 7 +
    (7446768469011178388957051012845631993607944806841078652013233148528) * X ^ 8
  )

 def recurrence1ShiftTerm5Row0Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (-8363751141477713709947350572943751137644128501294837003930878169327) +
    (-34404534116939067475311503810173894475458199144945326635548652894205) * X ^ 1 +
    (126270855694137063163489066762897518531582881546564324806382370454245) * X ^ 2 +
    (-65644846023361647386671800711105261791330977595774060837388942805048) * X ^ 3 +
    (-556343445424241647695205462298442092180290192787241416767977862585617) * X ^ 4 +
    (1573954156076915632857002558262990733973387156078046389881122218248113) * X ^ 5 +
    (-914300924410286119084322307187721206762243563364237965866075868030159) * X ^ 6 +
    (-4761922672291699429770675585972482952600952512152577152822107236653123) * X ^ 7 +
    (14533137106722530097464665919478155260031332437261386016872197839235638) * X ^ 8
  )

 def recurrence1ShiftTerm5Row0Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    (-16088684354046224447528472077397448134956768429693152325720501820135116) +
    (-10755465226040218195982665725705385761000109627141610087580158524151532) * X ^ 1 +
    (71552684349520136165648745271115269872553725496294634525809712708322735) * X ^ 2 +
    (-131712133086504273060631140658799418324847195029065697992942515450840252) * X ^ 3 +
    (124030608786724426573022725603755783361978480726856835816915777046256089) * X ^ 4 +
    (-3108868527468427110191845779872483790184490776263810554887856604058247) * X ^ 5 +
    (-196344234733574946509915243387863024611654146027230352436287542115857274) * X ^ 6 +
    (364243716221826497835628649068794819438770160480510937673196844247312076) * X ^ 7 +
    (-394477587064512610367542405044389538451715379279480872464478799848524482) * X ^ 8
  )

 def recurrence1ShiftTerm5Row0Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    (268794319050947373287161061987211821072822959494687929500609139550447468) +
    (-65929240639208028910968394184777741733745368221916389764105901073838747) * X ^ 1 +
    (-105986057172454784191405257349242549398254434293747567489630987380565906) * X ^ 2 +
    (183932124111152666564247367169243719953965884734058516656791451010021574) * X ^ 3 +
    (-171780714352586383465341793960507621428477596937563857865286242894745094) * X ^ 4 +
    (112171613549424490167018054550154455821524155343458689330329083196772564) * X ^ 5 +
    (-48582254069618547496193452466725154360905717970503490751532139482941599) * X ^ 6 +
    (5430683681141603139115955844751431541590145871288060741874478018893972) * X ^ 7 +
    (12847775811469863169284539633415025550173160133730846768523707126280040) * X ^ 8
  )

 def recurrence1ShiftTerm5Row0Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    (-13845792053538628215730502146330876508220176679892561512917382139775997) +
    (8064690447869756503621866869314160745688789699238463699812693360534141) * X ^ 1 +
    (-2718000282660403667844731682925721163902020469161563889321630236523011) * X ^ 2 +
    (129174514523301590895989725558351293429227767186665143674866959153288) * X ^ 3 +
    (424903350715482748465231381124592222376075452452898153908284319585269) * X ^ 4 +
    (-254382245356425330679226455241735820500774104972125052227426883557662) * X ^ 5 +
    (67470559317352191462451470579347552193765082133217284979510836335291) * X ^ 6 +
    (-646399142485244853159797236084287889135134604400907298282459956111) * X ^ 7 +
    (-5908237264234521022957685075904699587732076961656582567239421027423) * X ^ 8
  )

 def recurrence1ShiftTerm5Row0Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    (1893872816546178615005316263596595568870294564612585812460303907218) +
    (-132586856085243032943532859252936280417429951119925952249438027740) * X ^ 1 +
    (-66423500095777516320019645861609609663299931887049520400163476447) * X ^ 2 +
    (16730897526342582588851836343805890574007897743427623406510089774) * X ^ 3 +
    (-19386636627482150275365393979702362911290500691979838868981031) * X ^ 4 +
    (-426320349995117282170049106876960484746110060002200823543470827) * X ^ 5 +
    (23319828318280243566113578812186712998825290114984116697980851) * X ^ 6 +
    (6095827243057911348359217581976511722480188749984640748544354) * X ^ 7 +
    (-186166254025774323218667857080886281851309246743016413177275) * X ^ 8
  )

 def recurrence1ShiftTerm5Row0Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    (-60358310631551424822727039429654020409198042719654504700193) +
    (-3326422470422066156173481677326020452669621067936731587060) * X ^ 1 +
    (-81467091257181091695637211771440645126873107761010429624) * X ^ 2 +
    (-991563996023998554247025499639997718119052431891016296) * X ^ 3 +
    (-5887847057631459934358099921233921871511442139858880) * X ^ 4 +
    (-14174156922231961316602731466522152454720685659465) * X ^ 5 +
    (3247083467573855404075143322974166542249148581) * X ^ 6 +
    (59417858767872041379150250816392261329689750) * X ^ 7 +
    (58536811468414638222095427212969446391530) * X ^ 8
  )

 def recurrence1ShiftTerm5Row0Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    (11406299961065234179044125194848334912) +
    (252476600554787211941662060016604) * X ^ 1 +
    (139604332973049470172457992) * X ^ 2
  )

 def recurrence1ShiftTerm5Row0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band0 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band1 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band2 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band3 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band4 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band5 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band6 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band7 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band8 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band9 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band10 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band11 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band12











































































































































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ShiftExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band0
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band1
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band10
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band11
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band12
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band2
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band3
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band4
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band5
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band6
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band7
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band8
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row0Band9


