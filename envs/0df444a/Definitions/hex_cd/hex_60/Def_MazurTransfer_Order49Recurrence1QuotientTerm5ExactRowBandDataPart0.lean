-- Prove2me | Definitions.hex_cd.hex_60.Def_MazurTransfer_Order49Recurrence1QuotientTerm5ExactRowBandDataPart0
-- name    : MazurTransfer_Order49Recurrence1QuotientTerm5ExactRowBandDataPart0
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T08:57:37.765613+00:00
-- url     : https://prove2.me/theorems/cd60380d-bad6-4bcd-b802-6006425df0e3
-- title:
--   Exact first-recurrence shift data: part 0
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for QuotientTerm5 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The original complete certificate proof timed out after 300 seconds; its actual failed job is retained. This genuinely changed package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original 33 shift-product row and band identities, normalized inner5 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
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

 def recurrence1QuotientTerm5Row0Band0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 0 * (
    (-64) +
    (-141216) * X ^ 1 +
    (841969296) * X ^ 2 +
    (873462042480) * X ^ 3 +
    (-3382561527424628) * X ^ 4 +
    (933163798091763642) * X ^ 5 +
    (80569291091017549555) * X ^ 6 +
    (-33497009612353742854158) * X ^ 7 +
    (-393061233229903293552169) * X ^ 8
  )

 def recurrence1QuotientTerm5Row0Band1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 9 * (
    (345719745498006335705342809) +
    (-1078982769893690889598888697) * X ^ 1 +
    (-1280353862971671618479205829628) * X ^ 2 +
    (-6006683237282780624744081943533) * X ^ 3 +
    (2479000669516839685092916633396161) * X ^ 4 +
    (25102135985313396120643552474943304) * X ^ 5 +
    (-2227967486096147758806524034958434028) * X ^ 6 +
    (-37403457021693490426468834901361403901) * X ^ 7 +
    (912124035884949974540531794895190201811) * X ^ 8
  )

 def recurrence1QuotientTerm5Row0Band2 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 18 * (
    (20955962305184536694336630267058840577879) +
    (-61014963427057509036185071956907367751243) * X ^ 1 +
    (-6591180969711267295861717245173617810092103) * X ^ 2 +
    (-14639706359372743944410202496293133265822640) * X ^ 3 +
    (712848078815526276231363907651680027784490232) * X ^ 4 +
    (7956491098143591413427937744962416273474824677) * X ^ 5 +
    (-64470498000057215719796906109571636487436907808) * X ^ 6 +
    (-771809136097381687351981319051115305841651180363) * X ^ 7 +
    (1263081995049447162678838114863704332832408301565) * X ^ 8
  )

 def recurrence1QuotientTerm5Row0Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (63279910005463380907499455790276225789745728792743) +
    (15668317114328135895878630480164164779040837305556) * X ^ 1 +
    (-3027783057571427140702877751985077712160873366618570) * X ^ 2 +
    (-5754513815583671650480071522716232748830315390470534) * X ^ 3 +
    (123199359423903102627581802066800643381831247093999866) * X ^ 4 +
    (281044459549234914959386657505165815722752502285596757) * X ^ 5 +
    (-3973831985391838731436501014065601171421077339297289363) * X ^ 6 +
    (-9225820470827809745964041716707954175832180391079434029) * X ^ 7 +
    (111997379807214576903315416559972297335730304095418953216) * X ^ 8
  )

 def recurrence1QuotientTerm5Row0Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (197140856329051939238103474365771884922562625958751276709) +
    (-2722485019612528921218248161256554903216241427229622963958) * X ^ 1 +
    (-2325820779180613258185978808065441329232886108367902943154) * X ^ 2 +
    (56311837680851306950293614662597933088500339812352299919374) * X ^ 3 +
    (-15289078506977218254500861972605386014607181773660671338298) * X ^ 4 +
    (-946414279075918425014250486159614229711266431000969686683939) * X ^ 5 +
    (1481703677992356149468127463123065209823263876867447252346261) * X ^ 6 +
    (11910679782791271999332304296330485268101708868212219817706914) * X ^ 7 +
    (-38857344610928938055342606491177710932957991796969490333029018) * X ^ 8
  )

 def recurrence1QuotientTerm5Row0Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (-89629734303400201313832912315111819224093755461289563077530818) +
    (624425651579693374068750950422540614442398783824575895262106838) * X ^ 1 +
    (-134438011246310946641195374687736419005283830701465307827505108) * X ^ 2 +
    (-6318667855449976170137624299506723413665104576248015284753118143) * X ^ 3 +
    (13889617761205895650741678611183781571980055839724993287211958878) * X ^ 4 +
    (29632451958285586014317845334729950336304695609497593207233880634) * X ^ 5 +
    (-182486463624602547643783372572199817801972607194845380597724629140) * X ^ 6 +
    (158837122204449537107020709427217230450914037480928368706791046130) * X ^ 7 +
    (1018100262774361699734663047031225035713935618604039113120519863736) * X ^ 8
  )

 def recurrence1QuotientTerm5Row0Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (-3431489739521548087011857771739472703755606097289853215045096857461) +
    (1293994951000689740154533675304202484102219697641279960541583995519) * X ^ 1 +
    (17825937482172471770370351894367011395872773089957987128672625649235) * X ^ 2 +
    (-49764060243454796400782149239931178525556033307680357720611600961755) * X ^ 3 +
    (26507980809678155838647288982916781624754301535484927621177797079634) * X ^ 4 +
    (175934329878936628605742348529267714483961334757996338126134753556301) * X ^ 5 +
    (-545482717227140330054707825121049722345555386541308783271375781370434) * X ^ 6 +
    (613052969953726891873794461557099852148429093692982737879477210753030) * X ^ 7 +
    (526982264167119730118313770663314518119594650538542043189259941422961) * X ^ 8
  )

 def recurrence1QuotientTerm5Row0Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    (-3306174190866305419166517290602624859647162502898273621873484713442659) +
    (6254492519683607724834027226081279577699418379356560508253653759112373) * X ^ 1 +
    (-5796907657098965736172916796953142290578848634544154935501869776577335) * X ^ 2 +
    (-1200236113612355688039377711877530112619567134489631854024057349591080) * X ^ 3 +
    (13460387600644485776587123007544388159588523220064119806699692101574039) * X ^ 4 +
    (-24109214343589886963804333152772104358458394405908088062848280943772915) * X ^ 5 +
    (25044795603473361323413506407264593190965020632971935472966354639447632) * X ^ 6 +
    (-13909294267610313491389181908242031385071603069289477147054463694619919) * X ^ 7 +
    (-3115887530972858596094787148672559097007852132359291063478613662830830) * X ^ 8
  )

 def recurrence1QuotientTerm5Row0Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    (15991307469465666309091276139276553220634696323042605087838787442528415) +
    (-18670846667226805759808598536259641417910727195004801385104068048591594) * X ^ 1 +
    (12765018003077670181554234887761814323964459213822598846101905853715004) * X ^ 2 +
    (-4480398690663652187636985451352958562859599682149808898814933277479592) * X ^ 3 +
    (-1035769966109672324320347377605728144921031701938213151773624694804742) * X ^ 4 +
    (2586642877273762687766545385219719510883297946405777573334253733653816) * X ^ 5 +
    (-1816474194902351464443809406477479005855947519154452664425126821578325) * X ^ 6 +
    (677399765384087180736057006764889172395071835236561016198759519375460) * X ^ 7 +
    (-51999803142812906564418515440694933005272824887732906256641626553747) * X ^ 8
  )

 def recurrence1QuotientTerm5Row0Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    (-95889126636982765155681637187242707351452330451228169645250455195010) +
    (59929077936449020936914558365471332953016970450970281354993606427812) * X ^ 1 +
    (-15896992072227335501467540684520353919420671427512548352371339743103) * X ^ 2 +
    (22652823560430637059561035225387303836041388012582747086881755587) * X ^ 3 +
    (1458441171215163187166524283028171914329732145452734866027820085941) * X ^ 4 +
    (-457915205495824114224313444718881116226014143923705152847292768583) * X ^ 5 +
    (29134372930769337132655566019087192838925383608530795074877307047) * X ^ 6 +
    (17188824112272003111027307616195066096395729153016585938514607939) * X ^ 7 +
    (-4197907205047169732624052871281664536866619754077938864216319676) * X ^ 8
  )

 def recurrence1QuotientTerm5Row0Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    (-20984053897243346436227360986792430225237019749398968471385866) +
    (113626100446786713064211592885025737758724916679597837282846358) * X ^ 1 +
    (-5841041161117754441826036648442469861764477321269729987639772) * X ^ 2 +
    (-1719226874710733843867028200998056099249077966951048385572737) * X ^ 3 +
    (47711020647407768844707949685067744274930912104759267845035) * X ^ 4 +
    (17877677479381897887372637414535292200126958163358676573057) * X ^ 5 +
    (1050021746714475898489143686576632209674597772582758416635) * X ^ 6 +
    (27537807891987178223656311753578504811598181976320317625) * X ^ 7 +
    (363637064665897870502028003398293094502153419011366519) * X ^ 8
  )

 def recurrence1QuotientTerm5Row0Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    (2398146706522655296302333721921409000375480956469690) +
    (6859134074343631603801492454271549903128964838864) * X ^ 1 +
    (1774024729974245866478050652106479987533760227) * X ^ 2 +
    (-25966079946456446416129680532002378623618857) * X ^ 3 +
    (-34358890348563975166338547828561366824073) * X ^ 4 +
    (-9513444739052153962580335386051710881) * X ^ 5 +
    (-355631739944733871512257389001941) * X ^ 6 +
    (-486017023000459193094234400) * X ^ 7
  )

 def recurrence1QuotientTerm5Row0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band0 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band1 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band2 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band3 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band4 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band5 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band6 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band7 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band8 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band9 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band10 +
  MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band11

























































































































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band0
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band1
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band10
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band11
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band2
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band3
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band4
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band5
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band6
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band7
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band8
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm5ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm5Row0Band9


