-- Prove2me | Definitions.hex_3d.hex_7c.Def_MazurTransfer_Order49Recurrence1QuotientTerm3ExactRowBandDataPart0
-- name    : MazurTransfer_Order49Recurrence1QuotientTerm3ExactRowBandDataPart0
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:45:16.614589+00:00
-- url     : https://prove2.me/theorems/3d7cb321-d332-4f1d-a380-52c2ee0a2fe4
-- title:
--   Exact first-recurrence QuotientTerm3 data: part 0
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for QuotientTerm3 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 3 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

 def recurrence1QuotientTerm3Row0Band0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 0 * (
    (-480) * X ^ 1 +
    (375856) * X ^ 2 +
    (7864310376) * X ^ 3 +
    (-4651662554348) * X ^ 4 +
    (-19406165335296728) * X ^ 5 +
    (7771841654969770110) * X ^ 6 +
    (129783847558205133947) * X ^ 7 +
    (-250393204234994374313490) * X ^ 8
  )

 def recurrence1QuotientTerm3Row0Band1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 9 * (
    (5991346673479565830643558) +
    (2365311417833068621130485747) * X ^ 1 +
    (-56799337433601161999718886842) * X ^ 2 +
    (-8898160976788892887232505428406) * X ^ 3 +
    (101388836794083751504809169848675) * X ^ 4 +
    (18085722187617152613904081137252741) * X ^ 5 +
    (-32562945087540417029083140258519546) * X ^ 6 +
    (-17951565193867229434671535838754133782) * X ^ 7 +
    (-108379355176138193410055440754227775988) * X ^ 8
  )

 def recurrence1QuotientTerm3Row0Band2 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 18 * (
    (8714031540975556447959838751110706325023) +
    (110318793230472320552845603304282091405256) * X ^ 1 +
    (-2008877509077693918348690701462453385112754) * X ^ 2 +
    (-36824783806279858720291733134749560203990746) * X ^ 3 +
    (115225767715791792403853478963240753877513257) * X ^ 4 +
    (7454097901256701259159762401112912751123596596) * X ^ 5 +
    (2444445733741003577455706474750418919015654767) * X ^ 6 +
    (-631805625619506564115749558878059017976667974297) * X ^ 7 +
    (-3930794631918120804790766040979153635435684505748) * X ^ 8
  )

 def recurrence1QuotientTerm3Row0Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (54904338618436353617409186936724281895691266395324) +
    (281813412172355293513724069022718001110060967137265) * X ^ 1 +
    (-2140360969780784812172844727558364461912055328710100) * X ^ 2 +
    (-22327511423135652151580507565046195049804591274426480) * X ^ 3 +
    (103504583545571909140803627303335063919582640031475153) * X ^ 4 +
    (921018547940456152851879213759245915121654941660474407) * X ^ 5 +
    (-3207928919857375394080610622328798659223607830170961086) * X ^ 6 +
    (-34493433843868844514245190590359252768069083835599216624) * X ^ 7 +
    (114385560663504025171648636373060811507909843682066106407) * X ^ 8
  )

 def recurrence1QuotientTerm3Row0Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (940669474807895603996841640537959773261227610010904252307) +
    (-3546773834686705369299475939656583948217481020112148358080) * X ^ 1 +
    (-20581273443001602293775459953359863190992030960236352415643) * X ^ 2 +
    (100990493404579051148046038166293871895001105922347513361309) * X ^ 3 +
    (318225821210908268948516257940631407602892578737382743339082) * X ^ 4 +
    (-2380893772212483489177912361246055643823368129802901912853340) * X ^ 5 +
    (-2410653775299814435549518148903723654034271651844880527693806) * X ^ 6 +
    (44226926328173368837541361485602714244225655171542840343612193) * X ^ 7 +
    (-35826467511881947570881431353784364207068337487249847328515740) * X ^ 8
  )

 def recurrence1QuotientTerm3Row0Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (-594226838184088383363443467777573922535261778173725120190898705) +
    (1621944450787491169705842293019312061475169636132480165678336806) * X ^ 1 +
    (4576466918982819387911626149461602112563755387853910416884079631) * X ^ 2 +
    (-29429838395331522728009358629758458595603985704127033318016381399) * X ^ 3 +
    (10038199797880661610843662541204304636550406744783656707631851444) * X ^ 4 +
    (298321852900903503087071371874810761241816004383424642218488193680) * X ^ 5 +
    (-781360940680524494122295810274722138538771800306047390379228313082) * X ^ 6 +
    (-1050695528102517066590943301640681082517704031278421088631342553674) * X ^ 7 +
    (9572133484523130312419112594773395458648470985987597236773071156951) * X ^ 8
  )

 def recurrence1QuotientTerm3Row0Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (-14320149204954533849019558815359764360098399755150318959074085497181) +
    (-40903621684265170467431988035780273403961079947872795777854708911706) * X ^ 1 +
    (209384947151947037260227024184420858990838004289927067562283144490777) * X ^ 2 +
    (-245643938380664926294312706835015783662626092527041578704457761944610) * X ^ 3 +
    (-735847580301107242027328159150667760033196529560683669569221406379679) * X ^ 4 +
    (3398026550606359651013048161060262991688904443844428761776209972286691) * X ^ 5 +
    (-4692055833952287686249023302407575369783488790118200433265629680125293) * X ^ 6 +
    (-5543874688646323335665480205663604034490818041146521433952148304736905) * X ^ 7 +
    (37323708275328429973066218680111914868353294246892730685176260527067490) * X ^ 8
  )

 def recurrence1QuotientTerm3Row0Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    (-73250444773966888388573610127942108713408538688699406574688059566093780) +
    (38976016649890093019568827327325818097193490898805487564265026530892483) * X ^ 1 +
    (171796588854450773444417636527909689644232991127220952151988570714808548) * X ^ 2 +
    (-573059064767617521336228414039916410436021987822971484838244004511265403) * X ^ 3 +
    (929999039618279843767051588354320585598276649163718093604762804805340692) * X ^ 4 +
    (-766911960344562169379999304263840319194996792488617084511436648812686979) * X ^ 5 +
    (-314692619533244558247451773180523095339542130080668631672524339408463611) * X ^ 6 +
    (2167092251199382174662867264270713294179341230658480904758523948454468215) * X ^ 7 +
    (-3927363660059757132686737819243557328297891130577684853923615572226365728) * X ^ 8
  )

 def recurrence1QuotientTerm3Row0Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    (4470162561617614959568863528299777718515657650266222584660441800893757967) +
    (-3236504286120417647473871114607289694075857875664659290128630186066856997) * X ^ 1 +
    (737798249038168833949387412800290019562078646638655840404577167290951837) * X ^ 2 +
    (1754553770223529848274936522962872460151906760329876599504057692403622557) * X ^ 3 +
    (-3092166081538982347596923485976566903808519992676828317502605257395939696) * X ^ 4 +
    (2958643230948523941018345357129693450702569108212089486782249715956818489) * X ^ 5 +
    (-1881314879729579540095174127117610060751009230068131593495828288875665099) * X ^ 6 +
    (681850841998571640122598099093434384593683380826484043475311858770195902) * X ^ 7 +
    (89911691955351192552108028446636210192294317606477186087225984074659564) * X ^ 8
  )

 def recurrence1QuotientTerm3Row0Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    (-343986089123056590489507122147943823630989203243444318228777361090985970) +
    (281714927269227458066067214044331201296644202713403366601087791788876375) * X ^ 1 +
    (-136971418636227486962646884231893570044578403560172952221487132169158636) * X ^ 2 +
    (35217701786954230268921715494048075539674228101852202710062979830759044) * X ^ 3 +
    (4746787081530016690339308357754656949974991273190513283493889001442740) * X ^ 4 +
    (-9607721829902690355132730650727808036867358756486794277218098500707690) * X ^ 5 +
    (4804667994024606738107119792676961322474024312773235778357300918139215) * X ^ 6 +
    (-1164509667460229483291788449203554350315506919626990324156663404733877) * X ^ 7 +
    (-40795813628549654385580022100193291094208898913567035136422877275688) * X ^ 8
  )

 def recurrence1QuotientTerm3Row0Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    (142278832349370512975512290822689842234936268631530234371228025811920) +
    (-50090574427839462398257153249048225289390639616631372417027025264606) * X ^ 1 +
    (5306971426996654647962552160671890594356637134955057171445366020535) * X ^ 2 +
    (1927737488463680198641353065707800743809481860471055260085546386066) * X ^ 3 +
    (-809222992722219557802136491053501950285502818311181989330408196637) * X ^ 4 +
    (78914659876270653345170109641245667644553957613125866446356840767) * X ^ 5 +
    (19984153744506651104004701111818886433073367705424881370741104818) * X ^ 6 +
    (-5700806697117021172646648381476725668973312072690050328184777481) * X ^ 7 +
    (67347211069819353376704256728732989921877804109258274928874366) * X ^ 8
  )

 def recurrence1QuotientTerm3Row0Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    (126084252678394056621544336549349534469554503846368137081047990) +
    (-7108541219535938279006834949316383713357318472208230606618732) * X ^ 1 +
    (-1675072382633522427699796589773335693770127742360517521028111) * X ^ 2 +
    (51487525590937149646739128768758736733208801161156070537805) * X ^ 3 +
    (15632910776188983811382043478492152029056387985311707711246) * X ^ 4 +
    (830026582615589004043198466736851833340849762800037514978) * X ^ 5 +
    (19557780030279704610279394371312358207936229854659679868) * X ^ 6 +
    (227564361999676275919248540643434931683867369639593789) * X ^ 7 +
    (1274153723708491866464053825864277494617726804777623) * X ^ 8
  )

 def recurrence1QuotientTerm3Row0Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    (2759975507120277125219151788509275442132434719184) +
    (-1481630197160287264493274580492454351279973216) * X ^ 1 +
    (-12208302787272944651719996050984486842217034) * X ^ 2 +
    (-10107497826016744256072966321755517727881) * X ^ 3 +
    (-1533741534350902551404446975828372463) * X ^ 4 +
    (-21600032806965828832744885849156) * X ^ 5 +
    (-4548094925478507697676650) * X ^ 6
  )

 def recurrence1QuotientTerm3Row0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band0 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band1 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band2 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band3 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band4 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band5 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band6 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band7 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band8 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band9 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band10 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band11 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band12

















































































































































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band0
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band1
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band10
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band11
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band12
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band2
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band3
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band4
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band5
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band6
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band7
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band8
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row0Band9


