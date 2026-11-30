-- Prove2me | Definitions.hex_5b.hex_41.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart9
-- name    : MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart9
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:59:49.154831+00:00
-- url     : https://prove2.me/theorems/5b413b25-68ce-4c56-a1d1-7943fe5528a6
-- title:
--   Exact first-recurrence ShiftTerm2 data: part 9
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for ShiftTerm2 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 2 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_17.hex_f4.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart1
import Definitions.hex_4b.hex_58.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart3
import Definitions.hex_a6.hex_06.Def_MazurTransfer_Order49Recurrence1ShiftTerm2ExactRowBandDataPart8
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

































































































































































































































































































 def recurrence1ShiftTerm2Row9Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    (1836679238769465400642551479901830446047344) * X ^ 2 +
    (-79172552667066864112646078939936688982361878897) * X ^ 3 +
    (-2739423281400688962403536635860321982031691582748) * X ^ 4 +
    (14534550442179660022896869713938401730654360000216666) * X ^ 5 +
    (-1015390203806086533733228583088907493309706501294281218) * X ^ 6 +
    (-64654926360660327402969977578823032588027274132961322487) * X ^ 7 +
    (1992269416908531860552530888835411570130007845511778611263) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    (120657447566656421771253986999259305292698980514726154808552) +
    (110635880725265948621458398620047319910185194732815927620784) * X ^ 1 +
    (-84448725976511387629905555663619610167093267955402976715499331) * X ^ 2 +
    (-1189373668409496615834119086728479750230473676488501779454015300) * X ^ 3 +
    (18399801007324965613711141647557876142359816452834633324369817814) * X ^ 4 +
    (571549172392877164576194855390989155882036827308426706591749360402) * X ^ 5 +
    (57970408241866967082802315950183946403791132819434191802712855618) * X ^ 6 +
    (-106751592361604003529022106469549416036432045616667870797621190563804) * X ^ 7 +
    (-747267367059396432614799126700763068029239929871416502089103852469064) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    (12159634733516448621517538887441723655074287753370802061646095273211959) +
    (117806914482590002016832791466106493303340258265372703259868607942139025) * X ^ 1 +
    (-594167095815944888083802606399902801577363706328828124652956279218152306) * X ^ 2 +
    (-13329716798795007842632159924966412066072497551728089497926799083056537355) * X ^ 3 +
    (27136797164527392480141068702834977974502326411879364311236923902090619743) * X ^ 4 +
    (816754404526653066808566339011041573016849083092730736498220703872058971731) * X ^ 5 +
    (161181692810054712786515731765851565558384430347214488954695588941961997373) * X ^ 6 +
    (-44999543329433413349206907287924848249538804164415175765112744160915660703394) * X ^ 7 +
    (-21024826827847621224572854502832261705791388497494391846327927082557754151822) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    ((17 * 10 ^ 77 +
      84494639243438773663045708829168090306095562132696671515854876227091861591675)) +
    ((12 * 10 ^ 77 +
      84081189490853172384463131488179205045307322790622662365971238122823389878752)) * X ^ 1 +
    -((625 * 10 ^ 77 +
      51688617584056941609718356568001152448418524026818038538640978950565152672281)) * X ^ 2 +
    -((128 * 10 ^ 77 +
      88758822341246519808224390856729471059941194682485110884745644760138207279916)) * X ^ 3 +
    ((17923 * 10 ^ 77 +
      84105429956302878311870085647338962247097149914445496092452030325645931281598)) * X ^ 4 +
    -((9880 * 10 ^ 77 +
      64901997923283589538321394608919764624960635777492209905725040880499705187778)) * X ^ 5 +
    -((429485 * 10 ^ 77 +
      58657500098843254741716047728093242082058927159812893968447790659245551714590)) * X ^ 6 +
    ((696222 * 10 ^ 77 +
      19817390285780842400408432053619709779546849271737912191935116382644710099059)) * X ^ 7 +
    ((8126371 * 10 ^ 77 +
      45730128466773744757829777953793031267327984134362964139688938588268487496800)) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    -((24721532 * 10 ^ 77 +
      28211557425176957686909391082540236365001382682664895591405425814629022222991)) +
    -((110162152 * 10 ^ 77 +
      11844892578763921360147306680383308726364452627746713246487462004696290815110)) * X ^ 1 +
    ((595796656 * 10 ^ 77 +
      92113335947626038035742477666599612489404707008711326708456674337507850406934)) * X ^ 2 +
    ((710175737 * 10 ^ 77 +
      15639385697521771553652141532749806299012782664793056326971929666889359975193)) * X ^ 3 +
    -((10077968050 * 10 ^ 77 +
      95921835268281177582730162594897841381407498111741771675184612201799172156943)) * X ^ 4 +
    ((9507581941 * 10 ^ 77 +
      81034529133050415605606640934982468615353712887488878465209564748970621981262)) * X ^ 5 +
    ((111153422245 * 10 ^ 77 +
      64847714884128000206504922256329141259929948052022867758439882503703138647092)) * X ^ 6 +
    -((346290327231 * 10 ^ 77 +
      16204581039260110186283571035335348887052948587834934971920131512305096963064)) * X ^ 7 +
    -((515603100238 * 10 ^ 77 +
      54425709653086781552132115413924600692330322087897677260505240861804000281755)) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    ((4830657634799 * 10 ^ 77 +
      31353017330668150674454421273124222796891789520939200601078161963236836479551)) +
    -((5887143182013 * 10 ^ 77 +
      41909507757404133320894213371755982866206742914983460471748868403219234809062)) * X ^ 1 +
    -((31440812388288 * 10 ^ 77 +
      65984376543938351933255203804413945785956829157807590667684838829695987507826)) * X ^ 2 +
    ((126988163786183 * 10 ^ 77 +
      11185733214969720831040585468150335419898663756662856981679425119471776429587)) * X ^ 3 +
    -((51502935807959 * 10 ^ 77 +
      73296615114521636730248501896766759443582860794396709420377228299738012117914)) * X ^ 4 +
    -((851048365174367 * 10 ^ 77 +
      25778622136359855272210469748904477259139441567619161130742384844390123246099)) * X ^ 5 +
    ((2521824197147598 * 10 ^ 77 +
      10285053955351479769749127219763923174066932705029615285749671160079965569326)) * X ^ 6 +
    -((715210691828048 * 10 ^ 77 +
      74995701522743894787094213833761634237055996839852423566057444361370191104140)) * X ^ 7 +
    -((14037952811264682 * 10 ^ 77 +
      93171576818421695508181681362799026058198996842369769243205862740460330765929)) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band15 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 135 * (
    ((40922566385733229 * 10 ^ 77 +
      70541480219976300982109758717891483747816353109846312546971871011413220608849)) +
    -((31158930449378913 * 10 ^ 77 +
      58812576007919109085686882985435218400410597712575359600654516440308368222020)) * X ^ 1 +
    -((124824115993388771 * 10 ^ 77 +
      51466609863455009542233952669864635707575407998939015212973420827257266345849)) * X ^ 2 +
    ((477450532274830151 * 10 ^ 77 +
      40605765066483347818972888432632038039629673819061528035407556162343299347400)) * X ^ 3 +
    -((729214087204827444 * 10 ^ 77 +
      83941488770099425686623395381193683190190295486530287371445055058452486320082)) * X ^ 4 +
    ((43312408772507570 * 10 ^ 77 +
      62978734300513542864398437968057950007295895574945296016525746548727218879834)) * X ^ 5 +
    ((2503312091418448122 * 10 ^ 77 +
      44934397339559526520425122598784320741439428190954209049905946336138262182853)) * X ^ 6 +
    -((6609667368630003736 * 10 ^ 77 +
      02271817337987949441568189511288901016517744194953175697422977526820202695345)) * X ^ 7 +
    ((9508512989844641843 * 10 ^ 77 +
      66465614513338861402751015970141425183544915203947230965713131837903597250433)) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band16 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 144 * (
    -((6615765131791104525 * 10 ^ 77 +
      14475957323578272729374823736984674331109642010536806578085683033498250218276)) +
    -((5100976123328216427 * 10 ^ 77 +
      18900082306773832294221966906761502942158725141925756389698010785874208837098)) * X ^ 1 +
    ((23111597940256030308 * 10 ^ 77 +
      67224984266048640815617913744541227433173465631883916079370743503129747905796)) * X ^ 2 +
    -((38741719268294765751 * 10 ^ 77 +
      18052998591120233740782738609019217479379136675603260837379932882379659037086)) * X ^ 3 +
    ((42075155160691946753 * 10 ^ 77 +
      51429817021947436102598275319956909183532041253519673468353739858748368435636)) * X ^ 4 +
    -((29256955775747357057 * 10 ^ 77 +
      34372970453456450288788564566758360011856719966287193747479768478338711497650)) * X ^ 5 +
    ((5996675932875528609 * 10 ^ 77 +
      71711132268510656764195068768229169870854470394162730731575147401031399638060)) * X ^ 6 +
    ((16110869053363879671 * 10 ^ 77 +
      10497109087684612683550975500096737153312250418648619139486138331544860406437)) * X ^ 7 +
    -((27449090692694823065 * 10 ^ 77 +
      16440730720223724686257759767244127812099515559867560550616923198754455401179)) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band17 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 153 * (
    ((25939099229909476261 * 10 ^ 77 +
      91027609171957854484269395784043230030371635904127222364048279039465261427605)) +
    -((16494217970803462761 * 10 ^ 77 +
      69399403111445859575033934268848461720231003614153516396011174054236475256662)) * X ^ 1 +
    ((6140831102935518125 * 10 ^ 77 +
      35648630828663148153581090832568298358213473449964773873603602852602389919212)) * X ^ 2 +
    ((569053886636840291 * 10 ^ 77 +
      71431134863440179278764594524918037748490220445006574089374191314151369569372)) * X ^ 3 +
    -((2903771147424908036 * 10 ^ 77 +
      72173417995342436276237476833486186111731260104128333403353676679350556554105)) * X ^ 4 +
    ((2500693393287100075 * 10 ^ 77 +
      86246134262812672613869430535069029941394653234547410350689941414724792929939)) * X ^ 5 +
    -((1291434380623494025 * 10 ^ 77 +
      45175989879439825105078289427230857595349069004278352575184387149888761441789)) * X ^ 6 +
    ((371126842945551182 * 10 ^ 77 +
      82061186438652689387658927931974448221758398680635094196795201845821843212103)) * X ^ 7 +
    ((31287937209256337 * 10 ^ 77 +
      21136506369393363528630111213709453750393654848835272823654262258937384385826)) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band18 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 162 * (
    -((101533154669489555 * 10 ^ 77 +
      14103011612481825855751077102630490804790343859090162934689664079881712033088)) +
    ((59213460206112577 * 10 ^ 77 +
      64431630256940320778439574053225211873468052562645839595685446053956287296931)) * X ^ 1 +
    -((17371018210107128 * 10 ^ 77 +
      13062830769858292571751295281733005118543549602377784685611571074937915499639)) * X ^ 2 +
    ((118977660651948 * 10 ^ 77 +
      68058644602925959402156838388852138343054919940896968970389856068429411678562)) * X ^ 3 +
    ((2422903335977562 * 10 ^ 77 +
      64135110103490918903021677249353618893758335967140187015549287409232870666613)) * X ^ 4 +
    -((1123688289914622 * 10 ^ 77 +
      96819147801359979026694452376441802893993608894011225844137231821926077676266)) * X ^ 5 +
    ((187145278719995 * 10 ^ 77 +
      82754391925465285816518061796486080315310791362345638117237228512392249556405)) * X ^ 6 +
    ((45678381882982 * 10 ^ 77 +
      23258919165838846281806590949839796573948638767926172227897207568400011938784)) * X ^ 7 +
    -((32516610037745 * 10 ^ 77 +
      20550721495640717243118532547187111977585905117305536105085747046690164419388)) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band19 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 171 * (
    ((6015790847335 * 10 ^ 77 +
      70371107981428779680602372641451600159573214277739570334037971458789496646760)) +
    ((742767073947 * 10 ^ 77 +
      32382112760092861128181104850327331091864589883960608269080541702709444748106)) * X ^ 1 +
    -((550592409707 * 10 ^ 77 +
      07648289220112626378335859416985766755133038200923673467496471324039422303007)) * X ^ 2 +
    ((69329225212 * 10 ^ 77 +
      42493565010491759330110647479823544437609850854454827728540506822911834784254)) * X ^ 3 +
    ((14325496256 * 10 ^ 77 +
      49352200588675252905875358246236050068058392857470675787470541835687030871686)) * X ^ 4 +
    -((4823704053 * 10 ^ 77 +
      11011489346702410181521163764542555731599970672411366297846236482985563500484)) * X ^ 5 +
    ((43448022 * 10 ^ 77 +
      89613351572451146186931013051186856258984931416471267747251135870463691006357)) * X ^ 6 +
    ((138384837 * 10 ^ 77 +
      19768161023533448883810385834144611807369803682750226159271729725807834336469)) * X ^ 7 +
    -((9419152 * 10 ^ 77 +
      98514778069307219322621979090403433131478179869433127926714255137658994113140)) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band20 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 180 * (
    -((2557998 * 10 ^ 77 +
      78238355866949525525715022893943520470943098939388728207867032073147222940487)) +
    ((203371 * 10 ^ 77 +
      18956033165605032671571330720646020948485388180883297354126049769919552478357)) * X ^ 1 +
    ((38875 * 10 ^ 77 +
      10154352312347815657065572092201856991728026440919105319028444918920681075552)) * X ^ 2 +
    -((1528 * 10 ^ 77 +
      95400989095293308715371734837366531469698967025389520861743330972532838570567)) * X ^ 3 +
    -((463 * 10 ^ 77 +
      77406554794555349990631844456511485633721592393822913263240459854482953945226)) * X ^ 4 +
    -((14 * 10 ^ 77 +
      61318288609887341325640566377308558929137162441257318169502252959440901808281)) * X ^ 5 +
    ((2 * 10 ^ 77 +
      09405625464567159819394658478361596994281751390413577285143107983955692523738)) * X ^ 6 +
    (25169101048454299762544013639640465265461993342510715632516061081516299928995) * X ^ 7 +
    (1364406607108490636431567210638826451951150891355053835405247212943386144765) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band21 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 189 * (
    (45946003786209375513058059475242637248181190536435413882804564363036229589) +
    (1044947339456073658127654651558199419365227050473793543477968107376168515) * X ^ 1 +
    (16531550840858469977931286058796889053249085770645634110046559695414167) * X ^ 2 +
    (182930676085540905061976408423704351676333744923138282122628979593478) * X ^ 3 +
    (1397552552693144765400807410161693582110128028837431977157994071108) * X ^ 4 +
    (7097812682546671541937528228154003999128681538571516892248033210) * X ^ 5 +
    (21855232322609810673541279003903522215194005067383076010026560) * X ^ 6 +
    (29645314866062714147920873386079727075887018713593377436359) * X ^ 7 +
    (-30507000235364414236527796144972450074256630289435022721) * X ^ 8
  )

 def recurrence1ShiftTerm2Row9Band22 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 198 * (
    (-166467292012249471667887232790761734272809663353081940) +
    (-210980191147993255253055501347316389899923607198791) * X ^ 1 +
    (-96716600314596310182789432492401178640442385008) * X ^ 2 +
    (-10240108377793831668234836087011083149919653) * X ^ 3 +
    (-81155334885673369048600458604054855486) * X ^ 4 +
    (-2579085262283295566205403766341) * X ^ 5
  )

 def recurrence1ShiftTerm2Row9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band9 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band10 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band11 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band12 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band13 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band14 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band15 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band16 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band17 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band18 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band19 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band20 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band21 +
  MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band22









































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band10
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band11
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band12
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band13
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band14
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band15
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band16
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band17
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band18
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band19
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band20
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band21
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band22
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm2Row9Band9


