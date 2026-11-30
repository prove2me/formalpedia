-- Prove2me | Definitions.hex_4d.hex_fe.Def_MazurTransfer_Order49Recurrence1QuotientTerm3ExactRowBandDataPart3
-- name    : MazurTransfer_Order49Recurrence1QuotientTerm3ExactRowBandDataPart3
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:50:14.293015+00:00
-- url     : https://prove2.me/theorems/4dfeb8a8-61be-42ee-b1cf-3a10d6f38948
-- title:
--   Exact first-recurrence QuotientTerm3 data: part 3
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for QuotientTerm3 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 3 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_15.hex_e2.Def_MazurTransfer_Order49Recurrence1QuotientTerm3ExactRowBandDataPart1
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



























































































 def recurrence1QuotientTerm3Row3Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (-1395798041205049642486796865086205094980) * X ^ 1 +
    (3378096922146628913544223433658128403116676) * X ^ 2 +
    (7832321471151243934912928080685574978301401692) * X ^ 3 +
    (-2686210067764782504155702070685065948474071591755) * X ^ 4 +
    (-24113436674207934704932625115066613480152672621336) * X ^ 5 +
    (26258259581167419637008128932183593118886503312827432) * X ^ 6 +
    (-239591925206652238404146421866582114388274800975590735) * X ^ 7 +
    (-44090456063463491563878734969929530699074868674051835852) * X ^ 8
  )

 def recurrence1QuotientTerm3Row3Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (-11606682899585023280500753515139346201349275716294005836) +
    (29322395774292201356565048762826630913810379119105656761881) * X ^ 1 +
    (236611765958178557324734047187745026485538531454716567301004) * X ^ 2 +
    (-9460611241618435968042245157479453244295529383214386343958853) * X ^ 3 +
    (-102781130470413252385995523273271746783037040694261981642572446) * X ^ 4 +
    (1127244816946449442003244554729102453594364753437537192865450410) * X ^ 5 +
    (28890725735716409928203646354887204190695527919238693896362877446) * X ^ 6 +
    (-130261838852023535447818191463288362299389096340137138028309915663) * X ^ 7 +
    (-3050621026805329175035526847384039611998687725747260227555877872502) * X ^ 8
  )

 def recurrence1QuotientTerm3Row3Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (-3420432648179729697412594676374617880007196029586786094197749590610) +
    (340770581367860294236355306035606104665757135825891456027180344951230) * X ^ 1 +
    (380966605516570719998147882475183994188265412763834824348625239898685) * X ^ 2 +
    (-20119707554531424238614524868176285543544172331002518468647143435864522) * X ^ 3 +
    (-65716434384589222449593329477885471913965791308827122285611874676443590) * X ^ 4 +
    (1177234146138567975806558373053793203991872560401967186368519213085595123) * X ^ 5 +
    (3630770911034383198029147227704439980337810281333123249055038841627275132) * X ^ 6 +
    (-51990749470660977113842008937129478698632495562553949296414830424735843998) * X ^ 7 +
    (-168173741504118358389291349611235790404169214335140880961181954296418994922) * X ^ 8
  )

 def recurrence1QuotientTerm3Row3Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (2068295492541580401305383526374511073015922951448124114398671704063551587825) +
    (5581590712830926860834956127130766235524789738730065042643539212399082166514) * X ^ 1 +
    (-71184147440545933115774261291746708901453904859548688389496466228329780569165) * X ^ 2 +
    -((1 * 10 ^ 77 +
      37082556762012699711235118503877636349702896205874904899556762991797915234244)) * X ^ 3 +
    ((21 * 10 ^ 77 +
      31200840175045988028256145447625322794004800724739710132059886001750927482901)) * X ^ 4 +
    ((21 * 10 ^ 77 +
      37875468815102836538902584186498416633822036875223125485269881320652193949251)) * X ^ 5 +
    -((550 * 10 ^ 77 +
      60710290215538872632461708899234843720685435545729743840007429234638274351801)) * X ^ 6 +
    ((15 * 10 ^ 77 +
      58124863791598970661202756648044158947357790431210429427718783395904886157524)) * X ^ 7 +
    ((11948 * 10 ^ 77 +
      16978486009072843847315548289951319868988100442021249759558385285647444671259)) * X ^ 8
  )

 def recurrence1QuotientTerm3Row3Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    -((13425 * 10 ^ 77 +
      32121590929868995203448533736237270549738801878406247188721932753811307419775)) +
    -((212040 * 10 ^ 77 +
      21136576081019652345719614196358718139959159230711320322488340709277146558938)) * X ^ 1 +
    ((508167 * 10 ^ 77 +
      78357199361887849902277029987865912722247076434182888113440095089540618772882)) * X ^ 2 +
    ((2882737 * 10 ^ 77 +
      08460140823430783172771984839501705022097517391979344094436741006858720059807)) * X ^ 3 +
    -((12115368 * 10 ^ 77 +
      27888469478032450791555832695701271925375506519177466542942270289251042795753)) * X ^ 4 +
    -((24959666 * 10 ^ 77 +
      11116830968909300889611198372586029965888749588077332885378935696884654030239)) * X ^ 5 +
    ((209388162 * 10 ^ 77 +
      37286240705344258895000998479052338818930750571402772224051519825040953880959)) * X ^ 6 +
    -((8849198 * 10 ^ 77 +
      23930749953623130782808364382898875289069798781438955970576593127006981308599)) * X ^ 7 +
    -((2619265853 * 10 ^ 77 +
      21188535076999161760270243130677665506191753932185833759902479125820232314511)) * X ^ 8
  )

 def recurrence1QuotientTerm3Row3Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    ((4712239109 * 10 ^ 77 +
      47764677323882010183822769636489733550961788693293000711773943655999091463273)) +
    ((20983214482 * 10 ^ 77 +
      33965120062038306507305812766579870241197808134905641465985367329458952668441)) * X ^ 1 +
    -((89897444203 * 10 ^ 77 +
      10829656401738998713829975492140579802090511411680677272441904276327076942531)) * X ^ 2 +
    -((38462294680 * 10 ^ 77 +
      09913437948920342255894013073522329365095271610424231577840040704681884150107)) * X ^ 3 +
    ((940718701543 * 10 ^ 77 +
      08158457728761438238010798821036656555155800346661958510624644006115445753611)) * X ^ 4 +
    -((1575949158578 * 10 ^ 77 +
      33167482952614041432635409240673462969849238839751639759615160248759994722300)) * X ^ 5 +
    -((4798018458715 * 10 ^ 77 +
      45486301894584168922737352647418577223514221840997566580334080628409028545160)) * X ^ 6 +
    ((23119340254499 * 10 ^ 77 +
      06814004394764299326175081236841425245376525521366934516135607640445090719365)) * X ^ 7 +
    -((13704957262178 * 10 ^ 77 +
      84812485958582440435337127213413226300555221647884997571539522209803174089265)) * X ^ 8
  )

 def recurrence1QuotientTerm3Row3Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    -((136903564995254 * 10 ^ 77 +
      53216869639277042863501052424117792590368060021252091672649514548767002072181)) +
    ((403295906028652 * 10 ^ 77 +
      27070206956938565096532760945319232424736231553568280555853504631445919520636)) * X ^ 1 +
    -((50674933835567 * 10 ^ 77 +
      26067284865301245695793591656025843755897520379743430582369656456454449968673)) * X ^ 2 +
    -((2296405817452771 * 10 ^ 77 +
      73351423362842568471115811746524522083387328607597514914115827315894132338428)) * X ^ 3 +
    ((5669521506188488 * 10 ^ 77 +
      03922986271508162183258249320212979769878397269298805212034431935780105311578)) * X ^ 4 +
    -((1441874580503463 * 10 ^ 77 +
      04738938861589076329676804591346329789048262783494962276560638836594860257166)) * X ^ 5 +
    -((23952940267874693 * 10 ^ 77 +
      55915466702513820824670789612993943631911357675345445375359961102675447505447)) * X ^ 6 +
    ((63340178289245828 * 10 ^ 77 +
      46248384308398565330128764444375887070220132685382531808387190336939692491637)) * X ^ 7 +
    -((51854753989791615 * 10 ^ 77 +
      17789181820493148047440592130431399591417377604643847162248580755802377820306)) * X ^ 8
  )

 def recurrence1QuotientTerm3Row3Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    -((115655400176238919 * 10 ^ 77 +
      73468623376506378041880904973537563367246113602781813107502890498536533792195)) +
    ((446488176210386966 * 10 ^ 77 +
      95726152622531893116833896232489675183615588261762061825190585022835013826820)) * X ^ 1 +
    -((666834671588524918 * 10 ^ 77 +
      41697015223479672724130246655505379004043699947307663418699069039181181858363)) * X ^ 2 +
    ((262470464241590755 * 10 ^ 77 +
      97084827608052269320437867759224431274078124918376600846790448842992578394709)) * X ^ 3 +
    ((1053867410338676030 * 10 ^ 77 +
      57722672693388028115424961178346283175893095426325206013159566973059592810041)) * X ^ 4 +
    -((2728247006926425175 * 10 ^ 77 +
      18703589741366005802721331676618518479903734690532657894037081092704591042269)) * X ^ 5 +
    ((3343932966555828851 * 10 ^ 77 +
      90258630616761785569799696521863669192817092792466306652859474028824180386592)) * X ^ 6 +
    -((1623717940581473318 * 10 ^ 77 +
      32155006739242515106543968210946658394504954111075741210568097017988683242614)) * X ^ 7 +
    -((2205787001442655466 * 10 ^ 77 +
      92193777141524719828158232773844215577603206382028071882372846048034723931197)) * X ^ 8
  )

 def recurrence1QuotientTerm3Row3Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    ((6082940776628087793 * 10 ^ 77 +
      34128270531946953588096140877403944872742982938520010735426692233149238134948)) +
    -((7467994158265024099 * 10 ^ 77 +
      29278645973272981769888937395099221010711364332387625157976928156429518569118)) * X ^ 1 +
    ((5348171360072405379 * 10 ^ 77 +
      19482260029160062466819775275866546918927160869012738505738375259324265155141)) * X ^ 2 +
    -((1053950424000405985 * 10 ^ 77 +
      55360577603934081633765655376402899232813286393206839039321328914485499108530)) * X ^ 3 +
    -((2850163822267443793 * 10 ^ 77 +
      22927587523176752358606184610780386443463637591204606025933594685905808010421)) * X ^ 4 +
    ((4504409434426268989 * 10 ^ 77 +
      57779920873765411606298063746173804217054146096214141884228342929165745158164)) * X ^ 5 +
    -((3814860831680773206 * 10 ^ 77 +
      30640929777392347830047462837259288681127510060549826159068613255813492214556)) * X ^ 6 +
    ((1999346180224714627 * 10 ^ 77 +
      80607425933030393393361402528151903905770903601157565363340485308666714358663)) * X ^ 7 +
    -((386087289247536469 * 10 ^ 77 +
      58802116342679881935894401705215268965299135421198346586248711327027035583710)) * X ^ 8
  )

 def recurrence1QuotientTerm3Row3Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    -((410349865286452745 * 10 ^ 77 +
      50833986101364516136855269907517550725715391052267664668941221857434198019856)) +
    ((505806278271153841 * 10 ^ 77 +
      19003181124523359447399783378484431143175118841010071694944212337605654506637)) * X ^ 1 +
    -((302010348925583135 * 10 ^ 77 +
      67108839887980301411936065451109099213659502047072691944057225532277592424247)) * X ^ 2 +
    ((102051475323292336 * 10 ^ 77 +
      49429186379227891562101202454867801545789926135283765233981845964164295226439)) * X ^ 3 +
    -((4316288708293894 * 10 ^ 77 +
      47584801510508994918572247342160448022952531319501821784548545447878719542172)) * X ^ 4 +
    -((17058281025709910 * 10 ^ 77 +
      49603591709263949806369771636692120287086363643262098458773017507885789609425)) * X ^ 5 +
    ((10690929443195355 * 10 ^ 77 +
      56454761460295127840698636426464385371725285754501146842961343097404781641374)) * X ^ 6 +
    -((3147709689926140 * 10 ^ 77 +
      65092811086734479080123745388563614558154222377322832664030722741981266908338)) * X ^ 7 +
    ((136217237925467 * 10 ^ 77 +
      53785137032872316410342416580702489100104800773933039979846590041450014257050)) * X ^ 8
  )

 def recurrence1QuotientTerm3Row3Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    ((289807727752433 * 10 ^ 77 +
      48312790041335850198778108961525396198060394216090037910208319982208513125347)) +
    -((122955340802335 * 10 ^ 77 +
      68189765442519209167582851191681894531657209339816887615696652244397587738791)) * X ^ 1 +
    ((17210838570497 * 10 ^ 77 +
      99523947318646871096213697493025838612409688366943068178045531454640192003555)) * X ^ 2 +
    ((3714776525022 * 10 ^ 77 +
      29545128965450765658676462635738955559528969315817392632564596258304320745173)) * X ^ 3 +
    -((1994874271754 * 10 ^ 77 +
      06629860215303812096114727185769296678426112841670404933393881317430910428492)) * X ^ 4 +
    ((240251582246 * 10 ^ 77 +
      67117529378076931469703234665233215380409527045385271995962887685717388237879)) * X ^ 5 +
    ((43060202587 * 10 ^ 77 +
      06284810471596674745977855733425844243430930287363879374310266622335592065311)) * X ^ 6 +
    -((14839811430 * 10 ^ 77 +
      82749654744258721657698813900083944356088905932252253377116305058787502015819)) * X ^ 7 +
    ((381580208 * 10 ^ 77 +
      30931971219405403674639824267278906183964197090603896677001733566723222003664)) * X ^ 8
  )

 def recurrence1QuotientTerm3Row3Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    ((318849638 * 10 ^ 77 +
      41580685318247577063473988315129419152527664796032021461425356550430831525604)) +
    -((21312784 * 10 ^ 77 +
      76229634976940900327884407581140329879390983371832278604081961217824558184454)) * X ^ 1 +
    -((4303549 * 10 ^ 77 +
      09669773637793436932111074425307148720470103849311687708189002698707293589878)) * X ^ 2 +
    ((159667 * 10 ^ 77 +
      30175532965906953879073835314549286262475593874542679097231417645110940034018)) * X ^ 3 +
    ((42229 * 10 ^ 77 +
      83519509587029768988969554258356118410658410160020171041000926972916110004669)) * X ^ 4 +
    ((2202 * 10 ^ 77 +
      89236290819973247231094232696500463233441678009257579773155822438112254930244)) * X ^ 5 +
    ((51 * 10 ^ 77 +
      53144000112846461879701122210550999763940010189851821059951744312350185776794)) * X ^ 6 +
    (59738225181407125634182741086202012310023236343552770830049898941388155579080) * X ^ 7 +
    (333775055485191979766613157611416431581715656542584296874713495380676729440) * X ^ 8
  )

 def recurrence1QuotientTerm3Row3Band15 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 135 * (
    (721795806629928723435835279262779926165764080655905470478834695080519154) +
    (-389575737236612948150671874875526709291711772312597976354946898582261) * X ^ 1 +
    (-3195431010390873364088405322423056547869794763131655291031584637960) * X ^ 2 +
    (-2644459340133988220550759716461889921525867732514365014272908359) * X ^ 3 +
    (-401244020789550040555825860051283112275475785431142342249772) * X ^ 4 +
    (-5650763001592076482914379826107287991810759842484859862) * X ^ 5 +
    (-1189822414963444341104366191144942238909687405836) * X ^ 6
  )

 def recurrence1QuotientTerm3Row3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band3 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band4 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band5 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band6 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band7 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band8 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band9 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band10 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band11 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band12 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band13 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band14 +
  MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band15























































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band10
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band11
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band12
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band13
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band14
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band15
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band3
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band4
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band5
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band6
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band7
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band8
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm3Row3Band9


