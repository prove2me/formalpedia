-- Prove2me | Definitions.hex_01.hex_12.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm1ExactRowBandDataPart0
-- name    : MazurTransfer_Order49Recurrence1ExceptionalTerm1ExactRowBandDataPart0
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:37:57.54117+00:00
-- url     : https://prove2.me/theorems/011250c0-1020-4e76-b6f0-43d355934a25
-- title:
--   Exact first-recurrence ExceptionalTerm1 data: part 0
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for ExceptionalTerm1 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 1 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 0 * (
    (790) * X ^ 2 +
    (13676124) * X ^ 3 +
    (-1712467862) * X ^ 4 +
    (21963534700737) * X ^ 5 +
    (-7261923699084648) * X ^ 6 +
    (2732220522658098072) * X ^ 7 +
    (-401102513489167666338) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 9 * (
    (43337410593892437815577) +
    (-2069726525764762036558431) * X ^ 1 +
    (47559867350296195043191742) * X ^ 2 +
    (1592782485576804304437594281) * X ^ 3 +
    (-33466205046264653069340891309) * X ^ 4 +
    (-1730945002421158345067680750576) * X ^ 5 +
    (107620092570325448459138550389985) * X ^ 6 +
    (1073384026793748911358900118455989) * X ^ 7 +
    (-84370401499980531706620814339607808) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band2 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 18 * (
    (640842018322965731304670004266405030) +
    (38687754447848279960605323654289536731) * X ^ 1 +
    (-308782158365779945303992332280737715967) * X ^ 2 +
    (-13359486977895245866288391178958813165086) * X ^ 3 +
    (191029064930259149082804474726564517382326) * X ^ 4 +
    (2973434756072228014185490174498106940110645) * X ^ 5 +
    (-57552724932614233795829810466491397691706781) * X ^ 6 +
    (-508059204743907048580838607059731525240347221) * X ^ 7 +
    (19321755458207959330074576690360357879674105491) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (-137252007131638116658387392247362847676969011696) +
    (-1734381822025452502047406701438050142904847523378) * X ^ 1 +
    (74894957118596795796936015325448484698776233543528) * X ^ 2 +
    (-1751772995010118240442992061881707709535558972510715) * X ^ 3 +
    (35412235690978963157963811168923097937373628737899659) * X ^ 4 +
    (-746502241918608631762199356190782684009546944945321903) * X ^ 5 +
    (16313240816108271786760477843192037206864253013994476741) * X ^ 6 +
    (-315743656537772756282390337145046635760055664828470221682) * X ^ 7 +
    (4832756027786541883097886913934787522944159512725015139555) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (-53041412640850842862096987675412168367904247985284725200861) +
    (285508302215495026352913706286005255986167336732937310060080) * X ^ 1 +
    (3463177080819427703596956007017235141357396291003123618547837) * X ^ 2 +
    (-127666624768510133504303086406987707553817133707939428881348695) * X ^ 3 +
    (2232094666100063790595397634076572226867627942183268470068541473) * X ^ 4 +
    (-28889820172787117541941372208136606590182571653743568405573933432) * X ^ 5 +
    (305245419082527210037677408235405855097459250723043266187854360025) * X ^ 6 +
    (-2743038612650815450344068188758872030066545846234316451201076427604) * X ^ 7 +
    (21441544497140479269869940166557888865665201719921199833406164349677) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (-147821163474418083839933473897103826938981498378314873205464303677514) +
    (906645670636424617884239383388892352726704845421051931194317827712196) * X ^ 1 +
    (-4972395328917040708293992676054215248924683536197739675932739451431449) * X ^ 2 +
    (24444928174876636996496544918180640189287270050285882557364731143362313) * X ^ 3 +
    (-107756011033922870339827710600784577737737548705817593450095644234327946) * X ^ 4 +
    (424953605430208220792067533604579502489272912667738106807070367002814569) * X ^ 5 +
    (-1488752592986279977695597985059117137794645445988504980955847413808476162) * X ^ 6 +
    (4551125396658317114207114146742148113556796905564141647097495941563148842) * X ^ 7 +
    (-11604608094400400923583582096964242923869731901285524638246863734984448797) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (21510817585906856913330912103110322421726911641292714740450466163668669990) +
    (-9750753765140006044207907653339783474338516761843342503372772659945772775) * X ^ 1 +
    (-139915101586390807004689745104430416596603726317332062450938923402156765761) * X ^ 2 +
    (816466594147504406294616776519033478427127487434318846515611049585328260891) * X ^ 3 +
    (-3149777628051063292296811291571902849524312201132770635934247590348518990445) * X ^ 4 +
    (10458008998089739160494382443749166386279407617136301343591620720633473359397) * X ^ 5 +
    (-32357984964859803913326883377327901102464478458625976896831276336657234205287) * X ^ 6 +
    (88597576307371160551060715431134826860295434848723212971519315738909399623960) * X ^ 7 +
    -((1 * 10 ^ 77 +
      74314760967153732296415754549757650865208314005793506367170536186265376021230)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    (83302079315266757028119092136869726277194601480417257515029057674533632806246) +
    ((7 * 10 ^ 77 +
      31997416446870366001547597552330618475003009126385142323625570248776648797349)) * X ^ 1 +
    -((10 * 10 ^ 77 +
      84019568637302316596092606334359249921239189400681157808936454142943323016125)) * X ^ 2 +
    -((120 * 10 ^ 77 +
      70081826016898482019000173331728131185930545021619076492849903627405932462404)) * X ^ 3 +
    ((748 * 10 ^ 77 +
      72564181373150225430831684039807376930697286919127070819837242495384105554945)) * X ^ 4 +
    -((1569 * 10 ^ 77 +
      13049169867817003112635116273215574183320519746367730868850263966731901464305)) * X ^ 5 +
    -((3419 * 10 ^ 77 +
      20712961011990162475411379805062209685211510762972986126278176453243224312828)) * X ^ 6 +
    ((35335 * 10 ^ 77 +
      86628950496311378034680075566020884185071961523457020605511055540396241245536)) * X ^ 7 +
    -((110303 * 10 ^ 77 +
      45995562032376026464258152606752593149245807089768014911363930819280019507312)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    ((54152 * 10 ^ 77 +
      00376738314879913697370820971113917637626024574262569935690528501321349335578)) +
    ((1035767 * 10 ^ 77 +
      26570635038332824901509060758253239453778286634252215916965335380514381807706)) * X ^ 1 +
    -((5107088 * 10 ^ 77 +
      38119816720220165910774038905986531808510274499541146202315052281018991287200)) * X ^ 2 +
    ((11263136 * 10 ^ 77 +
      19960532024188886200976897216180669773744492359692759730457295770860534496422)) * X ^ 3 +
    ((2947180 * 10 ^ 77 +
      82411428388646281655858964528689922010830439264627875226506818030990478719798)) * X ^ 4 +
    -((123571830 * 10 ^ 77 +
      15251628879364554577287021392044955778123480922443852971351899684022633512552)) * X ^ 5 +
    ((515147499 * 10 ^ 77 +
      59971852449529573843256868520324372385262354683035102728182500714215202370990)) * X ^ 6 +
    -((1147019248 * 10 ^ 77 +
      76940090426111052946522845062457191871011110184750497126152492557674603302198)) * X ^ 7 +
    ((567375056 * 10 ^ 77 +
      31277231890435809841850124797736860595680548986511450503160988873536283676888)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    ((7112076951 * 10 ^ 77 +
      79401490883958217561247065046347269748682971246811809107606855497117052455146)) +
    -((36092405189 * 10 ^ 77 +
      48914605771197091463863776302790259516670753223417402657928861217506276581943)) * X ^ 1 +
    ((105113088097 * 10 ^ 77 +
      92271467079651661106714105955053484659422019941776216830287623001236948480291)) * X ^ 2 +
    -((198553995745 * 10 ^ 77 +
      19934733500086604210563681850273747020344652409238015040819201028841862835349)) * X ^ 3 +
    ((131529515795 * 10 ^ 77 +
      11270391522925479610026935744068486910324248720037425149956051368537981180615)) * X ^ 4 +
    ((781234523207 * 10 ^ 77 +
      13642142754996797866661617430738374683559846177351927873532396669521237467061)) * X ^ 5 +
    -((4367561138885 * 10 ^ 77 +
      30543810249439134948269648809528920450521573072827330373077149110544138398756)) * X ^ 6 +
    ((14602365550808 * 10 ^ 77 +
      93002652971282361308052858960568768061529430928815143887224061140875232144290)) * X ^ 7 +
    -((38832322582533 * 10 ^ 77 +
      89090070207303811038218828409020433677077898490078735712272191950758083061280)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    ((88757119326220 * 10 ^ 77 +
      46288972038644235977474966307229029375299142791304583073657751589136435634552)) +
    -((180370143025290 * 10 ^ 77 +
      53616509966232874677074229862005469939638707529641334298488169728708052416071)) * X ^ 1 +
    ((331952675543403 * 10 ^ 77 +
      11345367735092520638676899178525090863767275216777063209597949659922271242484)) * X ^ 2 +
    -((559596125810921 * 10 ^ 77 +
      88312118945636188950959785581032902576100905025443328271724398956486369871905)) * X ^ 3 +
    ((870694916125819 * 10 ^ 77 +
      00629610965437425335988856621258758750613651343372853565435701158485925206860)) * X ^ 4 +
    -((1257152493425446 * 10 ^ 77 +
      33332167451877421167114301646393159542041996677800972004982236755550065680009)) * X ^ 5 +
    ((1691048070804321 * 10 ^ 77 +
      96274213741764182532549852078911802593709825060596700290652370910502375527439)) * X ^ 6 +
    -((2125488374119857 * 10 ^ 77 +
      25636395773306066575019823870921730441054727419907539046009821645666379831311)) * X ^ 7 +
    ((2501938089683701 * 10 ^ 77 +
      74932124503103766837128083315074392463512864217175133021025906552291464744063)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    -((2762840342465014 * 10 ^ 77 +
      38677637664486849240597868998694862059981066322861651252617971631641483959084)) +
    ((2865875829326300 * 10 ^ 77 +
      40516303826731358235156636221653446463295957277705759098165608371243401220989)) * X ^ 1 +
    -((2795044045464538 * 10 ^ 77 +
      39389169709008047661773039787459799159727146320729230662820124688470676053114)) * X ^ 2 +
    ((2564625177850237 * 10 ^ 77 +
      65639980244075415440318476854903133463469835153175257125338972676845852466523)) * X ^ 3 +
    -((2214707819805048 * 10 ^ 77 +
      03468494532414255861667287180292725276590158992831303982050659887908766202208)) * X ^ 4 +
    ((1800131284401886 * 10 ^ 77 +
      54148609751387927750765803229187486056148266340921965566728291932735860836458)) * X ^ 5 +
    -((1376921220231942 * 10 ^ 77 +
      88118654680356667561767025431891036071268590135458555678086526533492355917903)) * X ^ 6 +
    ((990673473738567 * 10 ^ 77 +
      01581123001283486623886550988638021225793545751450734285618489935830846829670)) * X ^ 7 +
    -((669933082974563 * 10 ^ 77 +
      87386194856502051529943584483233318624216448154032867915310202207386375894389)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    ((425319371311020 * 10 ^ 77 +
      48093891485904059211748244389894068904290417824572701761037494038007338481208)) +
    -((253098375165832 * 10 ^ 77 +
      55970957694337282814986638757997311885805864392137686622449988268077275390095)) * X ^ 1 +
    ((140867019398522 * 10 ^ 77 +
      08240947386508008710341938485920862348589985697144132043212059311138431384366)) * X ^ 2 +
    -((73111950964551 * 10 ^ 77 +
      51040531682790758500863823460714111849064589601656290671400230213148704923610)) * X ^ 3 +
    ((35241114803230 * 10 ^ 77 +
      71423474550927594798597426327345837049087294931360186692436722037642859940846)) * X ^ 4 +
    -((15684375242900 * 10 ^ 77 +
      92035054673379534401680691501266894158854943253034579502073199560247038745704)) * X ^ 5 +
    ((6389661537629 * 10 ^ 77 +
      19141492587863438023745848000059196618776510172405498322495399336974044802585)) * X ^ 6 +
    -((2349952595508 * 10 ^ 77 +
      36896494798840662249814255474637483358160787661850405768511410539882464497172)) * X ^ 7 +
    ((761125215734 * 10 ^ 77 +
      24297298685266111052707694657222529037168550379074698495348020645077664633323)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    -((205920338462 * 10 ^ 77 +
      43469411225037666510652035203232183830166738044566758174045549852025908276884)) +
    ((39686067034 * 10 ^ 77 +
      38337927509130994965660405402703638854946968544888528953291090344510820432807)) * X ^ 1 +
    -((760203813 * 10 ^ 77 +
      04600071869261785188459910405945672063263326064328358106691421972598957419246)) * X ^ 2 +
    -((3957996342 * 10 ^ 77 +
      16627379780281820574669608230803084655277475456292211066008744557806023561385)) * X ^ 3 +
    ((2411479674 * 10 ^ 77 +
      92744593998321359790108959038222405132950547623577511187721337246436228973966)) * X ^ 4 +
    -((981947826 * 10 ^ 77 +
      20974743608947690362880924180081199069685030997055631325080048889182743935567)) * X ^ 5 +
    ((317082490 * 10 ^ 77 +
      51491571281923123479548062191736324460787029216434659353835121874849311816455)) * X ^ 6 +
    -((83818568 * 10 ^ 77 +
      15719293133246694702492675478703382642822824737969044335277846972393989442736)) * X ^ 7 +
    ((17686310 * 10 ^ 77 +
      73281684527256298973577706194784748375974307690175408885601462597360677270761)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    -((2620299 * 10 ^ 77 +
      49705844250788659640224037860883646238806925028928486021864883880009170507089)) +
    ((86032 * 10 ^ 77 +
      96339791528941138966413526647339439699747267973014931869230417812504208953706)) * X ^ 1 +
    ((106752 * 10 ^ 77 +
      89479855699337875421330580513899967835560104840891549246896090900645040121730)) * X ^ 2 +
    -((46316 * 10 ^ 77 +
      03354664442919827954567996908673706232575313680604988634774661536780462061849)) * X ^ 3 +
    ((12598 * 10 ^ 77 +
      04336249879553763595499408567566392651048823884131671876682827160436409377538)) * X ^ 4 +
    -((2632 * 10 ^ 77 +
      73136926013973521339518040782038372642907276926795236790471130376026838908130)) * X ^ 5 +
    ((441 * 10 ^ 77 +
      28899973035659966881989485691600489551433570286303151380031511578351458283579)) * X ^ 6 +
    -((58 * 10 ^ 77 +
      94193827136355185643035287164991035769851517771079931432677731233616921061253)) * X ^ 7 +
    ((5 * 10 ^ 77 +
      92330774125074186855748245493588102849346128180348025682839626464696386597759)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band15 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 135 * (
    (-35574614565063419528259719297758113918154611366566690337530179876265490134455) +
    (-978365598453470454451498607511597932895863916156658251591047353627590589092) * X ^ 1 +
    (592217986702413936211494227509793794645983695895672000522812088476546448036) * X ^ 2 +
    (-89208456426566192965372101135926835217480136970575434098755336289399330559) * X ^ 3 +
    (8758087574154890738506808252062405603781130070955527912533431107183132101) * X ^ 4 +
    (-623165187958218751456115741000416896281672135097879266867302354600940168) * X ^ 5 +
    (32557588337603091327819874246202586638326522562797817296005602700229058) * X ^ 6 +
    (-1221490241787731811684197876063759725140795622989694114292931610476931) * X ^ 7 +
    (31311153923775445950754889064174047772762892876370381029391083349976) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band16 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 144 * (
    (-501557317593888469707692662377152996151075091621660446842830330247) +
    (4131604342312461772360016433812630206777214688417591937058711231) * X ^ 1 +
    (-4937803117337401872304638767927626342568169848106012117602069) * X ^ 2 +
    (-150809146804451540537311148354164967359788393211685901157815) * X ^ 3 +
    (741151234742559224660453294624104052568142097991678965068) * X ^ 4 +
    (275711983293124762371699115414005976328235451056134926) * X ^ 5 +
    (-7916024056434590012797050826326519049457035239317972) * X ^ 6 +
    (16882412956823516307350457652445261892847043627891) * X ^ 7 +
    (-13303330634731623038579706100566232445315049124) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0Band17 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 153 * (
    (3798340612447861540937013863059010412445324) +
    (-322052810087490323271019489914694163705) * X ^ 1 +
    (5869800523430893045584911303131695) * X ^ 2 +
    (-13538105859997140648686396720) * X ^ 3 +
    (1172560869366113323935) * X ^ 4 +
    (-593264784840) * X ^ 5
  )

/-- Internal datum. -/ def recurrence1ExceptionalTerm1Row0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band0 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band1 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band2 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band3 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band4 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band5 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band6 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band7 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band8 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band9 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band10 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band11 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band12 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band13 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band14 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band15 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band16 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band17











































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band0
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band1
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band10
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band11
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band12
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band13
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band14
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band15
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band16
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band17
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band2
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band3
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band4
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band5
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band6
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band7
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band8
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm1Row0Band9


