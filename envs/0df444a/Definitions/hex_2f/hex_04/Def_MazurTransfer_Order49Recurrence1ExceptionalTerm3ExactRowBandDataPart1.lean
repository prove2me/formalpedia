-- Prove2me | Definitions.hex_2f.hex_04.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm3ExactRowBandDataPart1
-- name    : MazurTransfer_Order49Recurrence1ExceptionalTerm3ExactRowBandDataPart1
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:46:01.372323+00:00
-- url     : https://prove2.me/theorems/2f042271-4b70-490b-bb99-bb621afd581e
-- title:
--   Exact first-recurrence ExceptionalTerm3 data: part 1
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for ExceptionalTerm3 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 3 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_2f.hex_73.Def_MazurTransfer_Order49Recurrence1ExceptionalTerm3ExactRowBandDataPart0
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section







































 def recurrence1ExceptionalTerm3Row1Band1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 9 * (
    (-8064271992000) * X ^ 1 +
    (-35454802519418660) * X ^ 2 +
    (-113926444294415966640) * X ^ 3 +
    (-19047902955946556086864) * X ^ 4 +
    (-25763332622448461957770154) * X ^ 5 +
    (3768674460510481533147363900) * X ^ 6 +
    (-1108229339078492978342154096214) * X ^ 7 +
    (108684447089865741545175066447828) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band2 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 18 * (
    (-8824754605574319984212362435321441) +
    (289795444085456149628752839284294576) * X ^ 1 +
    (1134325800949637702352740577669198102) * X ^ 2 +
    (-618432037147658648098808924874690837239) * X ^ 3 +
    (-3112042944641172483718534363287629105306) * X ^ 4 +
    (3989036508147760709055829216182374597674802) * X ^ 5 +
    (-358088927403106720751926420586458480585867215) * X ^ 6 +
    (18963373999182577710753262373084192907677726941) * X ^ 7 +
    (-708312779956218356148727434781435347028664385797) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (19540378737694201928464221774919779425729422625970) +
    (-393938587928670576037259943966720122133614405920538) * X ^ 1 +
    (5211608408082029532236152957187694555017213433362284) * X ^ 2 +
    (-18541537236527931384861795591178465287201636343860012) * X ^ 3 +
    (-1134595500148910371616546118273658079060984498110686704) * X ^ 4 +
    (36093618791777727811051258290644318196777001379978468087) * X ^ 5 +
    (-645463000954157450777384385582513837769575588973870189793) * X ^ 6 +
    (7847671926460403448100720654497584712104436786448718313529) * X ^ 7 +
    (-58150521079224824082295593040870832416501481259600453783529) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (-33311135967454885248412384500049501645742143935696209028178) +
    (9167672899575130651360927635813044285367229844050656174621489) * X ^ 1 +
    (-177169631672674196562160168820255395337533111434622430072614031) * X ^ 2 +
    (2309726670379684925686817125344338161731922305080484170666533191) * X ^ 3 +
    (-23988764670915286128724577940791322205227784668210773331247765568) * X ^ 4 +
    (209982785512459720114784215891911961238181501090388455169578548375) * X ^ 5 +
    (-1591788615590756225020465136166599059164603583039060272245730770681) * X ^ 6 +
    (10617481050784597792368742989709521000546827244314146824725830527871) * X ^ 7 +
    (-62996923864168469603326994041458151650728014174975311565682551649676) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (335575381689121166356692249528365724055695384020735300107745554980720) +
    (-1622751005198792425546572834030197911692360641024529176205480785813782) * X ^ 1 +
    (7258223549842673748256688332859352725971009447744794276163521490770428) * X ^ 2 +
    (-31104454204376648317041082059526991019304162442686646862341895201423312) * X ^ 3 +
    (135195060627324711618531857119135695181947853105539402637120075875781058) * X ^ 4 +
    (-631661698463319478916230333982913625169644416748025688414894709172569855) * X ^ 5 +
    (3207017180142410852917499185271346194279373783390452340641493018872393030) * X ^ 6 +
    (-16867266330616058268001823635048970033820720164063964818035521626752889074) * X ^ 7 +
    (86420507943294430962767210536676019535776378502016468844303860802676435936) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (-413281154879172298340405666238048071718107535774723722893697916795985197954) +
    (1800543048853280944702337289149115190710278801689148311155634540310187547316) * X ^ 1 +
    (-7035115030698097606245375223150860192984273407669012375800285329204495293217) * X ^ 2 +
    (24261083536352725408833325105354222279219433122753675321962465125312910346650) * X ^ 3 +
    (-71946865308724902251935040045071467175960968411447407153300766714164170334967) * X ^ 4 +
    ((1 * 10 ^ 77 +
      72780108665506793678069772926197504817434400458458003494741857976444548867216)) * X ^ 5 +
    -((2 * 10 ^ 77 +
      71160841731092466316638511615481111925500287396485870280136517094750723031851)) * X ^ 6 +
    -((1 * 10 ^ 77 +
      61322191732039736590159717825786361106841286451518670705286949191416802333576)) * X ^ 7 +
    ((35 * 10 ^ 77 +
      00356475975370492809820584969540162810543587843304335919342160317094782741087)) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    -((177 * 10 ^ 77 +
      87697120669045126662187029966329179502255480169395343269591649132614905713589)) +
    ((653 * 10 ^ 77 +
      08645849610166581342255348204336950460126831965210918795454867183925323074534)) * X ^ 1 +
    -((1988 * 10 ^ 77 +
      09017813304438396422243756883323151110924200277612673568641991801606130334298)) * X ^ 2 +
    ((5322 * 10 ^ 77 +
      44955173135674855191492599204445786830403579511122744642243820375005365752808)) * X ^ 3 +
    -((13030 * 10 ^ 77 +
      37543146632984221662003321480818226591529740729143374670343330536356390109292)) * X ^ 4 +
    ((28969 * 10 ^ 77 +
      06896327073703601345787648454395897607227260796836265585794410657199444004665)) * X ^ 5 +
    -((51232 * 10 ^ 77 +
      29468166343900876471300032405644542073720102441049987733895758285049524019031)) * X ^ 6 +
    ((38211 * 10 ^ 77 +
      04795123572552191797803903939993827194990373445924873859655811486502435721916)) * X ^ 7 +
    ((119194 * 10 ^ 77 +
      48041377523007592142350177784264296772463853868915904279989434830824119556249)) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    -((224004 * 10 ^ 77 +
      54897938133921642056248649468993013908508025940077109933805001200285714800829)) +
    -((1994879 * 10 ^ 77 +
      93995444236305033593403014774000700030039536956511938219704119074679995848272)) * X ^ 1 +
    ((12467626 * 10 ^ 77 +
      65082592716905373465569886952219030215372669481280739312440937162116552119172)) * X ^ 2 +
    -((23725358 * 10 ^ 77 +
      58790114511851243462128811694530252667898690684938024731569266502955306552040)) * X ^ 3 +
    -((71066380 * 10 ^ 77 +
      57886572180989881790883850335036149008400277295764481482795325694579196175071)) * X ^ 4 +
    ((611413018 * 10 ^ 77 +
      46997367621751877133357721586088200610846578403223072059938955995818771469086)) * X ^ 5 +
    -((1724286349 * 10 ^ 77 +
      18210496404418854544136263525746027713617437376229096499235619491132847991564)) * X ^ 6 +
    ((160365158 * 10 ^ 77 +
      27997202718465780332814562523634914178562749827812922173590155898566576476378)) * X ^ 7 +
    ((18554531753 * 10 ^ 77 +
      73539904131783234140593057203642225830091212426535361598445963343487165177008)) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    -((80200439914 * 10 ^ 77 +
      53459544842456484101050216664545394318271336685253131976386094673743638778974)) +
    ((149655334827 * 10 ^ 77 +
      13065754521184695727255924398674069841153223593742217445072439601361702205662)) * X ^ 1 +
    ((153676969672 * 10 ^ 77 +
      65791382230687271715927096000929270113903415452528266120602447805161119276311)) * X ^ 2 +
    -((2070394086870 * 10 ^ 77 +
      21262179419369307806222808027219311350842652363335182163131345633014634032807)) * X ^ 3 +
    ((7456102189904 * 10 ^ 77 +
      60864692483711206762221125731518289675088914377915889143654702030146262604813)) * X ^ 4 +
    -((13905053538068 * 10 ^ 77 +
      73811129630099978243628773553526516498892247304115149732538174127870451264892)) * X ^ 5 +
    -((2728286776123 * 10 ^ 77 +
      25818419986692797661580794602729605484080330332232836893766724513982638435175)) * X ^ 6 +
    ((123901826455041 * 10 ^ 77 +
      44304238576711116746473849016818949458784848265478724979101275706017753276746)) * X ^ 7 +
    -((515240081477477 * 10 ^ 77 +
      03344349180788953909048662170957235415719666868314803871055193876586290830701)) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    ((1313988544370919 * 10 ^ 77 +
      46923050455650024525015636710985228612029849457316348692368938494136038080996)) +
    -((2030799433848465 * 10 ^ 77 +
      48138881048851513673373436711726449779006124048342094158825768035335321497792)) * X ^ 1 +
    -((185839813600741 * 10 ^ 77 +
      51396888085778882995454516561214273661630653151627174688039168291066486178975)) * X ^ 2 +
    ((14296585200696736 * 10 ^ 77 +
      07680632977231552163920702645995016272144503319129804170797930524343320377217)) * X ^ 3 +
    -((61773838303643016 * 10 ^ 77 +
      13363743750874259717035342057180628979936594381269564909664330491167026491416)) * X ^ 4 +
    ((185177407150403940 * 10 ^ 77 +
      78766977052748456121345624980876748928849959351740501579144211965414203576707)) * X ^ 5 +
    -((456240208250941398 * 10 ^ 77 +
      93200820935665961788742498202153501191477978329051710566716010991026905604280)) * X ^ 6 +
    ((978184339882056827 * 10 ^ 77 +
      96657989025565659350760509303707835176369934074738674281577004842639879176831)) * X ^ 7 +
    -((1875545578635246046 * 10 ^ 77 +
      86508210890963858882540718979217001054295953114418488760242705825235321392896)) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    ((3266597036717330002 * 10 ^ 77 +
      04669928057264300223906638098979752609260889456782390215316145234731251389620)) +
    -((5219705647608788872 * 10 ^ 77 +
      70954590005687125058166183255191185181994605708157328084425497568578916333636)) * X ^ 1 +
    ((7704326314385425659 * 10 ^ 77 +
      58875442465643561680935297981981932045892184094756960333253531672632763620806)) * X ^ 2 +
    -((10555571901999481631 * 10 ^ 77 +
      87941514721910574965678621530020765110427138388618830083607578884745533002450)) * X ^ 3 +
    ((13472790016849117433 * 10 ^ 77 +
      60719363884138214567167126764173389765432463597662735030095184552249509433869)) * X ^ 4 +
    -((16063798824980368138 * 10 ^ 77 +
      02120594778855041029457200082263515498247910419900773492467327286231474670925)) * X ^ 5 +
    ((17929107079800890132 * 10 ^ 77 +
      66790358089518986155752550021085320031046429454628267175481654070437118795810)) * X ^ 6 +
    -((18761953218206069354 * 10 ^ 77 +
      89151342531149003226512829840498867090556680356231479232265156186491304064588)) * X ^ 7 +
    ((18429955407377599000 * 10 ^ 77 +
      48716418908663329971502970297308783846459601997232210250793840291372615006333)) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    -((17008802550060926924 * 10 ^ 77 +
      79029934863367358543692893478097677273998875674578287341589930074199570821768)) +
    ((14756446288024054865 * 10 ^ 77 +
      29287774778672510473633422451223049293277247493700577015605704774142742606935)) * X ^ 1 +
    -((12039171329267969468 * 10 ^ 77 +
      34869765237931388434931919505676227059140907581086123340575553920031195735445)) * X ^ 2 +
    ((9237788764558924046 * 10 ^ 77 +
      73620039235361034448717157812709424629386065179614304713264250301374409951105)) * X ^ 3 +
    -((6665802613889914623 * 10 ^ 77 +
      56010469600272621797145095809283091108275801088536528909774059622866202737023)) * X ^ 4 +
    ((4521829219167239649 * 10 ^ 77 +
      85427859118904338457551532711302129209800680211222849006082090593445479812460)) * X ^ 5 +
    -((2882195566332268066 * 10 ^ 77 +
      01177830522893461151414072582905543339218007665965714900737984954890800870711)) * X ^ 6 +
    ((1724849348655815852 * 10 ^ 77 +
      47680116105431417041947268011280062606913971782550713046417335328931524972366)) * X ^ 7 +
    -((968186709354490400 * 10 ^ 77 +
      38517680028494336506097250577251285534371481179696595469038899090175380933237)) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    ((509078868531009280 * 10 ^ 77 +
      17126488245037504827876233630122642372035595713850349714286851390313436264827)) +
    -((250334362853023284 * 10 ^ 77 +
      48853627948759113756667526360535845936824676865868859232268218287091228358088)) * X ^ 1 +
    ((114888672418033532 * 10 ^ 77 +
      62409592070756254595417738744406373321874095020178917412869126180131747596855)) * X ^ 2 +
    -((49083730272655771 * 10 ^ 77 +
      96774388313345670648801702733816591045919243095925259074962357762777019778971)) * X ^ 3 +
    ((19457016641146572 * 10 ^ 77 +
      49320536491628862260058690339258478803306084121565248949563334893758796490586)) * X ^ 4 +
    -((7125807689754366 * 10 ^ 77 +
      98787554296174127060151544247276435691270077163206190216488424928741296453757)) * X ^ 5 +
    ((2397182397968047 * 10 ^ 77 +
      19754838893979495006954203553929834523123865728002888491210219199046018977564)) * X ^ 6 +
    -((734709797791721 * 10 ^ 77 +
      99642360054789461964806550807840163888160776770261797526848344857196644980743)) * X ^ 7 +
    ((202605686614093 * 10 ^ 77 +
      35284520023275375110619962792788717595119735768440555781575521723398983334971)) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    -((49218515130661 * 10 ^ 77 +
      87070817839172747539560751902454072630606456876401877429349502278746726715282)) +
    ((10099251221361 * 10 ^ 77 +
      37876516944931134635668081478026405689765868604790929270254683408811483013221)) * X ^ 1 +
    -((1566169033763 * 10 ^ 77 +
      75061704525078732702595307334538306544956909955081817995607446509840294892523)) * X ^ 2 +
    ((98428303173 * 10 ^ 77 +
      06941671670405594010884290528531984435317961146103319605917626786436874314916)) * X ^ 3 +
    ((44813383249 * 10 ^ 77 +
      29578960222412958211725029300448252855508342564429762246682875954697875476930)) * X ^ 4 +
    -((23616447197 * 10 ^ 77 +
      61869937718556829961523187437069556119072979395888056994217549682799003198370)) * X ^ 5 +
    ((7243129632 * 10 ^ 77 +
      30856310497460932767748716414292720040380177953958252277013266137406533919446)) * X ^ 6 +
    -((1728368641 * 10 ^ 77 +
      35032393444394918712604654292840634373020701354606361578063202646504949534295)) * X ^ 7 +
    ((343432583 * 10 ^ 77 +
      65362463219004416470250860951209215565108614196902490990217652341864603950559)) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band15 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 135 * (
    -((58130991 * 10 ^ 77 +
      28906680778574899439001846614817832980866224022437206164592492739702585773896)) +
    ((8435565 * 10 ^ 77 +
      94974210845419671295439317145196115651972567196249492073388081185933581484828)) * X ^ 1 +
    -((1047535 * 10 ^ 77 +
      11396214292593902509642868347728410764992988981304143501253221939225665200085)) * X ^ 2 +
    ((110508 * 10 ^ 77 +
      08124333985861070236670091230682001666082568498043785230619895397654960401666)) * X ^ 3 +
    -((9785 * 10 ^ 77 +
      19050359238276231037698035706094253629745305566969563035958363689408559662627)) * X ^ 4 +
    ((715 * 10 ^ 77 +
      05379461071123975769331502756456521700264095250359427342680787311840667067773)) * X ^ 5 +
    -((42 * 10 ^ 77 +
      14969076189610435095200691130759654286418510088063866117338213453611895962578)) * X ^ 6 +
    ((1 * 10 ^ 77 +
      94391857811050658457132311602590239769049347472827345286428964815014445073124)) * X ^ 7 +
    (-6729328047872985962296212071612657168773926963730963804982529870787963878254) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band16 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 144 * (
    (164879189206058711120766625831740593770520939262137300170858231443240176589) +
    (-2609088504170351354516470978762820932623510527807395315867887755087909788) * X ^ 1 +
    (22168710306563895874812846793538018202112167724681405539009141202735414) * X ^ 2 +
    (-38567064979184589176445012641018053191059763946371049360335651783005) * X ^ 3 +
    (-752400105331952569115017405199293617201981829932272059756342396142) * X ^ 4 +
    (4317772970139062669645303258193041053435227954716778340946720986) * X ^ 5 +
    (-459093602387759793205368400159269145737586126664606900797605) * X ^ 6 +
    (-43701627163935504732007145824683455621569076866217823487925) * X ^ 7 +
    (107130730395678145648268100166512270249848443864306392527) * X ^ 8
  )

 def recurrence1ExceptionalTerm3Row1Band17 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 153 * (
    (-96351946063591842564072948315990047947843148113629277) +
    (32576209336019219412664457934457809266475358938882) * X ^ 1 +
    (-3489695211643431688388911267703189272494708516) * X ^ 2 +
    (89266500353107471485834929121137749187640) * X ^ 3 +
    (-347268396922693392521678243945546220) * X ^ 4 +
    (87770832539820236028261460638) * X ^ 5 +
    (-133548073984400193279) * X ^ 6
  )

 def recurrence1ExceptionalTerm3Row1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band1 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band2 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band3 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band4 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band5 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band6 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band7 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band8 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band9 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band10 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band11 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band12 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band13 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band14 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band15 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band16 +
  MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band17







































































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band1
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band10
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band11
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band12
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band13
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band14
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band15
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band16
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band17
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band2
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band3
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band4
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band5
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band6
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band7
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band8
#print axioms MazurTransfer.Order49Recurrence1ExceptionalTerm3ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ExceptionalTerm3Row1Band9


