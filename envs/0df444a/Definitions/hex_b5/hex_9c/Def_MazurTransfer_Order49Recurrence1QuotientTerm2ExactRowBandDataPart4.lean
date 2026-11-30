-- Prove2me | Definitions.hex_b5.hex_9c.Def_MazurTransfer_Order49Recurrence1QuotientTerm2ExactRowBandDataPart4
-- name    : MazurTransfer_Order49Recurrence1QuotientTerm2ExactRowBandDataPart4
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:48:56.752192+00:00
-- url     : https://prove2.me/theorems/b59c581e-3ef2-42e0-b52c-6400865c8b06
-- title:
--   Exact first-recurrence QuotientTerm2 data: part 4
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for QuotientTerm2 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 2 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_05.hex_50.Def_MazurTransfer_Order49Recurrence1QuotientTerm2ExactRowBandDataPart1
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

































































































































 def recurrence1QuotientTerm2Row4Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (64244382456993536513464363962371015474961899433) * X ^ 2 +
    (-275689168023310268568906551628243165820523258644412) * X ^ 3 +
    (17552275075696900223022185024832787189351962088505059) * X ^ 4 +
    (10820245335547930651097901108173163195091818675267869430) * X ^ 5 +
    (-959589973083397229080514486654815044574145563908471660230) * X ^ 6 +
    (24167957644351332060995309778590463130083678506585090380142) * X ^ 7 +
    (804348986865214338039688345640896164075500806096487668703320) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (-66252548187504260718105126558101278658134603389488960369161003) +
    (-681600813390055918679994618548383506858665617064826016636105437) * X ^ 1 +
    (50039721076669491064718719442190673394905061071241251279839174921) * X ^ 2 +
    (670644464448087356560972496856466215112373835208380019603115171482) * X ^ 3 +
    (-16060645208528740275920546470142585560725276994825067940789806156909) * X ^ 4 +
    (-246451938498317323198373966914320213312005564612254070539836771857866) * X ^ 5 +
    (1694258338333553710890743985833392296628300974182287522336273571170761) * X ^ 6 +
    (59979089300800932459644278947850556994370997855529255029211211216437014) * X ^ 7 +
    (-179718041284119687750886530349670497275387921173741731599463307679482210) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (-6040128790071852801890140453584384596258521175753291070853899099048159613) +
    (-10884293157093081057608547918168261463679210927645844314457388385195537713) * X ^ 1 +
    (649016068190456559955404315629461470709541768483868693418351042830562689766) * X ^ 2 +
    (725840600537095563286916705810883195464526751403040298807984935669606208300) * X ^ 3 +
    (-37686300767892829378328314557746459851792796664731871789710347958306570912481) * X ^ 4 +
    -((1 * 10 ^ 77 +
      05441694712603565477865887252800964137905390843517510683194734445288868933321)) * X ^ 5 +
    ((22 * 10 ^ 77 +
      31821506784511214172943044925513296281352955335854200450747617721219704331710)) * X ^ 6 +
    ((47 * 10 ^ 77 +
      89801933860163078105675234607277706796476055989316205299399661656390485674671)) * X ^ 7 +
    -((990 * 10 ^ 77 +
      68168288198583388196025004581203183840803169132154986372799069513024136304977)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    -((1843 * 10 ^ 77 +
      64939800165489869316782636363085007788742404600749909562960676269747562429288)) +
    ((39092 * 10 ^ 77 +
      34796573802567342354813658336653248764998706644153028594310549121616367977213)) * X ^ 1 +
    ((39772 * 10 ^ 77 +
      96835254373560764997124845917756893508341286036261225279578454295652818916216)) * X ^ 2 +
    -((1295800 * 10 ^ 77 +
      10110901082607534071712299772432377513336020814096099853368686083379089311232)) * X ^ 3 +
    -((30536 * 10 ^ 77 +
      40173935453469161270599091676655932544073321808603930150489244751788809816909)) * X ^ 4 +
    ((36089774 * 10 ^ 77 +
      48448234256419415281143253181079455925211060441500164105850579777952403903285)) * X ^ 5 +
    -((40622711 * 10 ^ 77 +
      61691687946009000076920278950712482760632818073044312307327517721340405279375)) * X ^ 6 +
    -((818473546 * 10 ^ 77 +
      48686262346275575954883092497745335759780310683570952051850054780858836199125)) * X ^ 7 +
    ((2025988844 * 10 ^ 77 +
      96014060602553297419363047392399795959866785807285627569940886506586028043026)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    ((14267868426 * 10 ^ 77 +
      31939295397209250957202723825931279902861173884551030771789839052444002721212)) +
    -((61821374811 * 10 ^ 77 +
      17328909270814995499950056143867409117394384616480157572988489828313146633066)) * X ^ 1 +
    -((163917350711 * 10 ^ 77 +
      66239024196584477771149448429526104279535527805339729450710750083338870300112)) * X ^ 2 +
    ((1350035709639 * 10 ^ 77 +
      52568810589123666085637487372942203620597770386447333725729257958717221977360)) * X ^ 3 +
    ((311438299986 * 10 ^ 77 +
      67472616249001182261569388584667621306680967165152147832451781747245341257536)) * X ^ 4 +
    -((21318890988341 * 10 ^ 77 +
      27520271902934798552016632414983267997820030818268365918638015184718748681622)) * X ^ 5 +
    ((35242822738017 * 10 ^ 77 +
      74768784247626272762702925624207378296478529328256709724441806901158976396316)) * X ^ 6 +
    ((223774715983524 * 10 ^ 77 +
      52400369156133201350728714741186004601506270006065002217591092616783253208512)) * X ^ 7 +
    -((892415022945300 * 10 ^ 77 +
      11305430297098173354935637801441852083855724999831080560758618767759394997834)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    -((939020760045161 * 10 ^ 77 +
      15112858731993363410176766677727787507806016446237148801036985836453701919045)) +
    ((12166007463027023 * 10 ^ 77 +
      21178568002680736381859676661141534518713611349637599963182871303710861709024)) * X ^ 1 +
    -((14983410267059417 * 10 ^ 77 +
      54111015913155267138881523838939934163429964855333465867093616319238183178271)) * X ^ 2 +
    -((93372937058658759 * 10 ^ 77 +
      62906244914889098412834914586910935673684684144079702088148239260805334100356)) * X ^ 3 +
    ((344384569814191385 * 10 ^ 77 +
      15503299272738768043884694897276256398102192914065820296822930056883875373256)) * X ^ 4 +
    ((113521028072593701 * 10 ^ 77 +
      97912674703024740394285380558400705347599172033874492703004135129535153735938)) * X ^ 5 +
    -((3240036240800281175 * 10 ^ 77 +
      62195197215430912288593921500147948030547685520495356324899874210577809648112)) * X ^ 6 +
    ((6240109944780746316 * 10 ^ 77 +
      41849045077960041204496815183819324922175001342919201060239926619925701310627)) * X ^ 7 +
    ((11243374834776014070 * 10 ^ 77 +
      25832921611336328390876673036869966573930001998838897120449631565085387561812)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    -((71524968962813611104 * 10 ^ 77 +
      41804759896467701238575604221021979538802207274024071832908970233178432832014)) +
    ((85780834016029216920 * 10 ^ 77 +
      17088827349536747966187440090840944410901776172001606001215824194997040964372)) * X ^ 1 +
    ((273387633486081450261 * 10 ^ 77 +
      85652397315666948147262153538430635558614412521530747026643013858860728194336)) * X ^ 2 +
    -((1180651816867281541534 * 10 ^ 77 +
      22260780433247717645432602699595982034519862210687848268437028480463882515012)) * X ^ 3 +
    ((1198767013689259116379 * 10 ^ 77 +
      02789302556102680406006562751862331592125619691062529008069610715125438631873)) * X ^ 4 +
    ((3699721972026561430220 * 10 ^ 77 +
      88539970944511442942668127324112919345346625470363557806918749183232962922971)) * X ^ 5 +
    -((15344236034350039338847 * 10 ^ 77 +
      31615264154727977532294100223232539914917964298426606728108309299949039667165)) * X ^ 6 +
    ((19554514983272068848040 * 10 ^ 77 +
      55375050673537554624103708987109548061316891712371626408491913836274917237787)) * X ^ 7 +
    ((22487990509712012669188 * 10 ^ 77 +
      60949848314078284634465480871718031388294683266100893546054463034878884016875)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    -((141028356705221702136881 * 10 ^ 77 +
      34271992152855046075983181359314092035107949461757991131474188795630541354328)) +
    ((264210979899888215784559 * 10 ^ 77 +
      37945213875256427460367921130720232487914628803897005031582665911286337115998)) * X ^ 1 +
    -((140013276854545296482141 * 10 ^ 77 +
      61577556413292674983054437171310203359830596658459666646250364263634451092930)) * X ^ 2 +
    -((552378948371517705079579 * 10 ^ 77 +
      21887700547138283544425356148372093862674111925531425734531230189466433662976)) * X ^ 3 +
    ((1810604556430464684681415 * 10 ^ 77 +
      67756321493496025056030082325054994971007095454359115898069484678906067947712)) * X ^ 4 +
    -((2887114990266716891811427 * 10 ^ 77 +
      95602458657995678559051612800459550360859853646719009758676320498822217322084)) * X ^ 5 +
    ((2395268619860619285262211 * 10 ^ 77 +
      43078613704471111259684099913319923484432659806291702728167320407860501518042)) * X ^ 6 +
    ((736967043237995262818764 * 10 ^ 77 +
      03115079712000398796019285319152301287299443363194421843262364292943020597522)) * X ^ 7 +
    -((6002753021489580137680826 * 10 ^ 77 +
      86126788490957229695036411368314156394616055844018282881262546076446778052341)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    ((10964510871612231583048365 * 10 ^ 77 +
      90159417741783120658230146670174804739001317967768331690515007663127857312929)) +
    -((12567211828087495732462121 * 10 ^ 77 +
      81111376094667507081741498598040011954039045355783567605384645865527962025348)) * X ^ 1 +
    ((9353735425828090269689528 * 10 ^ 77 +
      02906775346127307821736124803098802447811351793899894651052166627341874434723)) * X ^ 2 +
    -((2727024642799978372942399 * 10 ^ 77 +
      57961737142831491934805680136125673252063326737104054448764839373683953662485)) * X ^ 3 +
    -((3942182136173431562597357 * 10 ^ 77 +
      38762630535603472999437597521508160545995802977287215407588571558884093746671)) * X ^ 4 +
    ((7648764072222569861838744 * 10 ^ 77 +
      07430837609896054204941913964859176707729751048378377518411999705352640172205)) * X ^ 5 +
    -((7568026217192688316108259 * 10 ^ 77 +
      20249793316287333626436820065649511664235054259619048884311711629119038894575)) * X ^ 6 +
    ((5038199895670117741941748 * 10 ^ 77 +
      77066650627722775161619126386456380833716170239807650255516960824824951278916)) * X ^ 7 +
    -((2122925605765419329063654 * 10 ^ 77 +
      56875323610158183040017589853610207645186577303012785420684679177375002036998)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    ((184172603003153600222873 * 10 ^ 77 +
      33436305376165469142491797074351273292022310926687916718891259232675018962812)) +
    ((550448965608495395864563 * 10 ^ 77 +
      23569935750148951753170353088384068955179252813514968375752017584152648515612)) * X ^ 1 +
    -((539973402382298747604224 * 10 ^ 77 +
      95888427041293777928419227210507366355497746499422739187025233999027045477100)) * X ^ 2 +
    ((304792828572305627411353 * 10 ^ 77 +
      97718636948226001605339116685095083673424733720363293680579664185291572685836)) * X ^ 3 +
    -((118346358830433200964281 * 10 ^ 77 +
      80824683510477366586973169513452635892057425271450567786442881863862311332989)) * X ^ 4 +
    ((30546220745526628204868 * 10 ^ 77 +
      71375945860057446692391370131205922708407232544856896903284174237874133196001)) * X ^ 5 +
    -((3041900500582035642676 * 10 ^ 77 +
      39227727179845936844697246342788823199093437520767905455094671072484828341814)) * X ^ 6 +
    -((2117034705845751246992 * 10 ^ 77 +
      09179341349251613798364499904959595585857801703915069423888923585712635936596)) * X ^ 7 +
    ((1970958037703804391693 * 10 ^ 77 +
      11891428147808061945525845742736171689466707074677736894379173574862011205257)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    -((1142350126851361506983 * 10 ^ 77 +
      48233885552505681707531294327626769088047367262826907107293463778153933042495)) +
    ((483650810021900448431 * 10 ^ 77 +
      96429177602093453084352573878379041904922827780825738070154837121810763740282)) * X ^ 1 +
    -((127262200989498029374 * 10 ^ 77 +
      42373603915151519626004885575210805311681797402203261518435132824607729843710)) * X ^ 2 +
    ((4731623262100942281 * 10 ^ 77 +
      37680568054504799389498202281414652304499138274865726028935340530295755597169)) * X ^ 3 +
    ((11736956045368909526 * 10 ^ 77 +
      73432646465671609215439521532150094771365175854777431594365324073450532280260)) * X ^ 4 +
    -((5000440289350573405 * 10 ^ 77 +
      91945566281494857448556957816788642695533387717700647402695442026597301924655)) * X ^ 5 +
    ((782489921362860481 * 10 ^ 77 +
      84145649533982062299340518574643004117589327764813931530649610466854981238921)) * X ^ 6 +
    ((88623185970586699 * 10 ^ 77 +
      13791246921525896678278146904071761117235272505091940103092776678085171383176)) * X ^ 7 +
    -((60483576368542764 * 10 ^ 77 +
      97851306994598426208604907683324466686885867010625497072402334074052379712329)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band15 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 135 * (
    ((7867949889121776 * 10 ^ 77 +
      36962306142274513725556279641672515039097175548205371406725141226813696376975)) +
    ((904287556292577 * 10 ^ 77 +
      74523719535599976689595597681832820131360839970647767377964568921774216224828)) * X ^ 1 +
    -((338520274107380 * 10 ^ 77 +
      20504569242263293975630333482313728583450795531362999864324654173142720211176)) * X ^ 2 +
    ((9005806145925 * 10 ^ 77 +
      91638750879636650904090579624173793040713257113402812931063008306125889359804)) * X ^ 3 +
    ((6020193679924 * 10 ^ 77 +
      54941161949237147106757352588600772448098471436328409853248570466787855594815)) * X ^ 4 +
    -((344622918118 * 10 ^ 77 +
      88354015076224730999799787355924901128729201540940378581096699582517237442373)) * X ^ 5 +
    -((71168385082 * 10 ^ 77 +
      15584338736191342518139710419389110783307529540356294934203335490582789509975)) * X ^ 6 +
    ((1964094195 * 10 ^ 77 +
      62669038348150297510240757951940256225985125331617649097192326899839378416845)) * X ^ 7 +
    ((591961668 * 10 ^ 77 +
      86272358277181412728114017725074433127840806229359962407408121471537948233547)) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band16 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 144 * (
    ((30533758 * 10 ^ 77 +
      34316157812142913013167282125291353799749779435634628098528125213303430327497)) +
    ((699975 * 10 ^ 77 +
      62469446462236279169097928208508301408692605474234592569588881118259194632834)) * X ^ 1 +
    ((7914 * 10 ^ 77 +
      78372534754071804437022483298115490361191403783621538645449468503427376892720)) * X ^ 2 +
    ((42 * 10 ^ 77 +
      79011952642440755128475973164447183976613902762217197181878506905584540450944)) * X ^ 3 +
    (8694757335551530463453517111042331935794838624567293109936599737941094542309) * X ^ 4 +
    (-6304869217983622071121444260719751580447227556751482311092518033774058384) * X ^ 5 +
    (-39649510313067810400252265070649173485778629809495228420354127147231586) * X ^ 6 +
    (-29704311119496717126137377288706058134139848872184797900465162449624) * X ^ 7 +
    (-3844023442557126336783423937853818528981785669339016794073477989) * X ^ 8
  )

 def recurrence1QuotientTerm2Row4Band17 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 153 * (
    (-38604685943195665741672103375624281672746350703521361767655) +
    (-3053381346914411272584384862171512794657090040476151) * X ^ 1
  )

 def recurrence1QuotientTerm2Row4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band4 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band5 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band6 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band7 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band8 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band9 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band10 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band11 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band12 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band13 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band14 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band15 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band16 +
  MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band17









































































































































































































































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band10
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band11
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band12
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band13
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band14
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band15
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band16
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band17
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band4
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band5
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band6
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band7
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band8
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm2ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm2Row4Band9


