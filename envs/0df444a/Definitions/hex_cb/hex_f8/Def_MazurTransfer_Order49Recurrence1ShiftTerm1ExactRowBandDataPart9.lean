-- Prove2me | Definitions.hex_cb.hex_f8.Def_MazurTransfer_Order49Recurrence1ShiftTerm1ExactRowBandDataPart9
-- name    : MazurTransfer_Order49Recurrence1ShiftTerm1ExactRowBandDataPart9
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:44:48.929954+00:00
-- url     : https://prove2.me/theorems/cbf8f304-fdf0-4fb5-a785-6cbafe6987c8
-- title:
--   Exact first-recurrence ShiftTerm1 data: part 9
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for ShiftTerm1 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 1 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section



































/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    (-79855619076933278288806586082688280262928) * X ^ 2 +
    (-1756663101684044643348387089577423560145500361) * X ^ 3 +
    (-96867720424727332003260209859572473961459838132) * X ^ 4 +
    (526386860410589022702470347627164317875528158140207) * X ^ 5 +
    (-70851179411787140511758954148496584508681728551194035) * X ^ 6 +
    (-869624815191661839200562838994896548206992657247194185) * X ^ 7 +
    (338803305244475824750984142051551981373766073157833590310) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    (718868830810124954928658327325544419437059260723578090467) +
    (-471628917300554200268739248585957894884723104907630415085937) * X ^ 1 +
    (-5854043923753460851020326333014448201568819454598183873504079) * X ^ 2 +
    (250110164680685852027670058537850752062551701529367640721491167) * X ^ 3 +
    (5308413046436724108411712786234974671180366579459857498385374244) * X ^ 4 +
    (-32729934346867970561477413464021601552592731198938315658149499740) * X ^ 5 +
    (-1758755136694598333754855422338731233775661847786317210596879805712) * X ^ 6 +
    (-6109606591602639891383304870333765804849983417202646822316213761976) * X ^ 7 +
    (258336989919652494889624557151451489164276340063888943379451895715678) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    (2372241369252006945762202496760647110069367582998724413050473277530105) +
    (-20301306051846089512743927282145876262167102627246047099858070983098601) * X ^ 1 +
    (-306425652218170182717367211365108198541526941595998901248685905782764034) * X ^ 2 +
    (612866249248783413277923916344878943007161966920492038044183101806974823) * X ^ 3 +
    (26022550441707106883212366959622120786914230967186296090496677272364241939) * X ^ 4 +
    (4057520275844496548718896025185533434523209210466282638480847665993434513) * X ^ 5 +
    (-1432944250451035013069268751339315295036519118559873723709892790117211336867) * X ^ 6 +
    (-2527109348002846670298989933968312973988514586989349328691573657371022369975) * X ^ 7 +
    (67878827739773620765173205759888923020131077555291036381075820010238868711351) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    ((1 * 10 ^ 77 +
      28260919476913061401092645714868360564712619198732685846912506786015449518314)) +
    -((25 * 10 ^ 77 +
      06216097986233686730827177838249811188639136340855943552348796630324487887783)) * X ^ 1 +
    -((47 * 10 ^ 77 +
      01621051115017521987769563542047166243980288570546306252449786019611566512369)) * X ^ 2 +
    ((829 * 10 ^ 77 +
      59739971763885411539291825715496420712043195677312664699158940192773481980550)) * X ^ 3 +
    ((922 * 10 ^ 77 +
      74084959365256011913757291911231914688394441486450316987089733145830958436098)) * X ^ 4 +
    -((23119 * 10 ^ 77 +
      06245146130637698963427344874932091815525022455167044466003263986048641366358)) * X ^ 5 +
    -((2752 * 10 ^ 77 +
      33965158561412714597025473311398581690324587713081339108626954842283957772239)) * X ^ 6 +
    ((544577 * 10 ^ 77 +
      21386124729062421759023137337317491966493522011238474975780155185411881811186)) * X ^ 7 +
    -((614545 * 10 ^ 77 +
      32564673787417651757244883780591733681794366298780975987289215264819179891980)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    -((10179993 * 10 ^ 77 +
      92619118460290051555402617357338663235712253041094869572935497304641474326238)) +
    ((26976844 * 10 ^ 77 +
      69966304272756307316703118317917743118913027613951839827018829596982312820345)) * X ^ 1 +
    ((136094315 * 10 ^ 77 +
      17577978822190680180725084926556018572858083786569206609669878575913186060502)) * X ^ 2 +
    -((684232512 * 10 ^ 77 +
      51387029260711118586447446036486614848557013466069454055123375175249645624985)) * X ^ 3 +
    -((849641806 * 10 ^ 77 +
      38655217908495258359070148907996091011633685253200782195906439693068214282412)) * X ^ 4 +
    ((11622487841 * 10 ^ 77 +
      27734243801540024880210334107220428365614321061830348992966811530347409196742)) * X ^ 5 +
    -((11963258913 * 10 ^ 77 +
      87416242010604047900992558416956031221219162718196049460903073479215993710838)) * X ^ 6 +
    -((124275224041 * 10 ^ 77 +
      16169682306642836520208743013217663172106841893759699741972245237477728977972)) * X ^ 7 +
    ((416338121933 * 10 ^ 77 +
      45926571914211616284034014098103719009512482777568855703617285425929299033112)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    ((475443989411 * 10 ^ 77 +
      84481061662761840791292564111988454553845385397977436892089304973008867261012)) +
    -((5557855916564 * 10 ^ 77 +
      08069618120910508982836600283231548804382483462537843393005861880830551044039)) * X ^ 1 +
    ((8415424571320 * 10 ^ 77 +
      82740322500949574314911680270495600089567371272113705338418774995119004848303)) * X ^ 2 +
    ((32187599320625 * 10 ^ 77 +
      59676050732785976636665010980433578377861646062446802715935768755793709309889)) * X ^ 3 +
    -((154625510946011 * 10 ^ 77 +
      86620230825759285407997293223364116781461831300624343442857479307017892095289)) * X ^ 4 +
    ((120505620770065 * 10 ^ 77 +
      19697637620968701440057169336641367480365278672223674923066795234120716658635)) * X ^ 5 +
    ((905726621903251 * 10 ^ 77 +
      43991011612684000089234823771595182393437959691421444968067683033661922569574)) * X ^ 6 +
    -((3237170044678084 * 10 ^ 77 +
      87171142859938280874439907103405772859349073034957087794269147127167439572784)) * X ^ 7 +
    ((2246599790224422 * 10 ^ 77 +
      85173415713360905856082292390668088497601690699019736686558371753124358507888)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band15 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 135 * (
    ((14937077615348895 * 10 ^ 77 +
      51078381141123071303734860881659694934965041397216839642499705927479398945195)) +
    -((53423178067880432 * 10 ^ 77 +
      26988994270593457487621415179443030198861135699956645655673901605983516928014)) * X ^ 1 +
    ((59662760563612403 * 10 ^ 77 +
      32029813919703717113877251897474507178622837496978174005922265756755376021813)) * X ^ 2 +
    ((117609264895879057 * 10 ^ 77 +
      06275743136707388315977851403681847523886968827721355052202050764042213935817)) * X ^ 3 +
    -((605024165247928861 * 10 ^ 77 +
      76079477456590079489435351799519535845344651676748374558602082239427062342613)) * X ^ 4 +
    ((1106574872599851831 * 10 ^ 77 +
      30889836052629289046842684104210445463596450555304946513827375604650513631653)) * X ^ 5 +
    -((500681256088565697 * 10 ^ 77 +
      94492217375326073114092183231627912670586379813905723617122059965800240457887)) * X ^ 6 +
    -((2769765566868690179 * 10 ^ 77 +
      71979967056463161347617699864860420768613227473865590690706839473558224522275)) * X ^ 7 +
    ((8904962093564534980 * 10 ^ 77 +
      43328767972926543020859285159466664689100675642832993433948496488164350536976)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band16 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 144 * (
    -((14503206944983982843 * 10 ^ 77 +
      23913009765647450516121185519568851132071112746970249324028307742178978738177)) +
    ((12644638473694339975 * 10 ^ 77 +
      18714635152447787995641329199395498943300455581140991328424277172463537227714)) * X ^ 1 +
    ((2572301032529119439 * 10 ^ 77 +
      35518169739180520934746309080803589621066844982440589325493849931292030052737)) * X ^ 2 +
    -((29241086137848383456 * 10 ^ 77 +
      30348046278931027920046066586937472602108558976005810857412228348209872843390)) * X ^ 3 +
    ((55138819457901192477 * 10 ^ 77 +
      85630209527326818862649001485774900558910502805798381129221360120206568999495)) * X ^ 4 +
    -((64332869642774077919 * 10 ^ 77 +
      26523374991766421344806862496931670490982219615557602665460132219020698008546)) * X ^ 5 +
    ((49293377908658612555 * 10 ^ 77 +
      10156331586100261141730808848839910121913741759124234828595207066836604184682)) * X ^ 6 +
    -((17861293383541858190 * 10 ^ 77 +
      58471346629717579769000221117249192216748867561047497537399527693608704720565)) * X ^ 7 +
    -((12249886085724083777 * 10 ^ 77 +
      18197874108596013003650230599364172979725739323402480837663108674591698286888)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band17 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 153 * (
    ((26958265927964627213 * 10 ^ 77 +
      09925883732641745307127901057993495309223027422160184469320380206601447325412)) +
    -((25045446417934330995 * 10 ^ 77 +
      85663524774487825923468411290898834766939222817431759740356158273471724129639)) * X ^ 1 +
    ((15663781533593099180 * 10 ^ 77 +
      42646151351310027188461263145973910949108061149329720818975825871496958881106)) * X ^ 2 +
    -((8471513517151179739 * 10 ^ 77 +
      43193362822189192265743192454501798056846580686457489825839647258272835036794)) * X ^ 3 +
    ((6537070557675820317 * 10 ^ 77 +
      54901861008479726630081996171621250026908472435721346820234693803683122310918)) * X ^ 4 +
    -((7066007722725128314 * 10 ^ 77 +
      55501672854157641696521385567990055082404285840331836106263360995135645981462)) * X ^ 5 +
    ((6526367685509073502 * 10 ^ 77 +
      99176583168905725425623311743113451299237771081530676848405069794291130730072)) * X ^ 6 +
    -((4095195130805336190 * 10 ^ 77 +
      58030619567452588018571061979556901255165670017803644906004960853234809998758)) * X ^ 7 +
    ((1212586326932454822 * 10 ^ 77 +
      86899038665488665230806138122488475709289903765571876719259928063523983192038)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band18 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 162 * (
    ((617788714680184183 * 10 ^ 77 +
      99726324706614582463598099928259502860403397192480538759828797937108710887554)) +
    -((1081289640049019128 * 10 ^ 77 +
      44080638140582832273659903546174872538433540286505762667505842374261028807300)) * X ^ 1 +
    ((762342624141135782 * 10 ^ 77 +
      97743398529979586889009136615352740964551678464911326957185936203850149402932)) * X ^ 2 +
    -((321836835388506154 * 10 ^ 77 +
      55476366189476524000790403520060093683299592324659456824120812952268785635313)) * X ^ 3 +
    ((61651487028074692 * 10 ^ 77 +
      02952874274899005825566362482730274618457816248998126813967794581897964598189)) * X ^ 4 +
    ((20916580405722873 * 10 ^ 77 +
      40002487995183791116662823258389934408093742708782998735339262509551859588259)) * X ^ 5 +
    -((22406220939581667 * 10 ^ 77 +
      11728749297984154781387932865044445888884896017063808714137347113706692318658)) * X ^ 6 +
    ((9125961318442244 * 10 ^ 77 +
      63570502615062258995665468839576303325724760913101865619662437228802774676547)) * X ^ 7 +
    -((1776454843138519 * 10 ^ 77 +
      37304591438850691004494184615775205560234103738116298547661634101291413095080)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band19 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 171 * (
    -((137802021312394 * 10 ^ 77 +
      47254734500514868473344841238580061352634972125451781035059879050424824854778)) +
    ((199744713755622 * 10 ^ 77 +
      56011265016722739725908994360742220142110432112888011906220010534063663033458)) * X ^ 1 +
    -((56398569571010 * 10 ^ 77 +
      94931784304440710133799969718603347713058043767782021195572690142664809736519)) * X ^ 2 +
    ((4318318204377 * 10 ^ 77 +
      67501981547124006360658412153281222526740207073030571607616917889752393371705)) * X ^ 3 +
    ((1734316177518 * 10 ^ 77 +
      35115304359658555329343035216668942051097965142471323816160325417010698939422)) * X ^ 4 +
    -((512040025780 * 10 ^ 77 +
      91084897559772674236417121781490734724465526321550758840089152546479966550990)) * X ^ 5 +
    ((14826210658 * 10 ^ 77 +
      89802229029938426319165963372038848425625405965448114487947610075860336669709)) * X ^ 6 +
    ((14469229231 * 10 ^ 77 +
      63453661569875435207500551086122730098020804649462737877243851967909767996163)) * X ^ 7 +
    -((1413332408 * 10 ^ 77 +
      69707899298813110090064741288420756000543025659320025752983951795298344972120)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band20 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 180 * (
    -((383022734 * 10 ^ 77 +
      36885719415692796006070960106354961097014492684899939633504166775196063641248)) +
    ((56528911 * 10 ^ 77 +
      82545638788433004488919292394460067856313970355558648781879377472649599545248)) * X ^ 1 +
    ((9163509 * 10 ^ 77 +
      06376741637101240235659519548766316637131407852360875694080745014203587086989)) * X ^ 2 +
    -((1604173 * 10 ^ 77 +
      25471773478700040803708269371779324724847588600476448613681910747522723449730)) * X ^ 3 +
    -((173163 * 10 ^ 77 +
      15105762221801277483167708625859985305207779478640847618252789337564777315199)) * X ^ 4 +
    ((26775 * 10 ^ 77 +
      30879744536373789366566280934935585718863644820182037040253567699172353516409)) * X ^ 5 +
    ((3002 * 10 ^ 77 +
      41009464094801427783135990085460414590807408994571901144859354685947348113082)) * X ^ 6 +
    -((208 * 10 ^ 77 +
      82812765153034168303204529320994996516159794790123551260898767793929019180790)) * X ^ 7 +
    -((39 * 10 ^ 77 +
      74074459099188961495519679957125407566087537854697589542246275838132034170304)) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band21 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 189 * (
    (-85742788546159368693869738713239555163239497753352186169354783626504955552928) +
    (19347091231186351111590747531910609723290180152075856725439675176900521452172) * X ^ 1 +
    (2061192217403561148603102316396143819202541379714263778936671756941626955129) * X ^ 2 +
    (106259153840408378575037366588391973416860498925343131874681798627285356905) * X ^ 3 +
    (3463418999707425178058421839736986524337098602382659550493101535395776709) * X ^ 4 +
    (76883276417732131551971216131222875701716988815978927755272386360954734) * X ^ 5 +
    (1193128647406861444358343514351453028480723641911839003575108597067629) * X ^ 6 +
    (12991172894850047741240028806015292354822545605470181285896959975202) * X ^ 7 +
    (97833167711007067274812155181555192538839963415492504250877351675) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band22 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 198 * (
    (489959528902507153355619227651178194783498689006059300626665348) +
    (1484319901433921766945266451447281031872097993903737378998466) * X ^ 1 +
    (1948253990513951206018004601916958945651618528120422149626) * X ^ 2 +
    (-2218065742037006801067320590224845600864917094033450277) * X ^ 3 +
    (-11298085503604207126606932457747570043783439761941485) * X ^ 4 +
    (-13977145770262571592655026032953880883414693428605) * X ^ 5 +
    (-6225901917273682017169389993904346500322596273) * X ^ 6 +
    (-622223823886597495830222748934771773341965) * X ^ 7 +
    (-4253590710041651421014232199399993372) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9Band23 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 207 * (
    (-63120592507577435497513102053)
  )

/-- Internal datum. -/ def recurrence1ShiftTerm1Row9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band9 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band10 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band11 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band12 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band13 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band14 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band15 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band16 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band17 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band18 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band19 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band20 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band21 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band22 +
  MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band23



































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band10
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band11
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band12
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band13
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band14
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band15
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band16
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band17
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band18
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band19
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band20
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band21
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band22
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band23
#print axioms MazurTransfer.Order49Recurrence1ShiftTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm1Row9Band9


