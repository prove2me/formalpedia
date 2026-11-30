-- Prove2me | Definitions.hex_c2.hex_b4.Def_MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart0
-- name    : MazurTransfer_Order49Recurrence1QuotientTerm1ExactRowBandDataPart0
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T09:37:51.231478+00:00
-- url     : https://prove2.me/theorems/c2b4dbec-2fc2-4983-b6e2-217b8cced396
-- title:
--   Exact first-recurrence QuotientTerm1 data: part 0
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the original arithmetic product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs for QuotientTerm1 and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All original values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original row and band product row and band identities, normalized coefficient 1 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_4e.hex_88.Def_MazurTransfer_Order49ResultantRecurrenceData0

namespace MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/





open Polynomial

namespace MazurTorsion.Kubert.OrderSevenBacktrackingCertificate
namespace Internal.ResultantCertificate

noncomputable section

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 0 * (
    (-184) * X ^ 2 +
    (7631004) * X ^ 3 +
    (14484952186) * X ^ 4 +
    (-55163600556025) * X ^ 5 +
    (-251227360168733) * X ^ 6 +
    (11691238143196293618) * X ^ 7 +
    (-1397845068303873391834) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band1 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 9 * (
    (-267961445815386824944619) +
    (31111343557436711068695250) * X ^ 1 +
    (1532867649044137745594406900) * X ^ 2 +
    (-142553468261693396217023096433) * X ^ 3 +
    (-6278093048063306965263358202813) * X ^ 4 +
    (268078414039012666515162718742641) * X ^ 5 +
    (13892890598919991938849369298324470) * X ^ 6 +
    (-163844414032558459834067497771603851) * X ^ 7 +
    (-15009201361841749264849817805472941997) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band2 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 18 * (
    (-81650903477197812310237661864139673781) +
    (7561806738832320658965106563383870875064) * X ^ 1 +
    (123051458944161432666313329354299186641784) * X ^ 2 +
    (-1372879285293119076187015980957804459015235) * X ^ 3 +
    (-48374748101880585343994475328703626925180675) * X ^ 4 +
    (-44860932956604960335288638254132707084758647) * X ^ 5 +
    (8513950929645493671357702947034062058623991196) * X ^ 6 +
    (60746939127907847758059115460506381401985257432) * X ^ 7 +
    (-919184940752262989170198220645752936545551171228) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band3 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 27 * (
    (-9283655591739274566980158704102201761433849655238) +
    (44956897257319344259791243285723872319807686057019) * X ^ 1 +
    (1007986139731967186342696572199770322720355220120724) * X ^ 2 +
    (-1967562246662132042249833113443656315629634988862213) * X ^ 3 +
    (-61459546918663530204716290278255698876588378914676112) * X ^ 4 +
    (-11567959879772774967621082209662715581873859041250392) * X ^ 5 +
    (3340711380434504662178231617333576624347132657096419582) * X ^ 6 +
    (1548343092316727821365730245366604274504717370481426111) * X ^ 7 +
    (-131915126743889462353844539709293531354296803483821074003) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band4 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 36 * (
    (-91808322283250083533118730153281618264966442505317860193) +
    (4596332930859362027259211443029654749830800337735007541786) * X ^ 1 +
    (842526379369141197219883965214221359817803156795771127450) * X ^ 2 +
    (-131122846957099734137931489443243478992129859204336078890359) * X ^ 3 +
    (75370847077223443478591010512185838181352534522019215652075) * X ^ 4 +
    (3127375593995172363140854515196188724696936917936748988856903) * X ^ 5 +
    (-5140867488094395443350892783061596447652588348696915155045238) * X ^ 6 +
    (-58893454846615138283800869546325610762768152460981679890436422) * X ^ 7 +
    (180669641465078656141783132881502350623843836868070515311700339) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band5 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 45 * (
    (793632185092007745736583501478331341060800739937607137665158544) +
    (-4326835653655698879257335639391985520201873529386645860120671232) * X ^ 1 +
    (-5037584858863504877414689495057392378355639851411684585978295235) * X ^ 2 +
    (72824309683605571388601006721791721851486467714844270667510553339) * X ^ 3 +
    (-69966389174117124774069445156858086771929981805593619456210529893) * X ^ 4 +
    (-799087202366671824045785034162766657195760803954770167310827967166) * X ^ 5 +
    (2505549534281884520440957558573895934111939220850578220151311891770) * X ^ 6 +
    (3663264729743610762962630342537139877873895253994338586542275244879) * X ^ 7 +
    (-34750402106405590303958072995728027279382981196815127378570197904070) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band6 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 54 * (
    (42775877286126201780161333856212365546908370583638975505307398247883) +
    (224816740990191920405461129880187852635319472384232476437213818368288) * X ^ 1 +
    (-912928363343295451167236269986497195085677137771266713188322735518179) * X ^ 2 +
    (380498704983345000351697041522304936411912597487748267802413221462391) * X ^ 3 +
    (6084822455388958600902573340491530640724540613911932130097730361726749) * X ^ 4 +
    (-18101982964538633638708062756236763955269300255400273269308386271234252) * X ^ 5 +
    (5304288833395987482391409749528408265853319022047586037494079619284743) * X ^ 6 +
    (100210822548293388215853448891833463931384285083290704532741235648877332) * X ^ 7 +
    (-293062849037154105194020449252593727560624829593103551297293538856158800) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band7 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 63 * (
    (224880080654530696011152751866002910756899186054613449256426248026629168) +
    (888323581857869985695464443036462661838062101978881438123879994823214996) * X ^ 1 +
    (-3410127427123373434826064507445389476275612431035498473517050504498642902) * X ^ 2 +
    (5220156773196555553835737954174521958562976326398316151708740856061431506) * X ^ 3 +
    (-343509667469168629912757057802180455604366360952296649340009177211840809) * X ^ 4 +
    (-17821016287124281089526251413193407881601483304214144260370109270708025788) * X ^ 5 +
    (47151221821852605646118205044945730882277305945362403956319394381592688836) * X ^ 6 +
    (-67927687966579369620676034510289843503039857995583323767406459056884258961) * X ^ 7 +
    (47440950622274461386761455463235889902323642220048525377529277236064541560) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band8 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 72 * (
    (36009792108363468805603407416929686084552752270461311633739925288214339021) +
    (-164509628578523744946651289913553491341486297888796408816134918565148647069) * X ^ 1 +
    (276313087215641577784302309971927771458706866210033251533199208495541641315) * X ^ 2 +
    (-300687565800283717668909053307943492255097207736010136335831019325788127891) * X ^ 3 +
    (209916608051861655151518895235676576547231585055485263728011602037689225686) * X ^ 4 +
    (-44361004342153856385084706892671370338510340497995785101207832267576513990) * X ^ 5 +
    (-113546824991678776490770250770813002624331590188146076771143452445955617179) * X ^ 6 +
    (195166400686554402651404286125554454894815028569344625645171973124232838687) * X ^ 7 +
    (-185303455898203057172768437846613278872129398160348969297403721096558149156) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    (118566364523189470293740585495700928598358339098271345646229657739241001352) +
    (-44851797431949697111585130691997346604482591990285279729396212129579958443) * X ^ 1 +
    (-3281220177862889409898152266899320378991499756569442265278600327353928788) * X ^ 2 +
    (20347451813699949207662142899608369235490012011710961627319381709759118051) * X ^ 3 +
    (-17793611824305588235885270787596763047587635152785869651373435984123978738) * X ^ 4 +
    (9313080309574199434763506021666076542257808643728545816645977398027972871) * X ^ 5 +
    (-2758043546368186377676346170671782880064457936853754277231736107448138932) * X ^ 6 +
    (-157614881026478278596967331767083678390753430755618148331939473734592021) * X ^ 7 +
    (701502282837925185030688229047000398260100098133252292299014137091752335) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    (-421404655608952876090706359710150856478142303896419822737306896541029349) +
    (128292042596983806247228058495314911603252804448345243466167017662181664) * X ^ 1 +
    (-3891746163234461053065315133167339438906842552144441772189938491668279) * X ^ 2 +
    (-16253015885670378667714962861806674223838906951385851721734611176228736) * X ^ 3 +
    (7945917947726922373826639920224768821226302339380487809983529893804602) * X ^ 4 +
    (-1451540536229780701277719497535903438271961711896026307975641015147300) * X ^ 5 +
    (-263322703127622267153990298371745932537058569448575644677473904090748) * X ^ 6 +
    (219895183831366221612237631105826805405941546228155724045113854588866) * X ^ 7 +
    (-45020882593994781115846400514884745904729453981935198966206067563032) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    (-3474863836089244306064558411819920046368614407749698912779532169630) +
    (3567562579469540761534422623157393367408383027819608584209977686492) * X ^ 1 +
    (-534242868189062352303030461971574235124889097759629234510159116546) * X ^ 2 +
    (-70585250650633782828552150760016262432270202625974206529521535573) * X ^ 3 +
    (30575458914961669900275626782809077544286074505901989333243492366) * X ^ 4 +
    (-1187093546384652655049271379560960299698478631631985967301726920) * X ^ 5 +
    (-720828553287536211436875058838665009405066654516511308076300093) * X ^ 6 +
    (70375251048392371924008562970479200822412530367844317897322038) * X ^ 7 +
    (10429430083148217092550997388627443960726578165861196261901700) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    (-1166512363854607877134730551296004904346641135892016907721534) +
    (-128811805271821763774161887595698003173160765676021966828104) * X ^ 1 +
    (6552197881498259216868790302513577416739437569204658657053) * X ^ 2 +
    (1205113521607584914489219260991613914286830491611409014156) * X ^ 3 +
    (56520874817646314341586116349597690712737185615303264086) * X ^ 4 +
    (1231593316553781157375004593241038751266004500971952355) * X ^ 5 +
    (13443505144553541629416997077773015007387709906960543) * X ^ 6 +
    (70421424277075363898016486419507394818763704806612) * X ^ 7 +
    (136347152309327675274293336442160046063348828340) * X ^ 8
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    (-117200104196372895261835223227931422178143940) +
    (-636292956861689960314966188033542418555037) * X ^ 1 +
    (-448303393614699586600725486753037687201) * X ^ 2 +
    (-52536040845346113125555654752922972) * X ^ 3 +
    (-419619366211662130557695184221) * X ^ 4 +
    (-13335758650373091610775) * X ^ 5
  )

/-- Internal datum. -/ def recurrence1QuotientTerm1Row0 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band0 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band1 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band2 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band3 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band4 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band5 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band6 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band7 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band8 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band9 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band10 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band11 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band12 +
  MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band13



































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band0
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band1
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band10
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band11
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band12
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band13
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band2
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band3
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band4
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band5
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band6
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band7
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band8
#print axioms MazurTransfer.Order49Recurrence1QuotientTerm1ExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1QuotientTerm1Row0Band9


