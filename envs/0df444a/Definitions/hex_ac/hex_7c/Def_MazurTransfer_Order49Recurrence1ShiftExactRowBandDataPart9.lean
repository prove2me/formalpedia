-- Prove2me | Definitions.hex_ac.hex_7c.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart9
-- name    : MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart9
-- status  : Definition
-- author  : @Vas
-- created : 2026-10-07T08:38:37.887683+00:00
-- url     : https://prove2.me/theorems/ac7c9c3d-b04b-4c15-8fdc-776955864714
-- title:
--   Exact first-recurrence shift data: part 9
-- statement:
--   This part contains original polynomial data for one row, or the final aggregation of rows and bands, in the fifth shift-product identity of the first order-49 pseudo-division recurrence. Its values and public names are unchanged from the independently audited full data package. It supplies the original row and band equality proofs and asserts no polynomial identity itself.
-- source:
--   User MazurTheorem WIP 54d43d8dda8a6fcf069cc02a815f850d762c5c0c. The original unsharded data publication timed out after 300 seconds; its actual failed job is retained. This genuinely changed package is selected by the kernel dependency closure of one original row definition; the final part assembles the remaining original data. Complete original AST declarations and resolved-reference ranges preserve every mathematical command. Private visibility changes only at exact private-token ranges. All 175 values are independently kernel-compared with the pinned originals, and the combined part bodies receive a fresh audit before publication. No theorem proof or assumed equality is included. Apache-2.0 attribution retained. Named downstream consumers: original 33 shift-product row and band identities, normalized inner5 and full every-curve order49 exclusion.

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
import Definitions.hex_2e.hex_e8.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart1
import Definitions.hex_48.hex_0b.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart5
import Definitions.hex_81.hex_78.Def_MazurTransfer_Order49Recurrence1ShiftExactRowBandDataPart8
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















































































































































































































































































 def recurrence1ShiftTerm5Row9Band9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 81 * (
    (358072595940968819847008731994774248698969152) * X ^ 1 +
    (-147259375526517806716846941657005935199345592172) * X ^ 2 +
    (-280694237386089577232502852490391505365270369346585) * X ^ 3 +
    (34912551744252833115606703822580512738431978863853741) * X ^ 4 +
    (2411934050750686627992787631770425865245938405727347412) * X ^ 5 +
    (-142390429592890483517391581255266803379134434450835025611) * X ^ 6 +
    (-6058933821348856067454644084945170999143618741178318081514) * X ^ 7 +
    (96010875412176251255857525398636312127445647761032882701988) * X ^ 8
  )

 def recurrence1ShiftTerm5Row9Band10 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 90 * (
    (5241305256365987474079387938368181511400579509302851330416806) +
    (26868836655858044334287539404967554011176580629634826541600055) * X ^ 1 +
    (-2155915823672242792916054424773295451220976187167547308429953563) * X ^ 2 +
    (-15958740692536377418096452265815773223282175519482700467117376159) * X ^ 3 +
    (138419288963037385067289273673011185979575128553523706373282025006) * X ^ 4 +
    (6966187306850857245004757347212203622922328051376576891689266210665) * X ^ 5 +
    (-19689166386173613246353370684988900450654334923583670491970378996750) * X ^ 6 +
    (-488803931523799111149979161709239620213903115323197084437161770568813) * X ^ 7 +
    (-4378591592476154514132862668316712620680249271429344115251415235843656) * X ^ 8
  )

 def recurrence1ShiftTerm5Row9Band11 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 99 * (
    (60867539589661867451551283331526838402126437125315249278081814342442968) +
    (277470963873698999204438296519640173251293315253175222987964553884310642) * X ^ 1 +
    (-1687132973008105180199399523086035964078956761059020140253581108680883703) * X ^ 2 +
    (-29225883066263082771546623020831546320143698728039508309892813118444841740) * X ^ 3 +
    (79814958692827926090805280079877040074807481338090114407151203114271579595) * X ^ 4 +
    (1265323289003765460769934762724623699931504041301310018215047083442030887535) * X ^ 5 +
    (-916472464578334298632230497103483107162393763946073272467891638414339563537) * X ^ 6 +
    (-52181632950658249806548967592323505890107172558361491112094741327045594665373) * X ^ 7 +
    (10834981467510456569916493406329780527275854361516274419549169747685712103037) * X ^ 8
  )

 def recurrence1ShiftTerm5Row9Band12 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 108 * (
    ((15 * 10 ^ 77 +
      94783132878232053694386383814239204912280722149167400011538396396632959585263)) +
    (57241015416302196062342316129038633124742170711396631914141218349783640270554) * X ^ 1 +
    -((420 * 10 ^ 77 +
      37835810727531281129631084184093245772106352623326996551647804586713038206729)) * X ^ 2 +
    ((97 * 10 ^ 77 +
      68616070460806019524085624434823433894840592526109240608465501687599713235498)) * X ^ 3 +
    ((9246 * 10 ^ 77 +
      31722766278151920406147986146209427118927600955497969052393466668118871568064)) * X ^ 4 +
    -((7408 * 10 ^ 77 +
      82667014182697861137525729673640400206367418792449656887554190508924033112542)) * X ^ 5 +
    -((169350 * 10 ^ 77 +
      34101626634440138641029313234652616555741332178693842652061252326866688031628)) * X ^ 6 +
    ((280014 * 10 ^ 77 +
      65412755838485928130076461920753668897595309615998199873434283975357556013056)) * X ^ 7 +
    ((2465919 * 10 ^ 77 +
      86700558188493318425861711924314372735958339928741945535987179834529126618804)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row9Band13 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 117 * (
    -((7045696 * 10 ^ 77 +
      92341197261655000451687792360714709251428325539662706627861293152945661494162)) +
    -((25750570 * 10 ^ 77 +
      52883586173184366484751686810724480552460619015219063490054481480624846648913)) * X ^ 1 +
    ((127275774 * 10 ^ 77 +
      81223694065267828547849382219459318344685992230424600705874427216076066046581)) * X ^ 2 +
    ((126750526 * 10 ^ 77 +
      11333651377611748989471744464139799032480321716258094339419536633379428783603)) * X ^ 3 +
    -((1642278295 * 10 ^ 77 +
      68798403171843647681192988916946644623649165430773135628970174947966605476207)) * X ^ 4 +
    ((1366784273 * 10 ^ 77 +
      86709593489245677021523298858225307633471936157427769260035079931886471103642)) * X ^ 5 +
    ((13843090229 * 10 ^ 77 +
      84126327767078729112745531681976007298173058628084146423184130690166090158051)) * X ^ 6 +
    -((37592447706 * 10 ^ 77 +
      03877861135919842504687184915797590053508940358668038100677864473426464768909)) * X ^ 7 +
    -((48256392422 * 10 ^ 77 +
      89126921249551752448512265913384721637768875866613996940878382788527452605065)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row9Band14 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 126 * (
    ((394574068890 * 10 ^ 77 +
      42789000226518450148279491400932102203695254001356480082526896435038169603505)) +
    -((430635019339 * 10 ^ 77 +
      09048641054116799652102276752047427233881686786478867578228264656708663940605)) * X ^ 1 +
    -((1851797468390 * 10 ^ 77 +
      60928540516191113818417138346908833536414381637645605532510340448691507741095)) * X ^ 2 +
    ((6683742710621 * 10 ^ 77 +
      70861885724287962830704874677592337268356997862248869126792929513963447034807)) * X ^ 3 +
    -((3300984754161 * 10 ^ 77 +
      02153266611063306069318904068611476356602921505346506416892043481467318389381)) * X ^ 4 +
    -((29874276709689 * 10 ^ 77 +
      96308760891085800019979171798727564061192314762302446003167255587938903934041)) * X ^ 5 +
    ((83511090855708 * 10 ^ 77 +
      18408463041257727532993355949518898916833842484123798063498830643859768449824)) * X ^ 6 +
    -((46937515535347 * 10 ^ 77 +
      90327792172331598879084157500918209840092514121092846133796583108624248042908)) * X ^ 7 +
    -((256550975478010 * 10 ^ 77 +
      58721711203664750382723847163621483666841852631672448804383432713460399710309)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row9Band15 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 135 * (
    ((774791592712940 * 10 ^ 77 +
      51301211893696085281679303988432572570215065928492407800062255503928229634154)) +
    -((849262295681611 * 10 ^ 77 +
      79302965968611089238666379065472050550702920009999534553737857422836066458070)) * X ^ 1 +
    -((592881395141266 * 10 ^ 77 +
      85050824583118477745705679103196316028458376808933908767292082939329700142663)) * X ^ 2 +
    ((3837044436306888 * 10 ^ 77 +
      11256186079262456718308405334861502102377535871596094778844380626253052084081)) * X ^ 3 +
    -((7026742202423957 * 10 ^ 77 +
      65658500331022613627603949832089361039114234766790456239333616443626253785421)) * X ^ 4 +
    ((6577589619419627 * 10 ^ 77 +
      67802261665941833172526348921502007987766175471765191101772069389794276597315)) * X ^ 5 +
    -((87542672487169 * 10 ^ 77 +
      63953893613220495354791026393026961385510780954289279754430431912948001321964)) * X ^ 6 +
    -((10560884356299244 * 10 ^ 77 +
      78592458921473935219504244453189746707564314374193386763562193547032322674558)) * X ^ 7 +
    ((19475436055795149 * 10 ^ 77 +
      76627982587218825689273217415418895277369373029657231905271969379040605955721)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row9Band16 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 144 * (
    -((21007271303477750 * 10 ^ 77 +
      95771346843855680602762161456394291299569924405217005325029087256418414751844)) +
    ((14224129314290096 * 10 ^ 77 +
      52351213253894573899447078345027827141034869423671859708631996623204359582601)) * X ^ 1 +
    -((3370055743986348 * 10 ^ 77 +
      85595805863952949416437898419684354934566506066466171997903638324821027419731)) * X ^ 2 +
    -((5771643498745536 * 10 ^ 77 +
      52092921308718468869610883918793853137819058343458802300931145847469110121513)) * X ^ 3 +
    ((9861661183265991 * 10 ^ 77 +
      48088537607996921066498288412818190006639177752394870919053062599041750062171)) * X ^ 4 +
    -((9146325612789968 * 10 ^ 77 +
      29534790178472196371295236156191196554774248970004600161204176562174371693673)) * X ^ 5 +
    ((5928838768584128 * 10 ^ 77 +
      98541547736979089046456678141090161603974158916155517547757927629083008951788)) * X ^ 6 +
    -((2532823830497791 * 10 ^ 77 +
      79534574672341890526466157584325189759445549995600418742161985074150029243256)) * X ^ 7 +
    ((247867481907971 * 10 ^ 77 +
      81312371073417168023902720065658597355332517425596532897502824834376933004009)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row9Band17 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 153 * (
    ((705544682115837 * 10 ^ 77 +
      40065497637672461626198010129252962206510939673782925151350220002580411916570)) +
    -((742666397448676 * 10 ^ 77 +
      70632811046378794267876634503949582609755054091151722582316282248929528837015)) * X ^ 1 +
    ((426577045960385 * 10 ^ 77 +
      86934690244710375687069291445640526736597835407035930857013830750826114889188)) * X ^ 2 +
    -((140152952715543 * 10 ^ 77 +
      37512672634328985763948953475623365679756557565177235183238085050256532920292)) * X ^ 3 +
    ((3804944596912 * 10 ^ 77 +
      68423779701272006579192500302056420235675290304841155474504823055090922929910)) * X ^ 4 +
    ((23805242770318 * 10 ^ 77 +
      05328159146207250041810941021896426600261802875537155921873267450639973678668)) * X ^ 5 +
    -((13668892729341 * 10 ^ 77 +
      57289397680874407532946981199778360066244377472248399307853682804428685092678)) * X ^ 6 +
    ((3440900860087 * 10 ^ 77 +
      19451832605381347160690858270841884335239192950719032588659921069436979509867)) * X ^ 7 +
    ((68925495898 * 10 ^ 77 +
      12875087162071849366852158470698990088294714678207315971983419849680790407387)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row9Band18 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 162 * (
    -((343448083154 * 10 ^ 77 +
      85740528329908611426425548486537222097513174867121596376549937292302685424496)) +
    ((101086225774 * 10 ^ 77 +
      19315830062494169561601655385643533757890354098176029396620796056017035063912)) * X ^ 1 +
    -((4424564505 * 10 ^ 77 +
      68439770146043585823427715173567927408002998846077066745900663635173666619464)) * X ^ 2 +
    -((4350028772 * 10 ^ 77 +
      40635144151872437299773115335409432104608118129174911810944857299042040630229)) * X ^ 3 +
    ((925387187 * 10 ^ 77 +
      11556145984811884393494225043564971771690767704713499812084886300992366853498)) * X ^ 4 +
    ((34549291 * 10 ^ 77 +
      63018204589611839503611382422768467423341530034852720279963681712974364282537)) * X ^ 5 +
    -((29727925 * 10 ^ 77 +
      26772462471895935454693726628149661503300101307990312988019699713444673302606)) * X ^ 6 +
    ((814125 * 10 ^ 77 +
      80676486514318772256083883848876786303167634150869937267655442412510760265012)) * X ^ 7 +
    ((551596 * 10 ^ 77 +
      95074462418078059958878404560462708565464964029421681666172141338183824432392)) * X ^ 8
  )

 def recurrence1ShiftTerm5Row9Band19 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 171 * (
    -((8564 * 10 ^ 77 +
      97639256267928868135617531246075572996275309759996593334815787221591324948185)) +
    -((7297 * 10 ^ 77 +
      80142073838076001495216639800011196885961979715404787438721015772590810305128)) * X ^ 1 +
    -((327 * 10 ^ 77 +
      97462403579476662140766934483040297109772680901513226374963787446571835506903)) * X ^ 2 +
    ((33 * 10 ^ 77 +
      88179135798273892227617760469790375877410946757867341345484525387673441930441)) * X ^ 3 +
    ((4 * 10 ^ 77 +
      89171343798966245107724179880356887517206039129631794913079732840289967260817)) * X ^ 4 +
    (29066886109207484465533184727006042126919569086458769370552728034128903758575) * X ^ 5 +
    (1050679812281143290538013334482486948375228262924739368257519462808962332930) * X ^ 6 +
    (25421189793990166626267708539190197538213891361448751224863368530988263996) * X ^ 7 +
    (426211439153727182237672224335929076379445651189150579906318612476092644) * X ^ 8
  )

 def recurrence1ShiftTerm5Row9Band20 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 180 * (
    (4996861047753813340644736589731443752441076359643051084282162263331578) +
    (40591270884285510786058185525343147261884567713331680406564772191412) * X ^ 1 +
    (221345141827669258873448260736988833777202822349409428676585542304) * X ^ 2 +
    (750364325461945086283324151506716046671829465153793927577891042) * X ^ 3 +
    (1247493097608184668316784622980079324880433768594379914597988) * X ^ 4 +
    (-458930457251066550190133663438707347530905712797869490688) * X ^ 5 +
    (-5664321765380771300592862964717467968074897697703097511) * X ^ 6 +
    (-8802075327327532450992387753520582342615570197628513) * X ^ 7 +
    (-5123192762481756899045635815571087324026764463963) * X ^ 8
  )

 def recurrence1ShiftTerm5Row9Band21 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  X ^ 189 * (
    (-855149306609469274540052134496295474720470963) +
    (-18535212883571084365857706139855300163411) * X ^ 1 +
    (-10243282839131517111672265426857954) * X ^ 2
  )

 def recurrence1ShiftTerm5Row9 : MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.Coefficient :=
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band9 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band10 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band11 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band12 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band13 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band14 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band15 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band16 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band17 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band18 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band19 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band20 +
  MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band21





























































































































end

end Internal.ResultantCertificate
end MazurTorsion.Kubert.OrderSevenBacktrackingCertificate

end MazurTransfer.Order49Recurrence1ShiftExactRowBandData

#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band10
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band11
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band12
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band13
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band14
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band15
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band16
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band17
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band18
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band19
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band20
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band21
#print axioms MazurTransfer.Order49Recurrence1ShiftExactRowBandData.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.recurrence1ShiftTerm5Row9Band9


