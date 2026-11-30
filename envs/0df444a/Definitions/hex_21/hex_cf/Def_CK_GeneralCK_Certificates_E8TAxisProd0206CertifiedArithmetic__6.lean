-- Prove2me | Definitions.hex_21.hex_cf.Def_CK_GeneralCK_Certificates_E8TAxisProd0206CertifiedArithmetic__6
-- name    : CK_GeneralCK_Certificates_E8TAxisProd0206CertifiedArithmetic__6
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-30T16:33:51.82263+00:00
-- url     : https://prove2.me/theorems/21cf9053-0478-409e-afb6-b5de86dd7425
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisProd0206CertifiedArithmetic (+5 modules: GeneralCK.Certificates.E8TAxisProd0207CertifiedArithmetic, GeneralCK.Certificates.E8TAx…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisProd0206CertifiedArithmetic (+5 modules: GeneralCK.Certificates.E8TAxisProd0207CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0208CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0209CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0210CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0211CertifiedArithmetic)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisProd0206CertifiedArithmetic (+5 modules: GeneralCK.Certificates.E8TAxisProd0207CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0208CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0209CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0210CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0211CertifiedArithmetic)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisProd0206CertifiedArithmetic (+5 modules: GeneralCK.Certificates.E8TAxisProd0207CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0208CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0209CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0210CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0211CertifiedArithmetic) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisProd0206CertifiedArithmetic (+5 modules: GeneralCK/Certificates/E8TAxisProd0207CertifiedArithmetic, GeneralCK/Certificates/E8TAxisProd0208CertifiedArithmetic, GeneralCK/Certificates/E8TAxisProd0209CertifiedArithmetic, GeneralCK/Certificates/E8TAxisProd0210CertifiedArithmetic, GeneralCK/Certificates/E8TAxisProd0211CertifiedArithmetic).lean)

import Definitions.hex_36.hex_ad.Def_CK_GeneralCK_Certificates_E8TAxisProd0192GraphCenterA__19
import Definitions.hex_95.hex_21.Def_CK_GeneralCK_Certificates_E8TAxisProd0199GraphCenterB__13
import Definitions.hex_94.hex_b8.Def_CK_GeneralCK_Certificates_E8TAxisProd0195GraphCenterC__17
import Definitions.hex_8c.hex_42.Def_CK_GeneralCK_Certificates_E8TAxisProd0197GraphCenterD__13
import Definitions.hex_fc.hex_c8.Def_CK_GeneralCK_Certificates_E8TAxisProd0197GraphWholeA__13
import Definitions.hex_eb.hex_a9.Def_CK_GeneralCK_Certificates_E8TAxisProd0194GraphWholeB__15
import Definitions.hex_67.hex_e9.Def_CK_GeneralCK_Certificates_E8TAxisProd0199GraphWholeC__13
import Definitions.hex_46.hex_1f.Def_CK_GeneralCK_Certificates_E8TAxisProd0194GraphWholeD__14
import Definitions.hex_a6.hex_40.Def_CK_GeneralCK_Certificates_E8TAxisFirstCellBridge
import Definitions.hex_5d.hex_8b.Def_CK_GeneralCK_Certificates_E8TAxisProd0201Geometry__15
import Definitions.hex_fd.hex_b2.Def_CK_GeneralCK_Certificates_E8TAxisGeneralCenteredTaylor
import Definitions.hex_67.hex_4e.Def_CK_GeneralCK_Certificates_E8TAxisProd0208GraphWholeD__10
import Definitions.hex_b5.hex_9c.Def_CK_GeneralCK_Certificates_E8TAxisProd0209GraphWholeB__10
import Definitions.hex_d6.hex_d8.Def_CK_GeneralCK_Certificates_E8TAxisProd0210GraphCenterD__11
import Definitions.hex_da.hex_fc.Def_CK_GeneralCK_Certificates_E8TAxisProd0210GraphWholeA__10
import Definitions.hex_68.hex_1a.Def_CK_GeneralCK_Certificates_E8TAxisProd0211GraphCenterA__9

-- ===== source module GeneralCK.Certificates.E8TAxisProd0206CertifiedArithmetic =====
section

/-! Exact checked mixed outputs from the eight padded stable graphs.
Generated by scripts/e8_taxis_emit_certified_arithmetic.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0206CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev precision := 160

def centerBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0206GraphCenterA.qJetBox,
   E8TAxisProd0206GraphCenterB.qJetBox,
   E8TAxisProd0206GraphCenterC.qJetBox,
   E8TAxisProd0206GraphCenterD.qJetBox⟩

def wholeBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0206GraphWholeA.qJetBox,
   E8TAxisProd0206GraphWholeB.qJetBox,
   E8TAxisProd0206GraphWholeC.qJetBox,
   E8TAxisProd0206GraphWholeD.qJetBox⟩

def coeff : ℕ → ℕ → DyadicInterval precision
  | 0, 1 => ⟨53618663563295559272368154003339353073300349, 53618663563295559272368154003344196749255920⟩
  | 0, 2 => ⟨281722075580358263950596930688510353480545016, 281722075580358263950596930688521118150104264⟩
  | 1, 1 => ⟨283339675824467732090712153907687590041532764, 283339675824467732090712153907702193131455008⟩
  | 0, 3 => ⟨866844991387413725781213538583530159357714599, 866844991387413725781213538583555651327205982⟩
  | 1, 2 => ⟨1301282773545455344951807259009559896814422678, 1301282773545455344951807259009594637106270162⟩
  | 2, 1 => ⟨1307440720785899213568765518403692008489282475, 1307440720785899213568765518403746002003190921⟩
  | 0, 4 => ⟨1978888950428948195600364866679501104909644807, 1978888950428948195600364866679570107127363164⟩
  | 1, 3 => ⟨3625186277902643718235683908485894936928213406, 3625186277902643718235683908485992311103883535⟩
  | 2, 2 => ⟨5277672774045884848787076408738933864505907016, 5277672774045884848787076408739088557409267114⟩
  | 3, 1 => ⟨5298408451293300810997446430164441677415098819, 5298408451293300810997446430164698874263206920⟩
  | 0, 5 => ⟨-14561235452715863945444935778591523633665391897196, 14673636993799462545129314904507920566797320655860⟩
  | 1, 4 => ⟨-26949773993706585851172322650664487166390611426915, 27060531093452709972345631916320549342653761822474⟩
  | 2, 3 => ⟨-50191025791151475249802353610994145364839559895891, 50299519918230331157389381238672295494012192568463⟩
  | 3, 2 => ⟨-93681562383042361324082923793811727830042457909764, 93791362864533427092138229237800686128749497995686⟩
  | 4, 1 => ⟨-174895818734047459732948368387626151488633277745397, 175020686377573755020085478008433036723031290586019⟩
  | _, _ => ofInt precision 0

def data : Data precision :=
  ⟨E8TAxisProd0206Geometry.ds, E8TAxisProd0206Geometry.dt, coeff⟩

theorem center_0_1_checked :
    centerBoxes.coeff 0 1 = data.coeff 0 1 := by decide

theorem center_0_2_checked :
    centerBoxes.coeff 0 2 = data.coeff 0 2 := by decide

theorem center_1_1_checked :
    centerBoxes.coeff 1 1 = data.coeff 1 1 := by decide

theorem center_0_3_checked :
    centerBoxes.coeff 0 3 = data.coeff 0 3 := by decide

theorem center_1_2_checked :
    centerBoxes.coeff 1 2 = data.coeff 1 2 := by decide

theorem center_2_1_checked :
    centerBoxes.coeff 2 1 = data.coeff 2 1 := by decide

theorem center_0_4_checked :
    centerBoxes.coeff 0 4 = data.coeff 0 4 := by decide

theorem center_1_3_checked :
    centerBoxes.coeff 1 3 = data.coeff 1 3 := by decide

theorem center_2_2_checked :
    centerBoxes.coeff 2 2 = data.coeff 2 2 := by decide

theorem center_3_1_checked :
    centerBoxes.coeff 3 1 = data.coeff 3 1 := by decide

theorem whole_0_5_checked :
    wholeBoxes.coeff 0 5 = data.coeff 0 5 := by decide

theorem whole_1_4_checked :
    wholeBoxes.coeff 1 4 = data.coeff 1 4 := by decide

theorem whole_2_3_checked :
    wholeBoxes.coeff 2 3 = data.coeff 2 3 := by decide

theorem whole_3_2_checked :
    wholeBoxes.coeff 3 2 = data.coeff 3 2 := by decide

theorem whole_4_1_checked :
    wholeBoxes.coeff 4 1 = data.coeff 4 1 := by decide

theorem replay_positive : data.replay.positiveCheck = true := by decide

theorem replay_lo : data.replay.lo = 36121508081277673481581818424690957982637427 := by decide

theorem centerEnclosed_of_contains {s t : ℝ} (h : centerBoxes.ContainsAt s t) :
    data.CenterEnclosed (mixed qJet s t) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
  · rw [← center_0_1_checked]
    exact InverseBoxes.coeff_sound h 0 1
  · rw [← center_0_2_checked]
    exact InverseBoxes.coeff_sound h 0 2
  · rw [← center_1_1_checked]
    exact InverseBoxes.coeff_sound h 1 1
  · rw [← center_0_3_checked]
    exact InverseBoxes.coeff_sound h 0 3
  · rw [← center_1_2_checked]
    exact InverseBoxes.coeff_sound h 1 2
  · rw [← center_2_1_checked]
    exact InverseBoxes.coeff_sound h 2 1
  · rw [← center_0_4_checked]
    exact InverseBoxes.coeff_sound h 0 4
  · rw [← center_1_3_checked]
    exact InverseBoxes.coeff_sound h 1 3
  · rw [← center_2_2_checked]
    exact InverseBoxes.coeff_sound h 2 2
  · rw [← center_3_1_checked]
    exact InverseBoxes.coeff_sound h 3 1

theorem wholeEnclosed_of_contains {s t : ℝ} (h : wholeBoxes.ContainsAt s t) :
    data.RemainderEnclosed (mixed qJet s t) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_⟩
  · rw [← whole_0_5_checked]
    exact InverseBoxes.coeff_sound h 0 5
  · rw [← whole_1_4_checked]
    exact InverseBoxes.coeff_sound h 1 4
  · rw [← whole_2_3_checked]
    exact InverseBoxes.coeff_sound h 2 3
  · rw [← whole_3_2_checked]
    exact InverseBoxes.coeff_sound h 3 2
  · rw [← whole_4_1_checked]
    exact InverseBoxes.coeff_sound h 4 1

#print axioms center_0_1_checked
#print axioms whole_4_1_checked
#print axioms replay_positive
#print axioms centerEnclosed_of_contains
end GeneralCK.Certificates.E8TAxisProd0206CertifiedArithmetic

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0207CertifiedArithmetic =====
section

/-! Exact checked mixed outputs from the eight padded stable graphs.
Generated by scripts/e8_taxis_emit_certified_arithmetic.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0207CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev precision := 160

def centerBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0207GraphCenterA.qJetBox,
   E8TAxisProd0207GraphCenterB.qJetBox,
   E8TAxisProd0207GraphCenterC.qJetBox,
   E8TAxisProd0207GraphCenterD.qJetBox⟩

def wholeBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0207GraphWholeA.qJetBox,
   E8TAxisProd0207GraphWholeB.qJetBox,
   E8TAxisProd0207GraphWholeC.qJetBox,
   E8TAxisProd0207GraphWholeD.qJetBox⟩

def coeff : ℕ → ℕ → DyadicInterval precision
  | 0, 1 => ⟨38259680416193599595123154731931516741112914, 38259680416193599595123154731935908178302067⟩
  | 0, 2 => ⟨209958455490891555910923688918086648091728711, 209958455490891555910923688918096336837034390⟩
  | 1, 1 => ⟨211229166229134549320050852295672666901988770, 211229166229134549320050852295685623922431175⟩
  | 0, 3 => ⟨665062949943699321737136865191089031953979068, 665062949943699321737136865191111513225948249⟩
  | 1, 2 => ⟨1006408406866428027594173589270253847674911550, 1006408406866428027594173589270283957460037043⟩
  | 2, 1 => ⟨1011389353608941950083770395360052827467644270, 1011389353608941950083770395360099145757577142⟩
  | 0, 4 => ⟨1528086088024520301253839915842720235038455108, 1528086088024520301253839915842780794379237155⟩
  | 1, 3 => ⟨2859628221745870465187700655000845225851779863, 2859628221745870465187700655000929176275924229⟩
  | 2, 2 => ⟨4196402101766649776579348178416739240580297718, 4196402101766649776579348178416871234692972959⟩
  | 3, 1 => ⟨4213446473385469586650444246532117567870524699, 4213446473385469586650444246532335632473312298⟩
  | 0, 5 => ⟨-12029130887107294236812101813936084420681245010975, 12114195188783582514367136401559549569487121033957⟩
  | 1, 4 => ⟨-22155611369910999011270892925321151169191662634005, 22229713652699933154552818007080882230444603112224⟩
  | 2, 3 => ⟨-41079806843178830569511516523437219855228437377743, 41139444616001702666652229442764754265363690683315⟩
  | 3, 2 => ⟨-76337547954844520350908123688130125115515147458629, 76385737260763656368967308016406113611320973218371⟩
  | 4, 1 => ⟨-141860244201139727336739281125913238255914931341135, 141921137362905872300146899077369432425326150619690⟩
  | _, _ => ofInt precision 0

def data : Data precision :=
  ⟨E8TAxisProd0207Geometry.ds, E8TAxisProd0207Geometry.dt, coeff⟩

theorem center_0_1_checked :
    centerBoxes.coeff 0 1 = data.coeff 0 1 := by decide

theorem center_0_2_checked :
    centerBoxes.coeff 0 2 = data.coeff 0 2 := by decide

theorem center_1_1_checked :
    centerBoxes.coeff 1 1 = data.coeff 1 1 := by decide

theorem center_0_3_checked :
    centerBoxes.coeff 0 3 = data.coeff 0 3 := by decide

theorem center_1_2_checked :
    centerBoxes.coeff 1 2 = data.coeff 1 2 := by decide

theorem center_2_1_checked :
    centerBoxes.coeff 2 1 = data.coeff 2 1 := by decide

theorem center_0_4_checked :
    centerBoxes.coeff 0 4 = data.coeff 0 4 := by decide

theorem center_1_3_checked :
    centerBoxes.coeff 1 3 = data.coeff 1 3 := by decide

theorem center_2_2_checked :
    centerBoxes.coeff 2 2 = data.coeff 2 2 := by decide

theorem center_3_1_checked :
    centerBoxes.coeff 3 1 = data.coeff 3 1 := by decide

theorem whole_0_5_checked :
    wholeBoxes.coeff 0 5 = data.coeff 0 5 := by decide

theorem whole_1_4_checked :
    wholeBoxes.coeff 1 4 = data.coeff 1 4 := by decide

theorem whole_2_3_checked :
    wholeBoxes.coeff 2 3 = data.coeff 2 3 := by decide

theorem whole_3_2_checked :
    wholeBoxes.coeff 3 2 = data.coeff 3 2 := by decide

theorem whole_4_1_checked :
    wholeBoxes.coeff 4 1 = data.coeff 4 1 := by decide

theorem replay_positive : data.replay.positiveCheck = true := by decide

theorem replay_lo : data.replay.lo = 24697576170521065370522516308662324523217611 := by decide

theorem centerEnclosed_of_contains {s t : ℝ} (h : centerBoxes.ContainsAt s t) :
    data.CenterEnclosed (mixed qJet s t) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
  · rw [← center_0_1_checked]
    exact InverseBoxes.coeff_sound h 0 1
  · rw [← center_0_2_checked]
    exact InverseBoxes.coeff_sound h 0 2
  · rw [← center_1_1_checked]
    exact InverseBoxes.coeff_sound h 1 1
  · rw [← center_0_3_checked]
    exact InverseBoxes.coeff_sound h 0 3
  · rw [← center_1_2_checked]
    exact InverseBoxes.coeff_sound h 1 2
  · rw [← center_2_1_checked]
    exact InverseBoxes.coeff_sound h 2 1
  · rw [← center_0_4_checked]
    exact InverseBoxes.coeff_sound h 0 4
  · rw [← center_1_3_checked]
    exact InverseBoxes.coeff_sound h 1 3
  · rw [← center_2_2_checked]
    exact InverseBoxes.coeff_sound h 2 2
  · rw [← center_3_1_checked]
    exact InverseBoxes.coeff_sound h 3 1

theorem wholeEnclosed_of_contains {s t : ℝ} (h : wholeBoxes.ContainsAt s t) :
    data.RemainderEnclosed (mixed qJet s t) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_⟩
  · rw [← whole_0_5_checked]
    exact InverseBoxes.coeff_sound h 0 5
  · rw [← whole_1_4_checked]
    exact InverseBoxes.coeff_sound h 1 4
  · rw [← whole_2_3_checked]
    exact InverseBoxes.coeff_sound h 2 3
  · rw [← whole_3_2_checked]
    exact InverseBoxes.coeff_sound h 3 2
  · rw [← whole_4_1_checked]
    exact InverseBoxes.coeff_sound h 4 1

#print axioms center_0_1_checked
#print axioms whole_4_1_checked
#print axioms replay_positive
#print axioms centerEnclosed_of_contains
end GeneralCK.Certificates.E8TAxisProd0207CertifiedArithmetic

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0208CertifiedArithmetic =====
section

/-! Exact checked mixed outputs from the eight padded stable graphs.
Generated by scripts/e8_taxis_emit_certified_arithmetic.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0208CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev precision := 160

def centerBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0208GraphCenterA.qJetBox,
   E8TAxisProd0208GraphCenterB.qJetBox,
   E8TAxisProd0208GraphCenterC.qJetBox,
   E8TAxisProd0208GraphCenterD.qJetBox⟩

def wholeBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0208GraphWholeA.qJetBox,
   E8TAxisProd0208GraphWholeB.qJetBox,
   E8TAxisProd0208GraphWholeC.qJetBox,
   E8TAxisProd0208GraphWholeD.qJetBox⟩

def coeff : ℕ → ℕ → DyadicInterval precision
  | 0, 1 => ⟨96968757971916392556828907984909002614017533512, 96968757971916392556828907984909500751461582341⟩
  | 0, 2 => ⟨261389605475682994991490359197464489381998587840, 261389605475682994991490359197466590267127916964⟩
  | 1, 1 => ⟨264503181971740957552129976321697581114095340872, 264503181971740957552129976321701482706512870903⟩
  | 0, 3 => ⟨491098326176898985215578544423512903730813435081, 491098326176898985215578544423520075824124032912⟩
  | 1, 2 => ⟨655275355747894451674524254911800131761639018582, 655275355747894451674524254911813313495988617642⟩
  | 2, 1 => ⟨662222323410122517022865112493608626667302331554, 662222323410122517022865112493633094382929406683⟩
  | 0, 4 => ⟨776019939237455571197905995775463139141266083898, 776019939237455571197905995775489094999311279515⟩
  | 1, 3 => ⟨1138613554385308398473157951475760872710678052694, 1138613554385308398473157951475809000650019782477⟩
  | 2, 2 => ⟨1504367049518269747105221919682224320205686050062, 1504367049518269747105221919682314426050323380506⟩
  | 3, 1 => ⟨1518755232699669678071218526536685662981437333912, 1518755232699669678071218526536855510892135680659⟩
  | 0, 5 => ⟨-4768488065273950297451442139081122328576238255017298, 4789907210869068906569838629061767012559599491890951⟩
  | 1, 4 => ⟨-9383663054649160872346818798229923193431740948349119, 9415884273291220737780044696643772369386280324009045⟩
  | 2, 3 => ⟨-18482300531872564566376595544138624450512988078700767, 18528680519867151555211662468703884894476667187680581⟩
  | 3, 2 => ⟨-36426815760747975397930507376722324023990886094281317, 36487717104243979983615919555020136556250272432355837⟩
  | 4, 1 => ⟨-71832198980974116372425644045259358350064521200898320, 71894742380632070971078775177396773493746797407121516⟩
  | _, _ => ofInt precision 0

def data : Data precision :=
  ⟨E8TAxisProd0208Geometry.ds, E8TAxisProd0208Geometry.dt, coeff⟩

theorem center_0_1_checked :
    centerBoxes.coeff 0 1 = data.coeff 0 1 := by decide

theorem center_0_2_checked :
    centerBoxes.coeff 0 2 = data.coeff 0 2 := by decide

theorem center_1_1_checked :
    centerBoxes.coeff 1 1 = data.coeff 1 1 := by decide

theorem center_0_3_checked :
    centerBoxes.coeff 0 3 = data.coeff 0 3 := by decide

theorem center_1_2_checked :
    centerBoxes.coeff 1 2 = data.coeff 1 2 := by decide

theorem center_2_1_checked :
    centerBoxes.coeff 2 1 = data.coeff 2 1 := by decide

theorem center_0_4_checked :
    centerBoxes.coeff 0 4 = data.coeff 0 4 := by decide

theorem center_1_3_checked :
    centerBoxes.coeff 1 3 = data.coeff 1 3 := by decide

theorem center_2_2_checked :
    centerBoxes.coeff 2 2 = data.coeff 2 2 := by decide

theorem center_3_1_checked :
    centerBoxes.coeff 3 1 = data.coeff 3 1 := by decide

theorem whole_0_5_checked :
    wholeBoxes.coeff 0 5 = data.coeff 0 5 := by decide

theorem whole_1_4_checked :
    wholeBoxes.coeff 1 4 = data.coeff 1 4 := by decide

theorem whole_2_3_checked :
    wholeBoxes.coeff 2 3 = data.coeff 2 3 := by decide

theorem whole_3_2_checked :
    wholeBoxes.coeff 3 2 = data.coeff 3 2 := by decide

theorem whole_4_1_checked :
    wholeBoxes.coeff 4 1 = data.coeff 4 1 := by decide

theorem replay_positive : data.replay.positiveCheck = true := by decide

theorem replay_lo : data.replay.lo = 91601679079790234151803031727349397090266123020 := by decide

theorem centerEnclosed_of_contains {s t : ℝ} (h : centerBoxes.ContainsAt s t) :
    data.CenterEnclosed (mixed qJet s t) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
  · rw [← center_0_1_checked]
    exact InverseBoxes.coeff_sound h 0 1
  · rw [← center_0_2_checked]
    exact InverseBoxes.coeff_sound h 0 2
  · rw [← center_1_1_checked]
    exact InverseBoxes.coeff_sound h 1 1
  · rw [← center_0_3_checked]
    exact InverseBoxes.coeff_sound h 0 3
  · rw [← center_1_2_checked]
    exact InverseBoxes.coeff_sound h 1 2
  · rw [← center_2_1_checked]
    exact InverseBoxes.coeff_sound h 2 1
  · rw [← center_0_4_checked]
    exact InverseBoxes.coeff_sound h 0 4
  · rw [← center_1_3_checked]
    exact InverseBoxes.coeff_sound h 1 3
  · rw [← center_2_2_checked]
    exact InverseBoxes.coeff_sound h 2 2
  · rw [← center_3_1_checked]
    exact InverseBoxes.coeff_sound h 3 1

theorem wholeEnclosed_of_contains {s t : ℝ} (h : wholeBoxes.ContainsAt s t) :
    data.RemainderEnclosed (mixed qJet s t) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_⟩
  · rw [← whole_0_5_checked]
    exact InverseBoxes.coeff_sound h 0 5
  · rw [← whole_1_4_checked]
    exact InverseBoxes.coeff_sound h 1 4
  · rw [← whole_2_3_checked]
    exact InverseBoxes.coeff_sound h 2 3
  · rw [← whole_3_2_checked]
    exact InverseBoxes.coeff_sound h 3 2
  · rw [← whole_4_1_checked]
    exact InverseBoxes.coeff_sound h 4 1

#print axioms center_0_1_checked
#print axioms whole_4_1_checked
#print axioms replay_positive
#print axioms centerEnclosed_of_contains
end GeneralCK.Certificates.E8TAxisProd0208CertifiedArithmetic

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0209CertifiedArithmetic =====
section

/-! Exact checked mixed outputs from the eight padded stable graphs.
Generated by scripts/e8_taxis_emit_certified_arithmetic.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0209CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev precision := 160

def centerBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0209GraphCenterA.qJetBox,
   E8TAxisProd0209GraphCenterB.qJetBox,
   E8TAxisProd0209GraphCenterC.qJetBox,
   E8TAxisProd0209GraphCenterD.qJetBox⟩

def wholeBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0209GraphWholeA.qJetBox,
   E8TAxisProd0209GraphWholeB.qJetBox,
   E8TAxisProd0209GraphWholeC.qJetBox,
   E8TAxisProd0209GraphWholeD.qJetBox⟩

def coeff : ℕ → ℕ → DyadicInterval precision
  | 0, 1 => ⟨87879278628103015602148257803611040611797480844, 87879278628103015602148257803611490249103439822⟩
  | 0, 2 => ⟨238787820737693518561537594976785811042490685593, 238787820737693518561537594976787696675704762439⟩
  | 1, 1 => ⟨241660814573292291923699387078929722077870023810, 241660814573292291923699387078933217565179592502⟩
  | 0, 3 => ⟨451716318399499716407436480232146287241739599852, 451716318399499716407436480232152703289585555517⟩
  | 1, 2 => ⟨603226437299886438490931563873053384379941610894, 603226437299886438490931563873065156105443264458⟩
  | 2, 1 => ⟨609674356095441432576614729670751472727174312752, 609674356095441432576614729670773291335079147855⟩
  | 0, 4 => ⟨717554553656427491729959153897065001557286068564, 717554553656427491729959153897088111726223844676⟩
  | 1, 3 => ⟨1054108970212591228877362622148081459334751122500, 1054108970212591228877362622148124249865990951664⟩
  | 2, 2 => ⟨1393608931337672847566344700740880555936181264342, 1393608931337672847566344700740960574111788982379⟩
  | 3, 1 => ⟨1407005579878897788463384507853750789049796875684, 1407005579878897788463384507853901454037665997945⟩
  | 0, 5 => ⟨-4345418811405766052345162648062038859312613899610027, 4365266421116065573600229055350280688070152774852357⟩
  | 1, 4 => ⟨-8548250780753598020927857933837813020759698377159717, 8578132877148450838742509875180500290340701944109842⟩
  | 2, 3 => ⟨-16831170802793016037041983790926853121012197667861971, 16874213721992848111246891718788002644120984062425715⟩
  | 3, 2 => ⟨-33161293841314944297657727288693365302571586678161937, 33217843685686477185213115103708871274695146453737892⟩
  | 4, 1 => ⟨-65370135400713813729425900639101379426237549938636403, 65428244866377112627604967300978683402607768947591919⟩
  | _, _ => ofInt precision 0

def data : Data precision :=
  ⟨E8TAxisProd0209Geometry.ds, E8TAxisProd0209Geometry.dt, coeff⟩

theorem center_0_1_checked :
    centerBoxes.coeff 0 1 = data.coeff 0 1 := by decide

theorem center_0_2_checked :
    centerBoxes.coeff 0 2 = data.coeff 0 2 := by decide

theorem center_1_1_checked :
    centerBoxes.coeff 1 1 = data.coeff 1 1 := by decide

theorem center_0_3_checked :
    centerBoxes.coeff 0 3 = data.coeff 0 3 := by decide

theorem center_1_2_checked :
    centerBoxes.coeff 1 2 = data.coeff 1 2 := by decide

theorem center_2_1_checked :
    centerBoxes.coeff 2 1 = data.coeff 2 1 := by decide

theorem center_0_4_checked :
    centerBoxes.coeff 0 4 = data.coeff 0 4 := by decide

theorem center_1_3_checked :
    centerBoxes.coeff 1 3 = data.coeff 1 3 := by decide

theorem center_2_2_checked :
    centerBoxes.coeff 2 2 = data.coeff 2 2 := by decide

theorem center_3_1_checked :
    centerBoxes.coeff 3 1 = data.coeff 3 1 := by decide

theorem whole_0_5_checked :
    wholeBoxes.coeff 0 5 = data.coeff 0 5 := by decide

theorem whole_1_4_checked :
    wholeBoxes.coeff 1 4 = data.coeff 1 4 := by decide

theorem whole_2_3_checked :
    wholeBoxes.coeff 2 3 = data.coeff 2 3 := by decide

theorem whole_3_2_checked :
    wholeBoxes.coeff 3 2 = data.coeff 3 2 := by decide

theorem whole_4_1_checked :
    wholeBoxes.coeff 4 1 = data.coeff 4 1 := by decide

theorem replay_positive : data.replay.positiveCheck = true := by decide

theorem replay_lo : data.replay.lo = 82976087087658288880611584485734135565385960475 := by decide

theorem centerEnclosed_of_contains {s t : ℝ} (h : centerBoxes.ContainsAt s t) :
    data.CenterEnclosed (mixed qJet s t) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
  · rw [← center_0_1_checked]
    exact InverseBoxes.coeff_sound h 0 1
  · rw [← center_0_2_checked]
    exact InverseBoxes.coeff_sound h 0 2
  · rw [← center_1_1_checked]
    exact InverseBoxes.coeff_sound h 1 1
  · rw [← center_0_3_checked]
    exact InverseBoxes.coeff_sound h 0 3
  · rw [← center_1_2_checked]
    exact InverseBoxes.coeff_sound h 1 2
  · rw [← center_2_1_checked]
    exact InverseBoxes.coeff_sound h 2 1
  · rw [← center_0_4_checked]
    exact InverseBoxes.coeff_sound h 0 4
  · rw [← center_1_3_checked]
    exact InverseBoxes.coeff_sound h 1 3
  · rw [← center_2_2_checked]
    exact InverseBoxes.coeff_sound h 2 2
  · rw [← center_3_1_checked]
    exact InverseBoxes.coeff_sound h 3 1

theorem wholeEnclosed_of_contains {s t : ℝ} (h : wholeBoxes.ContainsAt s t) :
    data.RemainderEnclosed (mixed qJet s t) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_⟩
  · rw [← whole_0_5_checked]
    exact InverseBoxes.coeff_sound h 0 5
  · rw [← whole_1_4_checked]
    exact InverseBoxes.coeff_sound h 1 4
  · rw [← whole_2_3_checked]
    exact InverseBoxes.coeff_sound h 2 3
  · rw [← whole_3_2_checked]
    exact InverseBoxes.coeff_sound h 3 2
  · rw [← whole_4_1_checked]
    exact InverseBoxes.coeff_sound h 4 1

#print axioms center_0_1_checked
#print axioms whole_4_1_checked
#print axioms replay_positive
#print axioms centerEnclosed_of_contains
end GeneralCK.Certificates.E8TAxisProd0209CertifiedArithmetic

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0210CertifiedArithmetic =====
section

/-! Exact checked mixed outputs from the eight padded stable graphs.
Generated by scripts/e8_taxis_emit_certified_arithmetic.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0210CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev precision := 160

def centerBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0210GraphCenterA.qJetBox,
   E8TAxisProd0210GraphCenterB.qJetBox,
   E8TAxisProd0210GraphCenterC.qJetBox,
   E8TAxisProd0210GraphCenterD.qJetBox⟩

def wholeBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0210GraphWholeA.qJetBox,
   E8TAxisProd0210GraphWholeB.qJetBox,
   E8TAxisProd0210GraphWholeC.qJetBox,
   E8TAxisProd0210GraphWholeD.qJetBox⟩

def coeff : ℕ → ℕ → DyadicInterval precision
  | 0, 1 => ⟨96642404383140622696543091940754303323616868887, 96642404383140622696543091940754800417273046306⟩
  | 0, 2 => ⟨260776338474639306260190072842614721275732481461, 260776338474639306260190072842616817581878691322⟩
  | 1, 1 => ⟨263684976769796613795273277511289215402268799012, 263684976769796613795273277511293108444177473531⟩
  | 0, 3 => ⟨490129162495259595482101801140068760716471197114, 490129162495259595482101801140075916877278224529⟩
  | 1, 2 => ⟨653853406455725143438748428999332629077280683121, 653853406455725143438748428999345781391199257729⟩
  | 2, 1 => ⟨660343768382963837053861483650804914930626255325, 660343768382963837053861483650829327797633756127⟩
  | 0, 4 => ⟨774642328348587554577980551176432523490962098181, 774642328348587554577980551176458419351127036735⟩
  | 1, 3 => ⟨1136505909476915655676403247843944820812656617986, 1136505909476915655676403247843992837334182059785⟩
  | 2, 2 => ⟨1501321893638731260177661117620970652811787915421, 1501321893638731260177661117621060549666152614416⟩
  | 3, 1 => ⟨1514765095943879363559358280510465324813532407448, 1514765095943879363559358280510634777914668268737⟩
  | 0, 5 => ⟨-4759537216728607254469607550339595672975503848568416, 4780915266242048228024749845597824487777375793280222⟩
  | 1, 4 => ⟨-9366020032325055879984356526657990744944904631688013, 9398177709484467587877056195286386412544820790870334⟩
  | 2, 3 => ⟨-18447485910303567124080937491316652808155063382056294, 18493769226715796390006266096823328715807996813508453⟩
  | 3, 2 => ⟨-36358063606378140093727154177468295251567208291448151, 36418821744778371609329238538445011156785129263961213⟩
  | 4, 1 => ⟨-71696344777760668065082424253109562034176750119430771, 71758686857450422297258714308827797435764611093958923⟩
  | _, _ => ofInt precision 0

def data : Data precision :=
  ⟨E8TAxisProd0210Geometry.ds, E8TAxisProd0210Geometry.dt, coeff⟩

theorem center_0_1_checked :
    centerBoxes.coeff 0 1 = data.coeff 0 1 := by decide

theorem center_0_2_checked :
    centerBoxes.coeff 0 2 = data.coeff 0 2 := by decide

theorem center_1_1_checked :
    centerBoxes.coeff 1 1 = data.coeff 1 1 := by decide

theorem center_0_3_checked :
    centerBoxes.coeff 0 3 = data.coeff 0 3 := by decide

theorem center_1_2_checked :
    centerBoxes.coeff 1 2 = data.coeff 1 2 := by decide

theorem center_2_1_checked :
    centerBoxes.coeff 2 1 = data.coeff 2 1 := by decide

theorem center_0_4_checked :
    centerBoxes.coeff 0 4 = data.coeff 0 4 := by decide

theorem center_1_3_checked :
    centerBoxes.coeff 1 3 = data.coeff 1 3 := by decide

theorem center_2_2_checked :
    centerBoxes.coeff 2 2 = data.coeff 2 2 := by decide

theorem center_3_1_checked :
    centerBoxes.coeff 3 1 = data.coeff 3 1 := by decide

theorem whole_0_5_checked :
    wholeBoxes.coeff 0 5 = data.coeff 0 5 := by decide

theorem whole_1_4_checked :
    wholeBoxes.coeff 1 4 = data.coeff 1 4 := by decide

theorem whole_2_3_checked :
    wholeBoxes.coeff 2 3 = data.coeff 2 3 := by decide

theorem whole_3_2_checked :
    wholeBoxes.coeff 3 2 = data.coeff 3 2 := by decide

theorem whole_4_1_checked :
    wholeBoxes.coeff 4 1 = data.coeff 4 1 := by decide

theorem replay_positive : data.replay.positiveCheck = true := by decide

theorem replay_lo : data.replay.lo = 91291368244184917750933174915000108810302720885 := by decide

theorem centerEnclosed_of_contains {s t : ℝ} (h : centerBoxes.ContainsAt s t) :
    data.CenterEnclosed (mixed qJet s t) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
  · rw [← center_0_1_checked]
    exact InverseBoxes.coeff_sound h 0 1
  · rw [← center_0_2_checked]
    exact InverseBoxes.coeff_sound h 0 2
  · rw [← center_1_1_checked]
    exact InverseBoxes.coeff_sound h 1 1
  · rw [← center_0_3_checked]
    exact InverseBoxes.coeff_sound h 0 3
  · rw [← center_1_2_checked]
    exact InverseBoxes.coeff_sound h 1 2
  · rw [← center_2_1_checked]
    exact InverseBoxes.coeff_sound h 2 1
  · rw [← center_0_4_checked]
    exact InverseBoxes.coeff_sound h 0 4
  · rw [← center_1_3_checked]
    exact InverseBoxes.coeff_sound h 1 3
  · rw [← center_2_2_checked]
    exact InverseBoxes.coeff_sound h 2 2
  · rw [← center_3_1_checked]
    exact InverseBoxes.coeff_sound h 3 1

theorem wholeEnclosed_of_contains {s t : ℝ} (h : wholeBoxes.ContainsAt s t) :
    data.RemainderEnclosed (mixed qJet s t) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_⟩
  · rw [← whole_0_5_checked]
    exact InverseBoxes.coeff_sound h 0 5
  · rw [← whole_1_4_checked]
    exact InverseBoxes.coeff_sound h 1 4
  · rw [← whole_2_3_checked]
    exact InverseBoxes.coeff_sound h 2 3
  · rw [← whole_3_2_checked]
    exact InverseBoxes.coeff_sound h 3 2
  · rw [← whole_4_1_checked]
    exact InverseBoxes.coeff_sound h 4 1

#print axioms center_0_1_checked
#print axioms whole_4_1_checked
#print axioms replay_positive
#print axioms centerEnclosed_of_contains
end GeneralCK.Certificates.E8TAxisProd0210CertifiedArithmetic

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0211CertifiedArithmetic =====
section

/-! Exact checked mixed outputs from the eight padded stable graphs.
Generated by scripts/e8_taxis_emit_certified_arithmetic.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0211CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev precision := 160

def centerBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0211GraphCenterA.qJetBox,
   E8TAxisProd0211GraphCenterB.qJetBox,
   E8TAxisProd0211GraphCenterC.qJetBox,
   E8TAxisProd0211GraphCenterD.qJetBox⟩

def wholeBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0211GraphWholeA.qJetBox,
   E8TAxisProd0211GraphWholeB.qJetBox,
   E8TAxisProd0211GraphWholeC.qJetBox,
   E8TAxisProd0211GraphWholeD.qJetBox⟩

def coeff : ℕ → ℕ → DyadicInterval precision
  | 0, 1 => ⟨87581146522079773329668737027411067023590549258, 87581146522079773329668737027411515719430317958⟩
  | 0, 2 => ⟨238223735596156484457843965753026083087110823145, 238223735596156484457843965753027964605689086829⟩
  | 1, 1 => ⟨240907604539231120876959176524364089715155395558, 240907604539231120876959176524367577529209376920⟩
  | 0, 3 => ⟨450820174376295758470266038969523227390183768403, 450820174376295758470266038969529629163733820383⟩
  | 1, 2 => ⟨601910025079867311830461242798460230957555873729, 601910025079867311830461242798471976358680813298⟩
  | 2, 1 => ⟨607934114672090997227801182906644795219803819568, 607934114672090997227801182906666564802748870572⟩
  | 0, 4 => ⟨716276234206771481697166152814490284961585380507, 716276234206771481697166152814513341593572186589⟩
  | 1, 3 => ⟨1052151137100104044208192640281793372669108516067, 1052151137100104044208192640281836063892963175189⟩
  | 2, 2 => ⟨1390778183972227208446038839738117983025890275632, 1390778183972227208446038839738197815093456992316⟩
  | 3, 1 => ⟨1403294961678412510327618127343013565150243590248, 1403294961678412510327618127343163878840175011750⟩
  | 0, 5 => ⟨-4337028341928320150500477015795068394102018907930583, 4356837208353243084633756355131738975373423236269095⟩
  | 1, 4 => ⟨-8531714379140241787027013999356400033822882606115869, 8561536427108447968602195314063799090769555377992978⟩
  | 2, 3 => ⟨-16798544529900678055341981930054059661606215931660563, 16841495909250512593387097601937995374937429739519711⟩
  | 3, 2 => ⟨-33096873314943984173414571515661541959720666293973395, 33153287382403692116373034925417694624149260409798404⟩
  | 4, 1 => ⟨-65242861599371568823023770074072678004364572148053172, 65300780173326373905210618427808044416503308057846246⟩
  | _, _ => ofInt precision 0

def data : Data precision :=
  ⟨E8TAxisProd0211Geometry.ds, E8TAxisProd0211Geometry.dt, coeff⟩

theorem center_0_1_checked :
    centerBoxes.coeff 0 1 = data.coeff 0 1 := by decide

theorem center_0_2_checked :
    centerBoxes.coeff 0 2 = data.coeff 0 2 := by decide

theorem center_1_1_checked :
    centerBoxes.coeff 1 1 = data.coeff 1 1 := by decide

theorem center_0_3_checked :
    centerBoxes.coeff 0 3 = data.coeff 0 3 := by decide

theorem center_1_2_checked :
    centerBoxes.coeff 1 2 = data.coeff 1 2 := by decide

theorem center_2_1_checked :
    centerBoxes.coeff 2 1 = data.coeff 2 1 := by decide

theorem center_0_4_checked :
    centerBoxes.coeff 0 4 = data.coeff 0 4 := by decide

theorem center_1_3_checked :
    centerBoxes.coeff 1 3 = data.coeff 1 3 := by decide

theorem center_2_2_checked :
    centerBoxes.coeff 2 2 = data.coeff 2 2 := by decide

theorem center_3_1_checked :
    centerBoxes.coeff 3 1 = data.coeff 3 1 := by decide

theorem whole_0_5_checked :
    wholeBoxes.coeff 0 5 = data.coeff 0 5 := by decide

theorem whole_1_4_checked :
    wholeBoxes.coeff 1 4 = data.coeff 1 4 := by decide

theorem whole_2_3_checked :
    wholeBoxes.coeff 2 3 = data.coeff 2 3 := by decide

theorem whole_3_2_checked :
    wholeBoxes.coeff 3 2 = data.coeff 3 2 := by decide

theorem whole_4_1_checked :
    wholeBoxes.coeff 4 1 = data.coeff 4 1 := by decide

theorem replay_positive : data.replay.positiveCheck = true := by decide

theorem replay_lo : data.replay.lo = 82692735284942976559558476514974339021813190770 := by decide

theorem centerEnclosed_of_contains {s t : ℝ} (h : centerBoxes.ContainsAt s t) :
    data.CenterEnclosed (mixed qJet s t) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_⟩
  · rw [← center_0_1_checked]
    exact InverseBoxes.coeff_sound h 0 1
  · rw [← center_0_2_checked]
    exact InverseBoxes.coeff_sound h 0 2
  · rw [← center_1_1_checked]
    exact InverseBoxes.coeff_sound h 1 1
  · rw [← center_0_3_checked]
    exact InverseBoxes.coeff_sound h 0 3
  · rw [← center_1_2_checked]
    exact InverseBoxes.coeff_sound h 1 2
  · rw [← center_2_1_checked]
    exact InverseBoxes.coeff_sound h 2 1
  · rw [← center_0_4_checked]
    exact InverseBoxes.coeff_sound h 0 4
  · rw [← center_1_3_checked]
    exact InverseBoxes.coeff_sound h 1 3
  · rw [← center_2_2_checked]
    exact InverseBoxes.coeff_sound h 2 2
  · rw [← center_3_1_checked]
    exact InverseBoxes.coeff_sound h 3 1

theorem wholeEnclosed_of_contains {s t : ℝ} (h : wholeBoxes.ContainsAt s t) :
    data.RemainderEnclosed (mixed qJet s t) := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_⟩
  · rw [← whole_0_5_checked]
    exact InverseBoxes.coeff_sound h 0 5
  · rw [← whole_1_4_checked]
    exact InverseBoxes.coeff_sound h 1 4
  · rw [← whole_2_3_checked]
    exact InverseBoxes.coeff_sound h 2 3
  · rw [← whole_3_2_checked]
    exact InverseBoxes.coeff_sound h 3 2
  · rw [← whole_4_1_checked]
    exact InverseBoxes.coeff_sound h 4 1

#print axioms center_0_1_checked
#print axioms whole_4_1_checked
#print axioms replay_positive
#print axioms centerEnclosed_of_contains
end GeneralCK.Certificates.E8TAxisProd0211CertifiedArithmetic

end


