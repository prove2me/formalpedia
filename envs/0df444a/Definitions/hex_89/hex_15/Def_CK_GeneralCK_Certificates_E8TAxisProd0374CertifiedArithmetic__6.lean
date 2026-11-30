-- Prove2me | Definitions.hex_89.hex_15.Def_CK_GeneralCK_Certificates_E8TAxisProd0374CertifiedArithmetic__6
-- name    : CK_GeneralCK_Certificates_E8TAxisProd0374CertifiedArithmetic__6
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-30T19:27:41.923613+00:00
-- url     : https://prove2.me/theorems/8915a968-e520-4498-9195-7d1b1ac33050
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisProd0374CertifiedArithmetic (+5 modules: GeneralCK.Certificates.E8TAxisProd0375CertifiedArithmetic, GeneralCK.Certificates.E8TAx…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisProd0374CertifiedArithmetic (+5 modules: GeneralCK.Certificates.E8TAxisProd0375CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0376CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0377CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0378CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0379CertifiedArithmetic)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisProd0374CertifiedArithmetic (+5 modules: GeneralCK.Certificates.E8TAxisProd0375CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0376CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0377CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0378CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0379CertifiedArithmetic)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisProd0374CertifiedArithmetic (+5 modules: GeneralCK.Certificates.E8TAxisProd0375CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0376CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0377CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0378CertifiedArithmetic, GeneralCK.Certificates.E8TAxisProd0379CertifiedArithmetic) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisProd0374CertifiedArithmetic (+5 modules: GeneralCK/Certificates/E8TAxisProd0375CertifiedArithmetic, GeneralCK/Certificates/E8TAxisProd0376CertifiedArithmetic, GeneralCK/Certificates/E8TAxisProd0377CertifiedArithmetic, GeneralCK/Certificates/E8TAxisProd0378CertifiedArithmetic, GeneralCK/Certificates/E8TAxisProd0379CertifiedArithmetic).lean)

import Definitions.hex_0f.hex_aa.Def_CK_GeneralCK_Certificates_E8TAxisProd0372GraphCenterA__5
import Definitions.hex_3b.hex_63.Def_CK_GeneralCK_Certificates_E8TAxisProd0367GraphCenterB__8
import Definitions.hex_cb.hex_22.Def_CK_GeneralCK_Certificates_E8TAxisProd0372GraphCenterC__10
import Definitions.hex_5f.hex_53.Def_CK_GeneralCK_Certificates_E8TAxisProd0371GraphCenterD__9
import Definitions.hex_2e.hex_73.Def_CK_GeneralCK_Certificates_E8TAxisProd0365GraphWholeA__10
import Definitions.hex_86.hex_c3.Def_CK_GeneralCK_Certificates_E8TAxisProd0368GraphWholeB__10
import Definitions.hex_fc.hex_e9.Def_CK_GeneralCK_Certificates_E8TAxisProd0371GraphWholeC__7
import Definitions.hex_a2.hex_2d.Def_CK_GeneralCK_Certificates_E8TAxisProd0370GraphWholeD__6
import Definitions.hex_a6.hex_40.Def_CK_GeneralCK_Certificates_E8TAxisFirstCellBridge
import Definitions.hex_44.hex_33.Def_CK_GeneralCK_Certificates_E8TAxisProd0369Geometry__24
import Definitions.hex_fd.hex_b2.Def_CK_GeneralCK_Certificates_E8TAxisGeneralCenteredTaylor
import Definitions.hex_63.hex_01.Def_CK_GeneralCK_Certificates_E8TAxisProd0375GraphCenterB__5
import Definitions.hex_1d.hex_65.Def_CK_GeneralCK_Certificates_E8TAxisProd0375GraphWholeA__8
import Definitions.hex_2b.hex_6c.Def_CK_GeneralCK_Certificates_E8TAxisProd0376GraphWholeD__14
import Definitions.hex_dd.hex_a1.Def_CK_GeneralCK_Certificates_E8TAxisProd0377GraphCenterA__5
import Definitions.hex_34.hex_e9.Def_CK_GeneralCK_Certificates_E8TAxisProd0378GraphWholeB__12
import Definitions.hex_d7.hex_58.Def_CK_GeneralCK_Certificates_E8TAxisProd0378GraphWholeC__9

-- ===== source module GeneralCK.Certificates.E8TAxisProd0374CertifiedArithmetic =====
section

/-! Exact checked mixed outputs from the eight padded stable graphs.
Generated by scripts/e8_taxis_emit_certified_arithmetic.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0374CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev precision := 160

def centerBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0374GraphCenterA.qJetBox,
   E8TAxisProd0374GraphCenterB.qJetBox,
   E8TAxisProd0374GraphCenterC.qJetBox,
   E8TAxisProd0374GraphCenterD.qJetBox⟩

def wholeBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0374GraphWholeA.qJetBox,
   E8TAxisProd0374GraphWholeB.qJetBox,
   E8TAxisProd0374GraphWholeC.qJetBox,
   E8TAxisProd0374GraphWholeD.qJetBox⟩

def coeff : ℕ → ℕ → DyadicInterval precision
  | 0, 1 => ⟨76089684731241971274715532229842791978954331229, 76089684731241971274715532229843187083179891388⟩
  | 0, 2 => ⟨211325594872762321344847537627517662794771638043, 211325594872762321344847537627519307930911912557⟩
  | 1, 1 => ⟨211745190585029929628958054433080600933631422174, 211745190585029929628958054433083644280142801704⟩
  | 0, 3 => ⟨404609570252173106833414103161534691464830433648, 404609570252173106833414103161540266988617315042⟩
  | 1, 2 => ⟨539354670449437495567882175375212491913185506430, 539354670449437495567882175375222701478536770297⟩
  | 2, 1 => ⟨540303492189184340087607050799386633184390271531, 540303492189184340087607050799405525144967991191⟩
  | 0, 4 => ⟨647985241138441458957315203943971469706098629608, 647985241138441458957315203943991431175602284540⟩
  | 1, 3 => ⟨952162152959678671414510662841129628786353832576, 952162152959678671414510662841166532543268012272⟩
  | 2, 2 => ⟨1256774989010700044302239143912633275021816740462, 1256774989010700044302239143912702195768687071172⟩
  | 3, 1 => ⟨1258754468670577020804730780936097450615941142597, 1258754468670577020804730780936227061341926105003⟩
  | 0, 5 => ⟨-3847137390288054341850747774553031688023195858008806, 3865031135750652953278459611335659799390354395199595⟩
  | 1, 4 => ⟨-7564908244033476473514315423590154070591314630323209, 7591845614109043403703870924510113219303069830082666⟩
  | 2, 3 => ⟨-14888795963840529772908695227557919420646129555670606, 14927558011381321717170651389551819664760977048429279⟩
  | 3, 2 => ⟨-29321980172615350663595418514230611582690264868664858, 29372741607694528704132087399074877691840385749104323⟩
  | 4, 1 => ⟨-57777053519938065504331495951971972808107587553869953, 57828626010690278735286800022200363723079663547592538⟩
  | _, _ => ofInt precision 0

def data : Data precision :=
  ⟨E8TAxisProd0374Geometry.ds, E8TAxisProd0374Geometry.dt, coeff⟩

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

theorem replay_lo : data.replay.lo = 71788682924888374984814413238492069107521609410 := by decide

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
end GeneralCK.Certificates.E8TAxisProd0374CertifiedArithmetic

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0375CertifiedArithmetic =====
section

/-! Exact checked mixed outputs from the eight padded stable graphs.
Generated by scripts/e8_taxis_emit_certified_arithmetic.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0375CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev precision := 160

def centerBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0375GraphCenterA.qJetBox,
   E8TAxisProd0375GraphCenterB.qJetBox,
   E8TAxisProd0375GraphCenterC.qJetBox,
   E8TAxisProd0375GraphCenterD.qJetBox⟩

def wholeBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0375GraphWholeA.qJetBox,
   E8TAxisProd0375GraphWholeB.qJetBox,
   E8TAxisProd0375GraphWholeC.qJetBox,
   E8TAxisProd0375GraphWholeD.qJetBox⟩

def coeff : ℕ → ℕ → DyadicInterval precision
  | 0, 1 => ⟨68819441594413028307987321507539511100645094684, 68819441594413028307987321507539868014874399336⟩
  | 0, 2 => ⟨192733636639657644017018456818661032140041015581, 192733636639657644017018456818662508944336290884⟩
  | 1, 1 => ⟨193120382396772731540738391214513158764353871514, 193120382396772731540738391214515885317768870481⟩
  | 0, 3 => ⟨371688625925249398644268576876208821683904016187, 371688625925249398644268576876213809073912864886⟩
  | 1, 2 => ⟨495887408665026686079938597476660371726954620605, 495887408665026686079938597476669487282043852325⟩
  | 2, 1 => ⟨496767576478728517893020374851321928560807155789, 496767576478728517893020374851338770042056123572⟩
  | 0, 4 => ⟨598663019669945971315597593665427704791371743183, 598663019669945971315597593665445472488714758665⟩
  | 1, 3 => ⟨880831862984744603939090031434248242315911862224, 880831862984744603939090031434281040132282533117⟩
  | 2, 2 => ⟨1163407131261618947914554143151813747824849390892, 1163407131261618947914554143151874923365670938521⟩
  | 3, 1 => ⟨1165250006522920274791107291557657472643650810981, 1165250006522920274791107291557772382725686243510⟩
  | 0, 5 => ⟨-3482705826258613672036239718434977216561621118041056, 3499216069301087347341462423396517155919978049381258⟩
  | 1, 4 => ⟨-6845642196445510981298279757682758516399241830955875, 6870510155265838451837893177013191448723534631539720⟩
  | 2, 3 => ⟨-13467992287856359615461424212268927039865103393687508, 13503792708736727548494144127303333478788008235156516⟩
  | 3, 2 => ⟨-26513605661150185878916033181800210504163252574448324, 26560504750835459446063763621314867100125267783398406⟩
  | 4, 1 => ⟨-52222984597764936107723380302019437219947791218332874, 52270651083305672982924492013215375650085554497499886⟩
  | _, _ => ofInt precision 0

def data : Data precision :=
  ⟨E8TAxisProd0375Geometry.ds, E8TAxisProd0375Geometry.dt, coeff⟩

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

theorem replay_lo : data.replay.lo = 64898234480656028308901979921449074785368698940 := by decide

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
end GeneralCK.Certificates.E8TAxisProd0375CertifiedArithmetic

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0376CertifiedArithmetic =====
section

/-! Exact checked mixed outputs from the eight padded stable graphs.
Generated by scripts/e8_taxis_emit_certified_arithmetic.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0376CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev precision := 160

def centerBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0376GraphCenterA.qJetBox,
   E8TAxisProd0376GraphCenterB.qJetBox,
   E8TAxisProd0376GraphCenterC.qJetBox,
   E8TAxisProd0376GraphCenterD.qJetBox⟩

def wholeBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0376GraphWholeA.qJetBox,
   E8TAxisProd0376GraphWholeB.qJetBox,
   E8TAxisProd0376GraphWholeC.qJetBox,
   E8TAxisProd0376GraphWholeD.qJetBox⟩

def coeff : ℕ → ℕ → DyadicInterval precision
  | 0, 1 => ⟨92468950434264384863767575653468430908468827455, 92468950434264384863767575653468914629016108096⟩
  | 0, 2 => ⟨252913233231826382677899799979502497462645955423, 252913233231826382677899799979504535128430137403⟩
  | 1, 1 => ⟨253208714997020805936363255881306798805668265300, 253208714997020805936363255881310582347305957220⟩
  | 0, 3 => ⟨477685586017149032705065053806825601832233969451, 477685586017149032705065053806832554031985632192⟩
  | 1, 2 => ⟨635605988330847179939931524436224597088031039424, 635605988330847179939931524436237372773109074475⟩
  | 2, 1 => ⟨636266191547932938290653120930641943118799174923, 636266191547932938290653120930665653830184843217⟩
  | 0, 4 => ⟨756937811305295217778768783765229265445285515561, 756937811305295217778768783765254393652102332506⟩
  | 1, 3 => ⟨1109429847629905312271146360934267633245938151645, 1109429847629905312271146360934314224187991002788⟩
  | 2, 2 => ⟨1462222489050468269595154617706076989120482046144, 1462222489050468269595154617706164211912181160848⟩
  | 3, 1 => ⟨1463590892129765441419565565490348169977214675067, 1463590892129765441419565565490512571333805046016⟩
  | 0, 5 => ⟨-4644285522385501806017218786282490281049758448180419, 4665134696459396846828995678651117402899271665939728⟩
  | 1, 4 => ⟨-9138843161880385780693361891709815959143586118040379, 9170183053199177813952898220375349207057700001689626⟩
  | 2, 3 => ⟨-17999197053763966774023611742559299329980640447005740, 18044236104266905333860796757590441021048388430656155⟩
  | 3, 2 => ⟨-35472772341058732799711203960978405045979639467012344, 35531687443591959027914820221552772991890996982123227⟩
  | 4, 1 => ⟨-69946998540776351312091209575027755849550267197072148, 70006751237545954863343522892411119951097364567887567⟩
  | _, _ => ofInt precision 0

def data : Data precision :=
  ⟨E8TAxisProd0376Geometry.ds, E8TAxisProd0376Geometry.dt, coeff⟩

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

theorem replay_lo : data.replay.lo = 87323382344744977208318245817226574791596317704 := by decide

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
end GeneralCK.Certificates.E8TAxisProd0376CertifiedArithmetic

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0377CertifiedArithmetic =====
section

/-! Exact checked mixed outputs from the eight padded stable graphs.
Generated by scripts/e8_taxis_emit_certified_arithmetic.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0377CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev precision := 160

def centerBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0377GraphCenterA.qJetBox,
   E8TAxisProd0377GraphCenterB.qJetBox,
   E8TAxisProd0377GraphCenterC.qJetBox,
   E8TAxisProd0377GraphCenterD.qJetBox⟩

def wholeBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0377GraphWholeA.qJetBox,
   E8TAxisProd0377GraphWholeB.qJetBox,
   E8TAxisProd0377GraphWholeC.qJetBox,
   E8TAxisProd0377GraphWholeD.qJetBox⟩

def coeff : ℕ → ℕ → DyadicInterval precision
  | 0, 1 => ⟨83769023867125240779834858667422322289445536051, 83769023867125240779834858667422758922974913655⟩
  | 0, 2 => ⟨230991751733784088766340645842259111793840231049, 230991751733784088766340645842260940618947171196⟩
  | 1, 1 => ⟨231264370433382914171194845854146777638506160425, 231264370433382914171194845854150167187636016336⟩
  | 0, 3 => ⟨439314639207368333959545806218276690053910568574, 439314639207368333959545806218282909096253796587⟩
  | 1, 2 => ⟨585017673412068262284393629333880623428122599088, 585017673412068262284393629333892031840427265067⟩
  | 2, 1 => ⟨585630414371994841305471602136163453926517190877, 585630414371994841305471602136184595919659410035⟩
  | 0, 4 => ⟨699848280377237588675237670620248339639301251521, 699848280377237588675237670620270711299250264153⟩
  | 1, 3 => ⟨1027000336100453572250952888602786831521330352047, 1027000336100453572250952888602828252150624424915⟩
  | 2, 2 => ⟨1354432611401631625036923081079102296523204306932, 1354432611401631625036923081079179747379100249587⟩
  | 3, 1 => ⟨1355706697370105778335855272837055198334878978421, 1355706697370105778335855272837201017174392950329⟩
  | 0, 5 => ⟨-4229025020708427910117675322152830065139960543430008, 4248336357229577587706135149562516207464631380789312⟩
  | 1, 4 => ⟨-8318851847471416003975827035258414758862807020659888, 8347902596389438765387122781236648723806379369003757⟩
  | 2, 3 => ⟨-16378563199999380194107635735181393690867381734392358, 16420338670032845646986826925810390857460321899961068⟩
  | 3, 2 => ⟨-32267615709654725774400012146597808459579095006776559, 32322286000755153139174099755639125821490965498351844⟩
  | 4, 1 => ⟨-63604514018200007530653561158590232752429537498774327, 63659983458072220132626199682585053822148076228606458⟩
  | _, _ => ofInt precision 0

def data : Data precision :=
  ⟨E8TAxisProd0377Geometry.ds, E8TAxisProd0377Geometry.dt, coeff⟩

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

theorem replay_lo : data.replay.lo = 79069894655075503615123989035294874673182626261 := by decide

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
end GeneralCK.Certificates.E8TAxisProd0377CertifiedArithmetic

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0378CertifiedArithmetic =====
section

/-! Exact checked mixed outputs from the eight padded stable graphs.
Generated by scripts/e8_taxis_emit_certified_arithmetic.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0378CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev precision := 160

def centerBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0378GraphCenterA.qJetBox,
   E8TAxisProd0378GraphCenterB.qJetBox,
   E8TAxisProd0378GraphCenterC.qJetBox,
   E8TAxisProd0378GraphCenterD.qJetBox⟩

def wholeBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0378GraphWholeA.qJetBox,
   E8TAxisProd0378GraphWholeB.qJetBox,
   E8TAxisProd0378GraphWholeC.qJetBox,
   E8TAxisProd0378GraphWholeD.qJetBox⟩

def coeff : ℕ → ℕ → DyadicInterval precision
  | 0, 1 => ⟨75825843628039585851151523480252839273160492039, 75825843628039585851151523480253233550627928810⟩
  | 0, 2 => ⟨210820338846030055768181536743952160661997454275, 210820338846030055768181536743953802202223215415⟩
  | 1, 1 => ⟨211071740660323615079202445367624962032384970185, 211071740660323615079202445367627998682445411318⟩
  | 0, 3 => ⟨403800314328834934650636349019964480204526145428, 403800314328834934650636349019970043300811129110⟩
  | 1, 2 => ⟨538165579583636402092124876637808698747234036850, 538165579583636402092124876637818885424914382016⟩
  | 2, 1 => ⟨538734130700249590562878070789818074125571026647, 538734130700249590562878070789836923507780113607⟩
  | 0, 4 => ⟨646824556050648689569597975835362792833715333732, 646824556050648689569597975835382707933263877647⟩
  | 1, 3 => ⟨950383738619994981796612415227594429472754295643, 950383738619994981796612415227631247315139033463⟩
  | 2, 2 => ⟨1254204156961821688142852907392294898587553344351, 1254204156961821688142852907392363658468789466231⟩
  | 3, 1 => ⟨1255390368935720401867619602710432850549895729486, 1255390368935720401867619602710562157870135792628⟩
  | 0, 5 => ⟨-3839439113379347830280966168497820729161289350285852, 3857297308522752783128266561395918771629612937506438⟩
  | 1, 4 => ⟨-7549737882944331180583714531369071824766483596127365, 7576620048707358817793125934056250948121031256382387⟩
  | 2, 3 => ⟨-14858869394474848352942277946905703983524342080168703, 14897547205041555941992425645706027959694698107438394⟩
  | 3, 2 => ⟨-29262900210989973050378804300274557632236308045057171, 29313536813522881115413294023107169861450617790530100⟩
  | 4, 1 => ⟨-57660352128511356492981755688902761478567065309350600, 57711749946475083813617187632258621922651819729202735⟩
  | _, _ => ofInt precision 0

def data : Data precision :=
  ⟨E8TAxisProd0378Geometry.ds, E8TAxisProd0378Geometry.dt, coeff⟩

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

theorem replay_lo : data.replay.lo = 71538073457677027908971718680607949244187932605 := by decide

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
end GeneralCK.Certificates.E8TAxisProd0378CertifiedArithmetic

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0379CertifiedArithmetic =====
section

/-! Exact checked mixed outputs from the eight padded stable graphs.
Generated by scripts/e8_taxis_emit_certified_arithmetic.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0379CertifiedArithmetic
open DyadicInterval E8TAxisFirstCellBridge E8TAxisGeneralCenteredTaylor
open E8TAxisMixedCoefficients E8TAxisDeltaDirectionalJet
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev precision := 160

def centerBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0379GraphCenterA.qJetBox,
   E8TAxisProd0379GraphCenterB.qJetBox,
   E8TAxisProd0379GraphCenterC.qJetBox,
   E8TAxisProd0379GraphCenterD.qJetBox⟩

def wholeBoxes : InverseBoxes precision :=
  ⟨E8TAxisProd0379GraphWholeA.qJetBox,
   E8TAxisProd0379GraphWholeB.qJetBox,
   E8TAxisProd0379GraphWholeC.qJetBox,
   E8TAxisProd0379GraphWholeD.qJetBox⟩

def coeff : ℕ → ℕ → DyadicInterval precision
  | 0, 1 => ⟨68578814735562817696991277296179851214483912384, 68578814735562817696991277296180207382540762058⟩
  | 0, 2 => ⟨192269493282302787928543365325336359281711286246, 192269493282302787928543365325337832854034978676⟩
  | 1, 1 => ⟨192501210855629285144609804924762846405347181994, 192501210855629285144609804924765566948696130319⟩
  | 0, 3 => ⟨370940970095490649259039714799241337680888334842, 370940970095490649259039714799246313937119645345⟩
  | 1, 2 => ⟨494787401181323366192509786605692380023604385475, 494787401181323366192509786605701475102278150567⟩
  | 2, 1 => ⟨495314811142916092061402958717662681456199134240, 495314811142916092061402958717679484887660912068⟩
  | 0, 4 => ⟨597586605366939988873759567447639047463948040739, 597586605366939988873759567447656773797478637757⟩
  | 1, 3 => ⟨879180582097472500407264909687850780420469199646, 879180582097472500407264909687883501691125317375⟩
  | 2, 2 => ⟨1161018116977098056008901853033875236459470845577, 1161018116977098056008901853033936268813274622250⟩
  | 3, 1 => ⟨1162122467361281330615580282042547786047938546726, 1162122467361281330615580282042662426299621745545⟩
  | 0, 5 => ⟨-3475565730139688817572657787261179274304983067526999, 3492042403363043148564255691053194946617471842209687⟩
  | 1, 4 => ⟨-6831574715145612178771520499444456542332299745509876, 6856390494400768623957911855810888158185686258398657⟩
  | 2, 3 => ⟨-13440247374237237060852186244789849291158911459098839, 13475968196054346812150219872152792559443359364540422⟩
  | 3, 2 => ⟨-26458844845949847500667587460844402152469301151059613, 26505626268232593948355792756050624176173460359425908⟩
  | 4, 1 => ⟨-52114839496598127591062972798036663354492699232814817, 52162342435351923839738261214981834646042221965226026⟩
  | _, _ => ofInt precision 0

def data : Data precision :=
  ⟨E8TAxisProd0379Geometry.ds, E8TAxisProd0379Geometry.dt, coeff⟩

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

theorem replay_lo : data.replay.lo = 64669778265972347267348243071629071219853140690 := by decide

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
end GeneralCK.Certificates.E8TAxisProd0379CertifiedArithmetic

end


