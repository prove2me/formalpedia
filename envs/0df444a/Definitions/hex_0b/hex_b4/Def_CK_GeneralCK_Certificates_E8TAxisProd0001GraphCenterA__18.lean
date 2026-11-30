-- Prove2me | Definitions.hex_0b.hex_b4.Def_CK_GeneralCK_Certificates_E8TAxisProd0001GraphCenterA__18
-- name    : CK_GeneralCK_Certificates_E8TAxisProd0001GraphCenterA__18
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-30T08:43:00.616983+00:00
-- url     : https://prove2.me/theorems/0bb49502-33bb-4525-a1f6-312d41aca9f9
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisProd0001GraphCenterA (+17 modules: GeneralCK.Certificates.E8TAxisProd0002GraphCenterA, GeneralCK.Certificates.E8TAxisProd0003Gra…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisProd0001GraphCenterA (+17 modules: GeneralCK.Certificates.E8TAxisProd0002GraphCenterA, GeneralCK.Certificates.E8TAxisProd0003GraphCenterA, GeneralCK.Certificates.E8TAxisProd0004GraphCenterA, GeneralCK.Certificates.E8TAxisProd0005GraphCenterA, GeneralCK.Certificates.E8TAxisProd0006GraphCenterA, GeneralCK.Certificates.E8TAxisProd0007GraphCenterA, GeneralCK.Certificates.E8TAxisProd0008GraphCenterA, GeneralCK.Certificates.E8TAxisProd0009GraphCenterA, GeneralCK.Certificates.E8TAxisProd0010GraphCenterA, GeneralCK.Certificates.E8TAxisProd0011GraphCenterA, GeneralCK.Certificates.E8TAxisProd0012GraphCenterA, GeneralCK.Certificates.E8TAxisProd0013GraphCenterA, GeneralCK.Certificates.E8TAxisProd0014GraphCenterA, GeneralCK.Certificates.E8TAxisProd0015GraphCenterA, GeneralCK.Certificates.E8TAxisProd0016GraphCenterA, GeneralCK.Certificates.E8TAxisProd0017GraphCenterA, GeneralCK.Certificates.E8TAxisProd0018GraphCenterA)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisProd0001GraphCenterA (+17 modules: GeneralCK.Certificates.E8TAxisProd0002GraphCenterA, GeneralCK.Certificates.E8TAxisProd0003GraphCenterA, GeneralCK.Certificates.E8TAxisProd0004GraphCenterA, GeneralCK.Certificates.E8TAxisProd0005GraphCenterA, GeneralCK.Certificates.E8TAxisProd0006GraphCenterA, GeneralCK.Certificates.E8TAxisProd0007GraphCenterA, GeneralCK.Certificates.E8TAxisProd0008GraphCenterA, GeneralCK.Certificates.E8TAxisProd0009GraphCenterA, GeneralCK.Certificates.E8TAxisProd0010GraphCenterA, GeneralCK.Certificates.E8TAxisProd0011GraphCenterA, GeneralCK.Certificates.E8TAxisProd0012GraphCenterA, GeneralCK.Certificates.E8TAxisProd0013GraphCenterA, GeneralCK.Certificates.E8TAxisProd0014GraphCenterA, GeneralCK.Certificates.E8TAxisProd0015GraphCenterA, GeneralCK.Certificates.E8TAxisProd0016GraphCenterA, GeneralCK.Certificates.E8TAxisProd0017GraphCenterA, GeneralCK.Certificates.E8TAxisProd0018GraphCenterA)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisProd0001GraphCenterA (+17 modules: GeneralCK.Certificates.E8TAxisProd0002GraphCenterA, GeneralCK.Certificates.E8TAxisProd0003GraphCenterA, GeneralCK.Certificates.E8TAxisProd0004GraphCenterA, GeneralCK.Certificates.E8TAxisProd0005GraphCenterA, GeneralCK.Certificates.E8TAxisProd0006GraphCenterA, GeneralCK.Certificates.E8TAxisProd0007GraphCenterA, GeneralCK.Certificates.E8TAxisProd0008GraphCenterA, GeneralCK.Certificates.E8TAxisProd0009GraphCenterA, GeneralCK.Certificates.E8TAxisProd0010GraphCenterA, GeneralCK.Certificates.E8TAxisProd0011GraphCenterA, GeneralCK.Certificates.E8TAxisProd0012GraphCenterA, GeneralCK.Certificates.E8TAxisProd0013GraphCenterA, GeneralCK.Certificates.E8TAxisProd0014GraphCenterA, GeneralCK.Certificates.E8TAxisProd0015GraphCenterA, GeneralCK.Certificates.E8TAxisProd0016GraphCenterA, GeneralCK.Certificates.E8TAxisProd0017GraphCenterA, GeneralCK.Certificates.E8TAxisProd0018GraphCenterA) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisProd0001GraphCenterA (+17 modules: GeneralCK/Certificates/E8TAxisProd0002GraphCenterA, GeneralCK/Certificates/E8TAxisProd0003GraphCenterA, GeneralCK/Certificates/E8TAxisProd0004GraphCenterA, GeneralCK/Certificates/E8TAxisProd0005GraphCenterA, GeneralCK/Certificates/E8TAxisProd0006GraphCenterA, GeneralCK/Certificates/E8TAxisProd0007GraphCenterA, GeneralCK/Certificates/E8TAxisProd0008GraphCenterA, GeneralCK/Certificates/E8TAxisProd0009GraphCenterA, GeneralCK/Certificates/E8TAxisProd0010GraphCenterA, GeneralCK/Certificates/E8TAxisProd0011GraphCenterA, GeneralCK/Certificates/E8TAxisProd0012GraphCenterA, GeneralCK/Certificates/E8TAxisProd0013GraphCenterA, GeneralCK/Certificates/E8TAxisProd0014GraphCenterA, GeneralCK/Certificates/E8TAxisProd0015GraphCenterA, GeneralCK/Certificates/E8TAxisProd0016GraphCenterA, GeneralCK/Certificates/E8TAxisProd0017GraphCenterA, GeneralCK/Certificates/E8TAxisProd0018GraphCenterA).lean)

import Definitions.hex_6f.hex_bd.Def_CK_GeneralCK_Certificates_E8TAxisProd0001PaddedInputs__4
import Definitions.hex_eb.hex_20.Def_GeneralCK_E8_Prod0001_graph_mixed_data
import Definitions.hex_f4.hex_f8.Def_CK_GeneralCK_Certificates_E8TAxisProd0005PaddedInputs__5
import Definitions.hex_a6.hex_48.Def_CK_GeneralCK_Certificates_E8TAxisProd0010PaddedInputs__4
import Definitions.hex_90.hex_d5.Def_CK_GeneralCK_Certificates_E8TAxisProd0014PaddedInputs__4
import Definitions.hex_01.hex_01.Def_CK_GeneralCK_Certificates_E8TAxisProd0018PaddedInputs__4

-- ===== source module GeneralCK.Certificates.E8TAxisProd0001GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0001GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0001PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000









theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide









theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide









theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide









theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide









theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide









theorem zData_checked : zBox centerAInput = zData := by decide









theorem onePlusZ_checked : one.add zData = onePlusZ := by decide









theorem negativeZ_checked : negative zData = negativeZ := by decide









theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide









theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide









theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide









theorem qNumerator_checked : four.mul zData = qNumerator := by decide









theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide









theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide









theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide









theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide









theorem ellData_checked : alphaJet.add l1Data = ellData := by decide









theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide









theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide









theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide









theorem hData_checked : l1Data.add hCorrection = hData := by decide









theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide









theorem xDenominator_checked : two.mul hData = xDenominator := by decide









theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide









theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide









theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide









theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide









theorem yNumerator_checked : rData.mul hData = yNumerator := by decide









theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide









theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide









theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide









theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide









theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide









theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0001StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0001GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0002GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0002GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0002PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨3798893981423257492988718450954299577395399644, 3798893981423257492988718450954299577395530717⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1453923564186661310665317018859587707328393797719, 1453923564186661310665317018859587709527417053272⟩,
   ⟨-2907847128373322621330634037719175419054834106544, -2907847128373322621330634037719175414656787595438⟩,
   ⟨5815694256746645242661268075438350829313575190876, 5815694256746645242661268075438350838109668213088⟩,
   ⟨-11631388513493290485322536150876701676219336426176, -11631388513493290485322536150876701658627150381752⟩,
   ⟨23262777026986580970645072301753403317254300763504, 23262777026986580970645072301753403352438672852352⟩,
   ⟨-46525554053973161941290144603506806704877345704704, -46525554053973161941290144603506806634508601527008⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2915425201517564228869001851575870726984326340695, 2915425201517564228869001851575870729183349596248⟩,
   ⟨-2907847128373322621330634037719175419054834106544, -2907847128373322621330634037719175414656787595438⟩,
   ⟨5815694256746645242661268075438350829313575190876, 5815694256746645242661268075438350838109668213088⟩,
   ⟨-11631388513493290485322536150876701676219336426176, -11631388513493290485322536150876701658627150381752⟩,
   ⟨23262777026986580970645072301753403317254300763504, 23262777026986580970645072301753403352438672852352⟩,
   ⟨-46525554053973161941290144603506806704877345704704, -46525554053973161941290144603506806634508601527008⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1453923564186661310665317018859587709527417053272, -1453923564186661310665317018859587707328393797719⟩,
   ⟨2907847128373322621330634037719175414656787595438, 2907847128373322621330634037719175419054834106544⟩,
   ⟨-5815694256746645242661268075438350838109668213088, -5815694256746645242661268075438350829313575190876⟩,
   ⟨11631388513493290485322536150876701658627150381752, 11631388513493290485322536150876701676219336426176⟩,
   ⟨-23262777026986580970645072301753403352438672852352, -23262777026986580970645072301753403317254300763504⟩,
   ⟨46525554053973161941290144603506806634508601527008, 46525554053973161941290144603506806704877345704704⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨7578073144241607538367813856695310128515489704, 7578073144241607538367813856695312327538745257⟩,
   ⟨2907847128373322621330634037719175414656787595438, 2907847128373322621330634037719175419054834106544⟩,
   ⟨-5815694256746645242661268075438350838109668213088, -5815694256746645242661268075438350829313575190876⟩,
   ⟨11631388513493290485322536150876701658627150381752, 11631388513493290485322536150876701676219336426176⟩,
   ⟨-23262777026986580970645072301753403352438672852352, -23262777026986580970645072301753403317254300763504⟩,
   ⟨46525554053973161941290144603506806634508601527008, 46525554053973161941290144603506806704877345704704⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732650261378363009778365637930325602958903562648, 732650261378363009778365637930325603511521054643⟩,
   ⟨730745881438523377433023944400773010550641564396, 730745881438523377433023944400773012758238691892⟩,
   ⟨-3798859759126681738675972176208661080671853835, -3798859759126681738675972176208648957538713613⟩,
   ⟨-1461462139715624819192075472534879657310557806849, -1461462139715624819192075472534879569281927974923⟩,
   ⟨30390570074737384603330630639903751330549681140, 30390570074737384603330630639904551125541686393⟩,
   ⟨11691341643790839366922178849542724435472469241472, 11691341643790839366922178849542733157913395420479⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨3798885425823101353046443144368186261874582320, 3798885425823101353046443144368187367109566309⟩,
   ⟨1461491762877046754866047888801546021101283128796, 1461491762877046754866047888801546025516477383780⟩,
   ⟨-7597719518253363477351944352417319968051198407, -7597719518253363477351944352417300108369936492⟩,
   ⟨-2922924279431249638384150945069759290500569328751, -2922924279431249638384150945069759162684402234812⟩,
   ⟨60781140149474769206661261279807730535776209838, 60781140149474769206661261279808874376406524865⟩,
   ⟨23382683287581678733844357699085451147185620988463, 23382683287581678733844357699085464039586108341688⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5815694256746645242661268075438350829313575190876, 5815694256746645242661268075438350838109668213088⟩,
   ⟨-11631388513493290485322536150876701676219336426176, -11631388513493290485322536150876701658627150381752⟩,
   ⟨23262777026986580970645072301753403317254300763504, 23262777026986580970645072301753403352438672852352⟩,
   ⟨-46525554053973161941290144603506806704877345704704, -46525554053973161941290144603506806634508601527008⟩,
   ⟨93051108107946323882580289207013613269017203054016, 93051108107946323882580289207013613409754691409408⟩,
   ⟨-186102216215892647765160578414027226819509382818816, -186102216215892647765160578414027226538034406108032⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5815733550026319122098066793368662174683512906114, 5815733550026319122098066793368662183456801493969⟩,
   ⟨-11601233394035019572916259767171165817093807590884, -11601233394035019572916259767171165790796746261678⟩,
   ⟨34773545062646787806342502917807961504559834664961, 34773545062646787806342502917807961592155893937355⟩,
   ⟨-115831403223600570254724939369478443016184902897060, -115831403223600570254724939369478442700985037896348⟩,
   ⟨416800058840429119077609612874406964169431550058391, 416800058840429119077609612874406965359862265883525⟩,
   ⟨-1574149127253770152427858162290614248029694372124680, -1574149127253770152427858162290614243408708997179552⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨367277320659101321061853665729939097130965288455, 367277320659101321061853665729939097685019200692⟩,
   ⟨732645311318086718302361930488877337228404462011, 732645311318086718302361930488877341099581078004⟩,
   ⟨726932210098685727857361764091231132310509702866, 726932210098685727857361764091231170947522620584⟩,
   ⟨-1476657424752993511493740787854831944519324319417, -1476657424752993511493740787854831433301207147949⟩,
   ⟨-5815280251820682298857758794131464474028667854517, -5815280251820682298857758794131456020208173137033⟩,
   ⟨11949657947477146619129307377213265256289592559759, 11949657947477146619129307377213433032513355231853⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461491762877046754866047888801546021101283128796, 1461491762877046754866047888801546025516477383780⟩,
   ⟨-7597719518253363477351944352417324360337248452, -7597719518253363477351944352417295716083886435⟩,
   ⟨-2922924279431249638384150945069759354111486160290, -2922924279431249638384150945069759099073485403293⟩,
   ⟨60781140149474769206661261279806669968406406402, 60781140149474769206661261279809934943776320523⟩,
   ⟨23382683287581678733844357699085430333481466087984, 23382683287581678733844357699085484853290263195509⟩,
   ⟨-1033265214745229008828514110683031665288559908788, -1033265214745229008828514110681931116379759379315⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1009241782561842849966002591658486092261563546585, 1009241782561842849966002591658486094460586802138⟩,
   ⟨-1457702751905079816850638389571914834493562159720, -1457702751905079816850638389571914831189318777603⟩,
   ⟨1461491762877046754866047888801546016708982221415, 1461491762877046754866047888801546029908778291161⟩,
   ⟨-7597719518253363477351944352417341895304974031, -7597719518253363477351944352417278181116160868⟩,
   ⟨-2922924279431249638384150945069759441524403271033, -2922924279431249638384150945069759011660568292551⟩,
   ⟨60781140149474769206661261279806367114547951767, 60781140149474769206661261279810237797634782572⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013040676543266107458991310109440391838958946229, 1013040676543266107458991310109440394037982332855⟩,
   ⟨3798885425823101353046443144368185162370383256, 3798885425823101353046443144368188466613765373⟩,
   ⟨1461491762877046754866047888801546016708982221415, 1461491762877046754866047888801546029908778291161⟩,
   ⟨-7597719518253363477351944352417341895304974031, -7597719518253363477351944352417278181116160868⟩,
   ⟨-2922924279431249638384150945069759441524403271033, -2922924279431249638384150945069759011660568292551⟩,
   ⟨60781140149474769206661261279806367114547951767, 60781140149474769206661261279810237797634782572⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨7597787962846514985977436901908599154790799288, 7597787962846514985977436901908599154791061434⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨7558392459313559832145601222128282211664648414, 7558392459313559832145601222128282223096789943⟩,
   ⟨2892730343454695501666342835274918850210594015553, 2892730343454695501666342835274918854631504809716⟩,
   ⟨-11601154943656036245993953745988188547372677832520, -11601154943656036245993953745988188529734763221983⟩,
   ⟨34833698400805362977310443642853078718096676825719, 34833698400805362977310443642853078770964692091216⟩,
   ⟨-92930173828597306925265959587459560894368057034783, -92930173828597306925265959587459560753447654414943⟩,
   ⟨232385901711167775791822063778425928141403910356894, 232385901711167775791822063778425928493613459774270⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3789019505328497966238466920458720233557306028, 3789019505328497966238466920458720242146185468⟩,
   ⟨1453903883590410783819305756120857909055073044012, 1453903883590410783819305756120857912382195359794⟩,
   ⟨-2922963776935335327409167126171373073315521982387, -2922963776935335327409167126171373046864515125939⟩,
   ⟨30390741184613295101276366391145899238498533560, 30390741184613295101276366391146090426321789207⟩,
   ⟨11691539128776098317573463226288996464639186161127, 11691539128776098317573463226288998183039982905679⟩,
   ⟨-364684513813190713597371175138286424186550343950, -364684513813190713597371175138267090060864291756⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013030802067171347932241058578944812495120852613, 1013030802067171347932241058578944814702732987606⟩,
   ⟨-3798868314669033031332633451056925438489115708, -3798868314669033031332633451056918807123417809⟩,
   ⟨-1461472014058288572543119237369827056606539760972, -1461472014058288572543119237369827016955736834778⟩,
   ⟨22793021666359931623924422038728557343193559529, 22793021666359931623924422038728812245205628339⟩,
   ⟨8768614849344848679189312281219237023114782890094, 8768614849344848679189312281219239171379414613128⟩,
   ⟨-303903373663715944390709913858480057072002392183, -303903373663715944390709913858456852263229509184⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2633186722179549956921456566411770919344520963, 2633186722179549956921456566411771691150961470⟩,
   ⟨1013028894849809102238476354747502201705396166622, 1013028894849809102238476354747502206964784014216⟩,
   ⟨-5266337862762584826355217480855186620006443760, -5266337862762584826355217480855172842892592486⟩,
   ⟨-2026016723277980430771265305259302594725829075924, -2026016723277980430771265305259302501732485572487⟩,
   ⟨42130275925827329084477890351681653312481302868, 42130275925827329084477890351682446253842510850⟩,
   ⟨16207640994713393462500252612855931013792236491813, 16207640994713393462500252612855939985305636453255⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026061604134342695864482117157889624990241705226, 2026061604134342695864482117157889629405465975212⟩,
   ⟨-7597736629338066062665266902113850876978231416, -7597736629338066062665266902113837614246835618⟩,
   ⟨-2922944028116577145086238474739654113213079521944, -2922944028116577145086238474739654033911473669556⟩,
   ⟨45586043332719863247848844077457114686387119058, 45586043332719863247848844077457624490411256678⟩,
   ⟨17537229698689697358378624562438474046229565780188, 17537229698689697358378624562438478342758829226256⟩,
   ⟨-607806747327431888781419827716960114144004784366, -607806747327431888781419827716913704526459018368⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054255720340514644486557988192582577304858859354, 1054255720340514644486557988192582579602308963400⟩,
   ⟨3953461872420537624287296231529694199613247510, 3953461872420537624287296231529701118070837535⟩,
   ⟨1520975734554652322428546422772148495036888215533, 1520975734554652322428546422772148543033916087501⟩,
   ⟨10501070386403758242206971797691810815338043807, 10501070386403758242206971797692137085078133536⟩,
   ⟨4039973484824069342632433335509118163337227789989, 4039973484824069342632433335509121251160741000637⟩,
   ⟨30196969454378386341831779022960162069801161551, 30196969454378386341831779022994012904541337966⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1899451970271002747928827636830533546301073484, 1899451970271002747928827636830534107183763638⟩,
   ⟨730756565842382687427127152990334382016900344954, 730756565842382687427127152990334387417778291356⟩,
   ⟨4422087769004729258950242897895913803341203165, 4422087769004729258950242897895934258853498364⟩,
   ⟨1701265677271892775648772703936055435898231986136, 1701265677271892775648772703936055623170488479355⟩,
   ⟨11978561863794516518920747876805009477088124231, 11978561863794516518920747876806620419544409568⟩,
   ⟨4608400010078144526525701737969344295794502102447, 4608400010078144526525701737969363285694881922061⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2633173888816888957442442472899930598378939145, 2633173888816888957442442472899931370203971056⟩,
   ⟨1013014083241300084493070072962127712254198214421, 1013014083241300084493070072962127717542269723606⟩,
   ⟨-16662805918352183733914677859344532448057772949, -16662805918352183733914677859344504177094794373⟩,
   ⟨-6410274776470588393783933283468469945133508697557, -6410274776470588393783933283468469718988411794987⟩,
   ⟨232069345472689851051075124072986274430266145655, 232069345472689851051075124072988274230667221449⟩,
   ⟨89276225587194728888239522516201078338574475276579, 89276225587194728888239522516201100348152029520846⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013033832060058266815998724393846698796274480391, 1013033832060058266815998724393846704055677374463⟩,
   ⟨-1467503770245615587342200173033155147542000245, -1467503770245615587342200173033131965632514102⟩,
   ⟨-564584206556989352978771947318991060894245687211, -564584206556989352978771947318990861918448865734⟩,
   ⟨-11052888041551324132973528505674095330754690009, -11052888041551324132973528505671660431361116120⟩,
   ⟨-4251821787827157613826694935408592851258875887485, -4251821787827157613826694935408552861921736210863⟩,
   ⟨484198469968621984753572118616047106399426701450, 484198469968621984753572118616849037916019390845⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108505134105212113456865974902018587740248433779, 2108505134105212113456865974902018598687047695091⟩,
   ⟨3054428328014806526797869711773093480130380557, 3054428328014806526797869711773141762134949752⟩,
   ⟨1175121328879496371158801570240957127522581492489, 1175121328879496371158801570240957554147660523383⟩,
   ⟨33219030837223196284514503582781161764659721889, 33219030837223196284514503582786395052379092567⟩,
   ⟨12779482140570360148875843800651040152023484908307, 12779482140570360148875843800651126373508317371353⟩,
   ⟨-537787169997806619730401178003351094255812987865, -537787169997806619730401178001620734026419849378⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3798874063324185540529021092896688992887067237, 3798874063324185540529021092896690126120055893⟩,
   ⟨1461478648889448341448527583713029932150016106840, 1461478648889448341448527583713029947455288144430⟩,
   ⟨-17687941321911537177083399130150125514080002539, -17687941321911537177083399130150016259842964936⟩,
   ⟨-6804589793627364469198259933217612260502868128361, -6804589793627364469198259933217610975076666981994⟩,
   ⟨315956935178504143674681522487673161946804130933, 315956935178504143674681522487691735349845024726⟩,
   ⟨121543786978744342920807068675162121589299953015913, 121543786978744342920807068675162477367502058630315⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨7597768044747443033517739543850988570282466881, 7597768044747443033517739543850989703515586610⟩,
   ⟨2922980286220351259652212416429312951805948649816, 2922980286220351259652212416429312967111220687406⟩,
   ⟨-17687941321911537177083399130150125514080002539, -17687941321911537177083399130150016259842964936⟩,
   ⟨-6804589793627364469198259933217612260502868128361, -6804589793627364469198259933217610975076666981994⟩,
   ⟨315956935178504143674681522487673161946804130933, 315956935178504143674681522487691735349845024726⟩,
   ⟨121543786978744342920807068675162121589299953015913, 121543786978744342920807068675162477367502058630315⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨21922524559963543773055272490744243636135286549, 21922524559963543773055272490744246953542689742⟩,
   ⟨8433938327092607248484660667637671979266279469119, 8433938327092607248484660667637672041735730790153⟩,
   ⟨-51036610457313501181725424141648635441146556814, -51036610457313501181725424141648320089268107070⟩,
   ⟨-19633895901099707313228222000146144753397526976599, -19633895901099707313228222000146141001821702417899⟩,
   ⟨911659007033007192748384603803471066338334188818, 911659007033007192748384603803524659830215371032⟩,
   ⟨350701237450198055951921774391078471472481637699081, 350701237450198055951921774391079498792653682546598⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1899451970271002747928827636830533546301073484, 1899451970271002747928827636830534107183763638⟩,
   ⟨126631459236330158046871764299686268297368931085, 126631459236330158046871764299686270171225381921⟩,
   ⟨265578864502455804566432667532688905016937695, 265578864502455804566432667532690347631639623⟩,
   ⟨17705883805520274246416417369491707069421401796, 17705883805520274246416417369491710662929958703⟩,
   ⟨125235739963404937459101330776878988740926529, 125235739963404937459101330776885760233960964⟩,
   ⟨8349494438704103796968774799442262075380317857, 8349494438704103796968774799442284310835246597⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0002StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0002GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0003GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0003GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0003PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨4432047174048269527644776165804031130864610368, 4432047174048269527644776165804031130864741441⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1452664369350591901250217311774540048662792202314, 1452664369350591901250217311774540050861815457867⟩,
   ⟨-2905328738701183802500434623549080101723630915734, -2905328738701183802500434623549080097325584404628⟩,
   ⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2914166006681494819453902144490823068318724745290, 2914166006681494819453902144490823070517748000843⟩,
   ⟨-2905328738701183802500434623549080101723630915734, -2905328738701183802500434623549080097325584404628⟩,
   ⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1452664369350591901250217311774540050861815457867, -1452664369350591901250217311774540048662792202314⟩,
   ⟨2905328738701183802500434623549080097325584404628, 2905328738701183802500434623549080101723630915734⟩,
   ⟨-5810657477402367605000869247098160203447261831468, -5810657477402367605000869247098160194651168809256⟩,
   ⟨11621314954804735210001738494196320389302337618512, 11621314954804735210001738494196320406894523662936⟩,
   ⟨-23242629909609470420003476988392640813789047325872, -23242629909609470420003476988392640778604675237024⟩,
   ⟨46485259819218940840006953976785281557209350474048, 46485259819218940840006953976785281627578094651744⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨8837267980311016953467520941742968794117085109, 8837267980311016953467520941742970993140340662⟩,
   ⟨2905328738701183802500434623549080097325584404628, 2905328738701183802500434623549080101723630915734⟩,
   ⟨-5810657477402367605000869247098160203447261831468, -5810657477402367605000869247098160194651168809256⟩,
   ⟨11621314954804735210001738494196320389302337618512, 11621314954804735210001738494196320406894523662936⟩,
   ⟨-23242629909609470420003476988392640813789047325872, -23242629909609470420003476988392640778604675237024⟩,
   ⟨46485259819218940840006953976785281557209350474048, 46485259819218940840006953976785281627578094651744⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732966835459474844068944539400417960471577297066, 732966835459474844068944539400417961024672458094⟩,
   ⟨730744098549228583015715606743482241962158623375, 730744098549228583015715606743482244171184722726⟩,
   ⟨-4431992830267162163059527575029509575009018245, -4431992830267162163059527575029497447139494592⟩,
   ⟨-1461447876771916308742275629481501399426066539811, -1461447876771916308742275629481501311386326796832⟩,
   ⟨35455453553279794689427642435122216197774916317, 35455453553279794689427642435123015882717733672⟩,
   ⟨11691099177672699968810214078521691172883847834939, 11691099177672699968810214078521699891827607409534⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨4432033588046769934204246084552901287222051157, 4432033588046769934204246084552902393412373211⟩,
   ⟨1461488197098457166031431213486964483924317246753, 1461488197098457166031431213486964488342369445448⟩,
   ⟨-8863985660534324326119055150059016957683525184, -8863985660534324326119055150058997086613500495⟩,
   ⟨-2922895753543832617484551258963002774743061309587, -2922895753543832617484551258963002646881725363642⟩,
   ⟨70910907106559589378855284870244660132811488205, 70910907106559589378855284870245804028173810870⟩,
   ⟨23382198355345399937620428157043384620218281456178, 23382198355345399937620428157043397509204629044174⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩,
   ⟨92970519638437881680013907953570563114418700948096, 92970519638437881680013907953570563255156189303488⟩,
   ⟨-185941039276875763360027815907141126510312378606976, -185941039276875763360027815907141126228837401896192⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5810710913747124944549651419447906622553342564299, 5810710913747124944549651419447906631322841900528⟩,
   ⟨-11586179628262520500382997099828334243220375598738, -11586179628262520500382997099828334216938471276036⟩,
   ⟨34723403558245346791530249905117016478451547485637, 34723403558245346791530249905117016565986978732015⟩,
   ⟨-115650984323371916746117522632075425450158867602180, -115650984323371916746117522632075425135201514705530⟩,
   ⟨416118677474268726144463136551516418983596708348075, 416118677474268726144463136551516420173057375756968⟩,
   ⟨-1571504190258637022897838638252495117437073313724376, -1571504190258637022897838638252495112819968132444212⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨367594786184860552561086736028676838937402824350, 367594786184860552561086736028676839492175257759⟩,
   ⟨732960094964362164097245370530996992884711181181, 732960094964362164097245370530996996759706421332⟩,
   ⟨726291945555690992208078287165721154860697372096, 726291945555690992208078287165721193523350783326⟩,
   ⟨-1479175603548556206086989450699062919121756008962, -1479175603548556206086989450699062407730883653933⟩,
   ⟨-5810094135283070189715679396825729377097792480795, -5810094135283070189715679396825720923177442460572⟩,
   ⟨11992464908421183182740211608502358951428614031149, 11992464908421183182740211608502526674941518443917⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461488197098457166031431213486964483924317246751, 1461488197098457166031431213486964488342369445447⟩,
   ⟨-8863985660534324326119055150059021349000847022, -8863985660534324326119055150058992695296178683⟩,
   ⟨-2922895753543832617484551258963002838327047168981, -2922895753543832617484551258963002583297739504344⟩,
   ⟨70910907106559589378855284870243600194070585429, 70910907106559589378855284870246863966914708940⟩,
   ⟨23382198355345399937620428157043363823768807736807, 23382198355345399937620428157043418305654102932555⟩,
   ⟨-1205462922993932855719990119923538837765319099007, -1205462922993932855719990119922439408869411527636⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1008610412272733567070593870872814919869682069664, 1008610412272733567070593870872814922068705325217⟩,
   ⟨-1457069603742856148269480586631730119468212008290, -1457069603742856148269480586631730116163018653294⟩,
   ⟨1461488197098457166031431213486964479532979702513, 1461488197098457166031431213486964492733706989687⟩,
   ⟨-8863985660534324326119055150059038874420783811, -8863985660534324326119055150058975169876241873⟩,
   ⟨-2922895753543832617484551258963002925648768510430, -2922895753543832617484551258963002495976018162741⟩,
   ⟨70910907106559589378855284870243298171103995214, 70910907106559589378855284870247165989881302958⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013042459446781836598238647038618951000546680032, 1013042459446781836598238647038618953199570066658⟩,
   ⟨4432033588046769934204246084552900187720534686, 4432033588046769934204246084552903492913889682⟩,
   ⟨1461488197098457166031431213486964479532979702513, 1461488197098457166031431213486964492733706989687⟩,
   ⟨-8863985660534324326119055150059038874420783811, -8863985660534324326119055150058975169876241873⟩,
   ⟨-2922895753543832617484551258963002925648768510430, -2922895753543832617484551258963002495976018162741⟩,
   ⟨70910907106559589378855284870243298171103995214, 70910907106559589378855284870247165989881302958⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨8864094348096539055289552331608062261729220736, 8864094348096539055289552331608062261729482882⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨8810495792230430583996800065075990662720253411, 8810495792230430583996800065075990676057720797⟩,
   ⟨2887707747116722941332441023418928115973468963034, 2887707747116722941332441023418928120398190408911⟩,
   ⟨-11586072971635813487665751293936016444243642649289, -11586072971635813487665751293936016426598106735324⟩,
   ⟨34793460898076362185333241082068353242498551089161, 34793460898076362185333241082068353295381808961514⟩,
   ⟨-92829551705762194790669959152529347404552665248900, -92829551705762194790669959152529347263601777415347⟩,
   ⟨232144363230743330421346872281843976084412905304743, 232144363230743330421346872281843976436683425149544⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨4418606900402690112352105789787325213058437751, 4418606900402690112352105789787325223081665559⟩,
   ⟨1452637597326712425831212391237869855436739162058, 1452637597326712425831212391237869858768627422544⟩,
   ⟨-2922949513896821530479419821052529082063644322445, -2922949513896821530479419821052529055602211839667⟩,
   ⟨35455725268712037531765014203345594015342870300, 35455725268712037531765014203345785181684020631⟩,
   ⟨11691367974740941064868663038304167230909607283494, 11691367974740941064868663038304168948369765436401⟩,
   ⟨-425461747332507530080414671061717681725015800271, -425461747332507530080414671061698365134348485197⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013029019173136257182945976662602245082740507415, 1013029019173136257182945976662602247291786990776⟩,
   ⟨-4432006416143722438268195393860264031472846232, -4432006416143722438268195393860257394391230750⟩,
   ⟨-1461461316798364364447988607565564602530664619932, -1461461316798364364447988607565564562868504849980⟩,
   ⟨26591739608177713205645959053286555140922086489, 26591739608177713205645959053286810011807778758⟩,
   ⟨8768472221197108447384111779341164305260838773064, 8768472221197108447384111779341166452393747273660⟩,
   ⟨-354550840225947940701559386191474383553911805057, -354550840225947940701559386191451199144467182239⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3072051585701596706808872791108439333462739790, 3072051585701596706808872791108440106884025656⟩,
   ⟨1013026423240433227719406659210676427881362027508, 1013026423240433227719406659210676433142725485540⟩,
   ⟨-6144046669123151393212624303142428212549485031, -6144046669123151393212624303142414425636279418⟩,
   ⟨-2025996950639544352313850594809509851933875240103, -2025996950639544352313850594809509758909265995234⟩,
   ⟨49151695331859968700750605744156539127354371408, 49151695331859968700750605744157332121894495477⟩,
   ⟨16207304865301054185672751681403318838756218222757, 16207304865301054185672751681403327807902387186960⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026058038346272514365891953325204490165481014830, 2026058038346272514365891953325204494583573981552⟩,
   ⟨-8864012832287444876536390787720528062945692464, -8864012832287444876536390787720514788782461500⟩,
   ⟨-2922922633596728728895977215131129205061329239864, -2922922633596728728895977215131129125737009699960⟩,
   ⟨53183479216355426411291918106573110281844172978, 53183479216355426411291918106573620023615557516⟩,
   ⟨17536944442394216894768223558682328610521677546128, 17536944442394216894768223558682332904787494547320⟩,
   ⟨-709101680451895881403118772382948767107823610114, -709101680451895881403118772382902398288934364478⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054257575792036447495006725271995438108165491024, 1054257575792036447495006725271995440407116405838⟩,
   ⟨4612381532754356182049742886291375590478682018, 4612381532754356182049742886291382517794061799⟩,
   ⟨1520980662951213887539816428495391202698847008625, 1520980662951213887539816428495391250729560465588⟩,
   ⟨12251274707922461985046496241121292771063839230, 12251274707922461985046496241121619271169823467⟩,
   ⟨4039987656965937276141588236698124812490751651809, 4039987656965937276141588236698127901424155699901⟩,
   ⟨35229881169160705361391263356189127259187129407, 35229881169160705361391263356222983923705074203⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨2216031494405062752508497619575344887591657153, 2216031494405062752508497619575345450333240672⟩,
   ⟨730758641230949245924073005866500360178179100662, 730758641230949245924073005866500365583974407022⟩,
   ⟨5159112963951755155733510886673696771294920908, 5159112963951755155733510886673717268457096354⟩,
   ⟨1701271299090202638490222947537057671540755860439, 1701271299090202638490222947537057859044456654650⟩,
   ⟨13975021569952707808520703419710272363178803552, 13975021569952707808520703419711885403980784883⟩,
   ⟨4608419299961120060495352122370001824709232543618, 4608419299961120060495352122370020831837225637959⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3072031206780558049127021368370408476218695460, 3072031206780558049127021368370409249665290598⟩,
   ⟨1013006263025663507566285128056668557845118515545, 1013006263025663507566285128056668563139966404432⟩,
   ⟨-19439848544091577363064335565327144283006266190, -19439848544091577363064335565327115968850862486⟩,
   ⟨-6410165861538449246924091535764809883486675270253, -6410165861538449246924091535764809657108865540066⟩,
   ⟨270745114576272462809589920379253191653171583895, 270745114576272462809589920379255192898699650808⟩,
   ⟨89273543274863423554384306293082501043088598184224, 89273543274863423554384306293082523060830605944772⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013033143325756309149727733978068461295609119232, 1013033143325756309149727733978068466556993023032⟩,
   ⟨-1712094596448188483537431662099466168344241519, -1712094596448188483537431662099442975080047615⟩,
   ⟨-564589393885173417024531015386647201785069949337, -564589393885173417024531015386647002780671487365⟩,
   ⟨-12894818543115888513114180941964584232004549749, -12894818543115888513114180941962149753517911390⟩,
   ⟨-4251594544358857111163726330284692234218123645183, -4251594544358857111163726330284652265279650350850⟩,
   ⟨564888796082169251791165846680904505391179251353, 564888796082169251791165846681705769680203527223⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108506567621796718558678379524329774465166048588, 2108506567621796718558678379524329785416103428112⟩,
   ⟨3563518849096486418568061931465055220460039351, 3563518849096486418568061931465103531463762478⟩,
   ⟨1175136919282828557301909706713512770389759583068, 1175136919282828557301909706713513197126474808429⟩,
   ⟨38755317528568187924353410762939106746247959560, 38755317528568187924353410762944339913358403268⟩,
   ⟨12779229747488392007337929737251823165483434960211, 12779229747488392007337929737251909356071675209382⟩,
   ⟨-627405053349202334927841138810676930461046576513, -627405053349202334927841138808947735582306231168⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨4432015544823747344792586635355455626083042929, 4432015544823747344792586635355456764952001001⟩,
   ⟨1461470347562211001295325898301966062640113123257, 1461470347562211001295325898301966077972808092558⟩,
   ⟨-20635801182202413106903140272200161142480304420, -20635801182202413106903140272200051631992921925⟩,
   ⟨-6804441508924516936735345023571718818435998372264, -6804441508924516936735345023571717530534307112688⟩,
   ⟨368611063248632116416029443291967759925022186370, 368611063248632116416029443291986367074043331088⟩,
   ⟨121538138339702979192258419718343542677269055509978, 121538138339702979192258419718343898992496337694387⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨8864062718872016872437362801159486756947653297, 8864062718872016872437362801159487895816742442⟩,
   ⟨2922971984893113919499010731018249082296045666233, 2922971984893113919499010731018249097628740635534⟩,
   ⟨-20635801182202413106903140272200161142480304420, -20635801182202413106903140272200051631992921925⟩,
   ⟨-6804441508924516936735345023571718818435998372264, -6804441508924516936735345023571717530534307112688⟩,
   ⟨368611063248632116416029443291967759925022186370, 368611063248632116416029443291986367074043331088⟩,
   ⟨121538138339702979192258419718343542677269055509978, 121538138339702979192258419718343898992496337694387⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨25576278653290801068564484572534951173178482847, 25576278653290801068564484572534954514779156158⟩,
   ⟨8433914374525331034248733813007775839547330741177, 8433914374525331034248733813007775902095855922917⟩,
   ⟨-59542336060668059595785538615968330763643121054, -59542336060668059595785538615968014653918865998⟩,
   ⟨-19633468041888831655957843959201495907483665007312, -19633468041888831655957843959201492148766014593632⟩,
   ⟨1063586705931219175828353935967259045607470201994, 1063586705931219175828353935967312736799461541812⟩,
   ⟨350684938923132561473077375896348019888618937927828, 350684938923132561473077375896349048758282721275202⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨2216031494405062752508497619575344887591657153, 2216031494405062752508497619575345450333240672⟩,
   ⟨126632178514718030923125166737428383839271906335, 126632178514718030923125166737428385715178394759⟩,
   ⟨309843987121568699484257837874234365890079494, 309843987121568699484257837874235813062452185⟩,
   ⟨17706222987281792287792134564265096069608050215, 17706222987281792287792134564265099670368624518⟩,
   ⟨146109769710439925921990774554117754074375165, 146109769710439925921990774554124544852966631⟩,
   ⟨8349735541304469347322506340359990025433997372, 8349735541304469347322506340360012316988034835⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0003StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0003GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0004GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0004GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0004PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨4432047174048269527644776165804031130864610368, 4432047174048269527644776165804031130864741441⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1452664369350591901250217311774540048662792202314, 1452664369350591901250217311774540050861815457867⟩,
   ⟨-2905328738701183802500434623549080101723630915734, -2905328738701183802500434623549080097325584404628⟩,
   ⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2914166006681494819453902144490823068318724745290, 2914166006681494819453902144490823070517748000843⟩,
   ⟨-2905328738701183802500434623549080101723630915734, -2905328738701183802500434623549080097325584404628⟩,
   ⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1452664369350591901250217311774540050861815457867, -1452664369350591901250217311774540048662792202314⟩,
   ⟨2905328738701183802500434623549080097325584404628, 2905328738701183802500434623549080101723630915734⟩,
   ⟨-5810657477402367605000869247098160203447261831468, -5810657477402367605000869247098160194651168809256⟩,
   ⟨11621314954804735210001738494196320389302337618512, 11621314954804735210001738494196320406894523662936⟩,
   ⟨-23242629909609470420003476988392640813789047325872, -23242629909609470420003476988392640778604675237024⟩,
   ⟨46485259819218940840006953976785281557209350474048, 46485259819218940840006953976785281627578094651744⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨8837267980311016953467520941742968794117085109, 8837267980311016953467520941742970993140340662⟩,
   ⟨2905328738701183802500434623549080097325584404628, 2905328738701183802500434623549080101723630915734⟩,
   ⟨-5810657477402367605000869247098160203447261831468, -5810657477402367605000869247098160194651168809256⟩,
   ⟨11621314954804735210001738494196320389302337618512, 11621314954804735210001738494196320406894523662936⟩,
   ⟨-23242629909609470420003476988392640813789047325872, -23242629909609470420003476988392640778604675237024⟩,
   ⟨46485259819218940840006953976785281557209350474048, 46485259819218940840006953976785281627578094651744⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732966835459474844068944539400417960471577297066, 732966835459474844068944539400417961024672458094⟩,
   ⟨730744098549228583015715606743482241962158623375, 730744098549228583015715606743482244171184722726⟩,
   ⟨-4431992830267162163059527575029509575009018245, -4431992830267162163059527575029497447139494592⟩,
   ⟨-1461447876771916308742275629481501399426066539811, -1461447876771916308742275629481501311386326796832⟩,
   ⟨35455453553279794689427642435122216197774916317, 35455453553279794689427642435123015882717733672⟩,
   ⟨11691099177672699968810214078521691172883847834939, 11691099177672699968810214078521699891827607409534⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨4432033588046769934204246084552901287222051157, 4432033588046769934204246084552902393412373211⟩,
   ⟨1461488197098457166031431213486964483924317246753, 1461488197098457166031431213486964488342369445448⟩,
   ⟨-8863985660534324326119055150059016957683525184, -8863985660534324326119055150058997086613500495⟩,
   ⟨-2922895753543832617484551258963002774743061309587, -2922895753543832617484551258963002646881725363642⟩,
   ⟨70910907106559589378855284870244660132811488205, 70910907106559589378855284870245804028173810870⟩,
   ⟨23382198355345399937620428157043384620218281456178, 23382198355345399937620428157043397509204629044174⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩,
   ⟨92970519638437881680013907953570563114418700948096, 92970519638437881680013907953570563255156189303488⟩,
   ⟨-185941039276875763360027815907141126510312378606976, -185941039276875763360027815907141126228837401896192⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5810710913747124944549651419447906622553342564299, 5810710913747124944549651419447906631322841900528⟩,
   ⟨-11586179628262520500382997099828334243220375598738, -11586179628262520500382997099828334216938471276036⟩,
   ⟨34723403558245346791530249905117016478451547485637, 34723403558245346791530249905117016565986978732015⟩,
   ⟨-115650984323371916746117522632075425450158867602180, -115650984323371916746117522632075425135201514705530⟩,
   ⟨416118677474268726144463136551516418983596708348075, 416118677474268726144463136551516420173057375756968⟩,
   ⟨-1571504190258637022897838638252495117437073313724376, -1571504190258637022897838638252495112819968132444212⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨367594786184860552561086736028676838937402824350, 367594786184860552561086736028676839492175257759⟩,
   ⟨732960094964362164097245370530996992884711181181, 732960094964362164097245370530996996759706421332⟩,
   ⟨726291945555690992208078287165721154860697372096, 726291945555690992208078287165721193523350783326⟩,
   ⟨-1479175603548556206086989450699062919121756008962, -1479175603548556206086989450699062407730883653933⟩,
   ⟨-5810094135283070189715679396825729377097792480795, -5810094135283070189715679396825720923177442460572⟩,
   ⟨11992464908421183182740211608502358951428614031149, 11992464908421183182740211608502526674941518443917⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461488197098457166031431213486964483924317246751, 1461488197098457166031431213486964488342369445447⟩,
   ⟨-8863985660534324326119055150059021349000847022, -8863985660534324326119055150058992695296178683⟩,
   ⟨-2922895753543832617484551258963002838327047168981, -2922895753543832617484551258963002583297739504344⟩,
   ⟨70910907106559589378855284870243600194070585429, 70910907106559589378855284870246863966914708940⟩,
   ⟨23382198355345399937620428157043363823768807736807, 23382198355345399937620428157043418305654102932555⟩,
   ⟨-1205462922993932855719990119923538837765319099007, -1205462922993932855719990119922439408869411527636⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1008610412272733567070593870872814919869682069664, 1008610412272733567070593870872814922068705325217⟩,
   ⟨-1457069603742856148269480586631730119468212008290, -1457069603742856148269480586631730116163018653294⟩,
   ⟨1461488197098457166031431213486964479532979702513, 1461488197098457166031431213486964492733706989687⟩,
   ⟨-8863985660534324326119055150059038874420783811, -8863985660534324326119055150058975169876241873⟩,
   ⟨-2922895753543832617484551258963002925648768510430, -2922895753543832617484551258963002495976018162741⟩,
   ⟨70910907106559589378855284870243298171103995214, 70910907106559589378855284870247165989881302958⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013042459446781836598238647038618951000546680032, 1013042459446781836598238647038618953199570066658⟩,
   ⟨4432033588046769934204246084552900187720534686, 4432033588046769934204246084552903492913889682⟩,
   ⟨1461488197098457166031431213486964479532979702513, 1461488197098457166031431213486964492733706989687⟩,
   ⟨-8863985660534324326119055150059038874420783811, -8863985660534324326119055150058975169876241873⟩,
   ⟨-2922895753543832617484551258963002925648768510430, -2922895753543832617484551258963002495976018162741⟩,
   ⟨70910907106559589378855284870243298171103995214, 70910907106559589378855284870247165989881302958⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨8864094348096539055289552331608062261729220736, 8864094348096539055289552331608062261729482882⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨8810495792230430583996800065075990662720253411, 8810495792230430583996800065075990676057720797⟩,
   ⟨2887707747116722941332441023418928115973468963034, 2887707747116722941332441023418928120398190408911⟩,
   ⟨-11586072971635813487665751293936016444243642649289, -11586072971635813487665751293936016426598106735324⟩,
   ⟨34793460898076362185333241082068353242498551089161, 34793460898076362185333241082068353295381808961514⟩,
   ⟨-92829551705762194790669959152529347404552665248900, -92829551705762194790669959152529347263601777415347⟩,
   ⟨232144363230743330421346872281843976084412905304743, 232144363230743330421346872281843976436683425149544⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨4418606900402690112352105789787325213058437751, 4418606900402690112352105789787325223081665559⟩,
   ⟨1452637597326712425831212391237869855436739162058, 1452637597326712425831212391237869858768627422544⟩,
   ⟨-2922949513896821530479419821052529082063644322445, -2922949513896821530479419821052529055602211839667⟩,
   ⟨35455725268712037531765014203345594015342870300, 35455725268712037531765014203345785181684020631⟩,
   ⟨11691367974740941064868663038304167230909607283494, 11691367974740941064868663038304168948369765436401⟩,
   ⟨-425461747332507530080414671061717681725015800271, -425461747332507530080414671061698365134348485197⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013029019173136257182945976662602245082740507415, 1013029019173136257182945976662602247291786990776⟩,
   ⟨-4432006416143722438268195393860264031472846232, -4432006416143722438268195393860257394391230750⟩,
   ⟨-1461461316798364364447988607565564602530664619932, -1461461316798364364447988607565564562868504849980⟩,
   ⟨26591739608177713205645959053286555140922086489, 26591739608177713205645959053286810011807778758⟩,
   ⟨8768472221197108447384111779341164305260838773064, 8768472221197108447384111779341166452393747273660⟩,
   ⟨-354550840225947940701559386191474383553911805057, -354550840225947940701559386191451199144467182239⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3072051585701596706808872791108439333462739790, 3072051585701596706808872791108440106884025656⟩,
   ⟨1013026423240433227719406659210676427881362027508, 1013026423240433227719406659210676433142725485540⟩,
   ⟨-6144046669123151393212624303142428212549485031, -6144046669123151393212624303142414425636279418⟩,
   ⟨-2025996950639544352313850594809509851933875240103, -2025996950639544352313850594809509758909265995234⟩,
   ⟨49151695331859968700750605744156539127354371408, 49151695331859968700750605744157332121894495477⟩,
   ⟨16207304865301054185672751681403318838756218222757, 16207304865301054185672751681403327807902387186960⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026058038346272514365891953325204490165481014830, 2026058038346272514365891953325204494583573981552⟩,
   ⟨-8864012832287444876536390787720528062945692464, -8864012832287444876536390787720514788782461500⟩,
   ⟨-2922922633596728728895977215131129205061329239864, -2922922633596728728895977215131129125737009699960⟩,
   ⟨53183479216355426411291918106573110281844172978, 53183479216355426411291918106573620023615557516⟩,
   ⟨17536944442394216894768223558682328610521677546128, 17536944442394216894768223558682332904787494547320⟩,
   ⟨-709101680451895881403118772382948767107823610114, -709101680451895881403118772382902398288934364478⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054257575792036447495006725271995438108165491024, 1054257575792036447495006725271995440407116405838⟩,
   ⟨4612381532754356182049742886291375590478682018, 4612381532754356182049742886291382517794061799⟩,
   ⟨1520980662951213887539816428495391202698847008625, 1520980662951213887539816428495391250729560465588⟩,
   ⟨12251274707922461985046496241121292771063839230, 12251274707922461985046496241121619271169823467⟩,
   ⟨4039987656965937276141588236698124812490751651809, 4039987656965937276141588236698127901424155699901⟩,
   ⟨35229881169160705361391263356189127259187129407, 35229881169160705361391263356222983923705074203⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨2216031494405062752508497619575344887591657153, 2216031494405062752508497619575345450333240672⟩,
   ⟨730758641230949245924073005866500360178179100662, 730758641230949245924073005866500365583974407022⟩,
   ⟨5159112963951755155733510886673696771294920908, 5159112963951755155733510886673717268457096354⟩,
   ⟨1701271299090202638490222947537057671540755860439, 1701271299090202638490222947537057859044456654650⟩,
   ⟨13975021569952707808520703419710272363178803552, 13975021569952707808520703419711885403980784883⟩,
   ⟨4608419299961120060495352122370001824709232543618, 4608419299961120060495352122370020831837225637959⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3072031206780558049127021368370408476218695460, 3072031206780558049127021368370409249665290598⟩,
   ⟨1013006263025663507566285128056668557845118515545, 1013006263025663507566285128056668563139966404432⟩,
   ⟨-19439848544091577363064335565327144283006266190, -19439848544091577363064335565327115968850862486⟩,
   ⟨-6410165861538449246924091535764809883486675270253, -6410165861538449246924091535764809657108865540066⟩,
   ⟨270745114576272462809589920379253191653171583895, 270745114576272462809589920379255192898699650808⟩,
   ⟨89273543274863423554384306293082501043088598184224, 89273543274863423554384306293082523060830605944772⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013033143325756309149727733978068461295609119232, 1013033143325756309149727733978068466556993023032⟩,
   ⟨-1712094596448188483537431662099466168344241519, -1712094596448188483537431662099442975080047615⟩,
   ⟨-564589393885173417024531015386647201785069949337, -564589393885173417024531015386647002780671487365⟩,
   ⟨-12894818543115888513114180941964584232004549749, -12894818543115888513114180941962149753517911390⟩,
   ⟨-4251594544358857111163726330284692234218123645183, -4251594544358857111163726330284652265279650350850⟩,
   ⟨564888796082169251791165846680904505391179251353, 564888796082169251791165846681705769680203527223⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108506567621796718558678379524329774465166048588, 2108506567621796718558678379524329785416103428112⟩,
   ⟨3563518849096486418568061931465055220460039351, 3563518849096486418568061931465103531463762478⟩,
   ⟨1175136919282828557301909706713512770389759583068, 1175136919282828557301909706713513197126474808429⟩,
   ⟨38755317528568187924353410762939106746247959560, 38755317528568187924353410762944339913358403268⟩,
   ⟨12779229747488392007337929737251823165483434960211, 12779229747488392007337929737251909356071675209382⟩,
   ⟨-627405053349202334927841138810676930461046576513, -627405053349202334927841138808947735582306231168⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨4432015544823747344792586635355455626083042929, 4432015544823747344792586635355456764952001001⟩,
   ⟨1461470347562211001295325898301966062640113123257, 1461470347562211001295325898301966077972808092558⟩,
   ⟨-20635801182202413106903140272200161142480304420, -20635801182202413106903140272200051631992921925⟩,
   ⟨-6804441508924516936735345023571718818435998372264, -6804441508924516936735345023571717530534307112688⟩,
   ⟨368611063248632116416029443291967759925022186370, 368611063248632116416029443291986367074043331088⟩,
   ⟨121538138339702979192258419718343542677269055509978, 121538138339702979192258419718343898992496337694387⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨8864062718872016872437362801159486756947653297, 8864062718872016872437362801159487895816742442⟩,
   ⟨2922971984893113919499010731018249082296045666233, 2922971984893113919499010731018249097628740635534⟩,
   ⟨-20635801182202413106903140272200161142480304420, -20635801182202413106903140272200051631992921925⟩,
   ⟨-6804441508924516936735345023571718818435998372264, -6804441508924516936735345023571717530534307112688⟩,
   ⟨368611063248632116416029443291967759925022186370, 368611063248632116416029443291986367074043331088⟩,
   ⟨121538138339702979192258419718343542677269055509978, 121538138339702979192258419718343898992496337694387⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨25576278653290801068564484572534951173178482847, 25576278653290801068564484572534954514779156158⟩,
   ⟨8433914374525331034248733813007775839547330741177, 8433914374525331034248733813007775902095855922917⟩,
   ⟨-59542336060668059595785538615968330763643121054, -59542336060668059595785538615968014653918865998⟩,
   ⟨-19633468041888831655957843959201495907483665007312, -19633468041888831655957843959201492148766014593632⟩,
   ⟨1063586705931219175828353935967259045607470201994, 1063586705931219175828353935967312736799461541812⟩,
   ⟨350684938923132561473077375896348019888618937927828, 350684938923132561473077375896349048758282721275202⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨2216031494405062752508497619575344887591657153, 2216031494405062752508497619575345450333240672⟩,
   ⟨126632178514718030923125166737428383839271906335, 126632178514718030923125166737428385715178394759⟩,
   ⟨309843987121568699484257837874234365890079494, 309843987121568699484257837874235813062452185⟩,
   ⟨17706222987281792287792134564265096069608050215, 17706222987281792287792134564265099670368624518⟩,
   ⟨146109769710439925921990774554117754074375165, 146109769710439925921990774554124544852966631⟩,
   ⟨8349735541304469347322506340359990025433997372, 8349735541304469347322506340360012316988034835⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0004StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0004GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0005GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0005GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0005PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨3165742448647063503620071141085134670978008272, 3165742448647063503620071141085134670978139345⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1455183847209450510423929547351191475581853796619, 1455183847209450510423929547351191477780877052172⟩,
   ⟨-2910367694418901020847859094702382955561754104344, -2910367694418901020847859094702382951163707593238⟩,
   ⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2916685484540353428627614380067474495237786339595, 2916685484540353428627614380067474497436809595148⟩,
   ⟨-2910367694418901020847859094702382955561754104344, -2910367694418901020847859094702382951163707593238⟩,
   ⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1455183847209450510423929547351191477780877052172, -1455183847209450510423929547351191475581853796619⟩,
   ⟨2910367694418901020847859094702382951163707593238, 2910367694418901020847859094702382955561754104344⟩,
   ⟨-5820735388837802041695718189404765911123508208688, -5820735388837802041695718189404765902327415186476⟩,
   ⟨11641470777675604083391436378809531804654830372952, 11641470777675604083391436378809531822247016417376⟩,
   ⟨-23282941555351208166782872757619063644494032834752, -23282941555351208166782872757619063609309660745904⟩,
   ⟨46565883110702416333565745515238127218619321491808, 46565883110702416333565745515238127288988065669504⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨6317790121452407779755285365091541875055490804, 6317790121452407779755285365091544074078746357⟩,
   ⟨2910367694418901020847859094702382951163707593238, 2910367694418901020847859094702382955561754104344⟩,
   ⟨-5820735388837802041695718189404765911123508208688, -5820735388837802041695718189404765902327415186476⟩,
   ⟨11641470777675604083391436378809531804654830372952, 11641470777675604083391436378809531822247016417376⟩,
   ⟨-23282941555351208166782872757619063644494032834752, -23282941555351208166782872757619063609309660745904⟩,
   ⟨46565883110702416333565745515238127218619321491808, 46565883110702416333565745515238127288988065669504⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732333687414200146751666367797233241977277884198, 732333687414200146751666367797233242529417913689⟩,
   ⟨730747390036414353255079013483189758276273844180, 730747390036414353255079013483189760482441997127⟩,
   ⟨-3165722644090125483777940309445342039332241981, -3165722644090125483777940309445329920939629788⟩,
   ⟨-1461474208395127321413702826276473449598156002578, -1461474208395127321413702826276473361580685614669⟩,
   ⟨25325602912670299197971919818208161714705809545, 25325602912670299197971919818208961619232190312⟩,
   ⟨11691546808959017892422700282393992692624128902965, 11691546808959017892422700282394001418557117274483⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨3165737497497375299647902878183464298623225420, 3165737497497375299647902878183465402903284402⟩,
   ⟨1461494780072828706510158026966379516552547688362, 1461494780072828706510158026966379520964883994253⟩,
   ⟨-6331445288180250967555880618890681884414796087, -6331445288180250967555880618890662036128947458⟩,
   ⟨-2922948416790254642827405652552946875064297735735, -2922948416790254642827405652552946747293385498721⟩,
   ⟨50651205825340598395943839636416551441468213567, 50651205825340598395943839636417695226407785898⟩,
   ⟨23383093617918035784845400564787987663279178948066, 23383093617918035784845400564788000559083313407547⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩,
   ⟨93131766221404832667131491030476254437238642983616, 93131766221404832667131491030476254577976131339008⟩,
   ⟨-186263532442809665334262982060952509155952262678016, -186263532442809665334262982060952508874477285967232⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5820762699427813843697902082924574923217751631647, 5820762699427813843697902082924574931994832745770⟩,
   ⟨-11616308859549841660281150811428401738232092602488, -11616308859549841660281150811428401711919861168208⟩,
   ⟨34823764660523762557733166866904075043024614299881, 34823764660523762557733166866904075130681353992572⟩,
   ⟨-116012117086743842064149794709997236878231383135534, -116012117086743842064149794709997236562788796453626⟩,
   ⟨417482585236272951923033433324750819032535864322699, 417482585236272951923033433324750820223937466872632⟩,
   ⟨-1576798574723686975025002242268527026317773736151508, -1576798574723686975025002242268527021692904814307188⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨366959992395992970124126861055638362287000932616, 366959992395992970124126861055638362840336944617⟩,
   ⟨732330251358459415996967983637912425435746279368, 732330251358459415996967983637912429303105497825⟩,
   ⟨727571381553473535223073472828791347508894545099, 727571381553473535223073472828791386120254391772⟩,
   ⟨-1474137009851462471012688786185577941945391040820, -1474137009851462471012688786185577430900419575306⟩,
   ⟨-5820447801566838647013378221378794192984473556311, -5820447801566838647013378221378785739272211600128⟩,
   ⟨11906812383968676669790001359607885927118736094112, 11906812383968676669790001359608053755884645988574⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461494780072828706510158026966379516552547688360, 1461494780072828706510158026966379520964883994254⟩,
   ⟨-6331445288180250967555880618890686277667104258, -6331445288180250967555880618890657642876639283⟩,
   ⟨-2922948416790254642827405652552946938702106168077, -2922948416790254642827405652552946683655577066307⟩,
   ⟨50651205825340598395943839636415490246033617976, 50651205825340598395943839636418756421842385110⟩,
   ⟨23383093617918035784845400564787966832326146466299, 23383093617918035784845400564788021390036345588828⟩,
   ⟨-861062300038635109469204308856441978125717241897, -861062300038635109469204308855340309162801957695⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1009873425488092576137085252579843090075366491834, 1009873425488092576137085252579843092274389747387⟩,
   ⟨-1458335899833405542904036929838099556456815786506, -1458335899833405542904036929838099553153522789625⟩,
   ⟨1461494780072828706510158026966379512159285062592, 1461494780072828706510158026966379525358146620025⟩,
   ⟨-6331445288180250967555880618890703822179377604, -6331445288180250967555880618890640098364365948⟩,
   ⟨-2922948416790254642827405652552947026206259094056, -2922948416790254642827405652552946596151424140362⟩,
   ⟨50651205825340598395943839636415186560138489559, 50651205825340598395943839636419060107737509656⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013039167936739639640705323720928224746344500106, 1013039167936739639640705323720928226945367886732⟩,
   ⟨3165737497497375299647902878183463199116756470, 3165737497497375299647902878183466502409753351⟩,
   ⟨1461494780072828706510158026966379512159285062592, 1461494780072828706510158026966379525358146620025⟩,
   ⟨-6331445288180250967555880618890703822179377604, -6331445288180250967555880618890640098364365948⟩,
   ⟨-2922948416790254642827405652552947026206259094056, -2922948416790254642827405652552946596151424140362⟩,
   ⟨50651205825340598395943839636415186560138489559, 50651205825340598395943839636419060107737509656⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨6331484897294127007240142282170269341956016544, 6331484897294127007240142282170269341956278690⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨6304115107403708153800815813967588634781314355, 6304115107403708153800815813967588644308135022⟩,
   ⟨2897759464204093604540257463074447773875091323195, 2897759464204093604540257463074447778292191475634⟩,
   ⟨-11616254317245989250776233115553661467707891159956, -11616254317245989250776233115553661450077597832867⟩,
   ⟨34873979412167582584943902609916854704810026038687, 34873979412167582584943902609916854757662798737288⟩,
   ⟨-93030900379686373336670677977452773159819630309328, -93030900379686373336670677977452773018929712823278⟩,
   ⟨232627683870075163006907101470143673256478747138365, 232627683870075163006907101470143673608627326288159⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3158885179848238287049399703192386431344052956, 3158885179848238287049399703192386438499409984⟩,
   ⟨1455170172238188959646078245700564742489903387797, 1455170172238188959646078245700564745812260169092⟩,
   ⟨-2922975845672407363214785548343737132033200427890, -2922975845672407363214785548343737105592627428590⟩,
   ⟨25325701934809185157683459154881220409288238253, 25325701934809185157683459154881411618513297234⟩,
   ⟨11691683952147185757426256668688366072888313337640, 11691683952147185757426256668688367792229256793112⟩,
   ⟨-303905888255236543912043822427512746725035830757, -303905888255236543912043822427493395062872512997⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013032310667940814424134652283035476506710544790, 1013032310667940814424134652283035478712889157371⟩,
   ⟨-3165727595216583257958684137534813966912398709, -3165727595216583257958684137534807341262620533⟩,
   ⟨-1461481065599578656704627521377357619873915365298, -1461481065599578656704627521377357580234480808565⟩,
   ⟨18994256646628934190127578535990516587108860649, 18994256646628934190127578535990771520148931286⟩,
   ⟨8768735535356931114598851016135419046682054243584, 8768735535356931114598851016135421196077832652750⟩,
   ⟨-253254682429895945516099982791097560164897341198, -253254682429895945516099982791074334955135003341⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2194322020783202608922500783837593197402534350, 2194322020783202608922500783837593967594416160⟩,
   ⟨1013030986210558559380113357906848181938121234761, 1013030986210558559380113357906848187195532642770⟩,
   ⟨-4388623450371691380801997168610179643736171572, -4388623450371691380801997168610165876426296590⟩,
   ⟨-2026033454020320912807951347800027652150370099736, -2026033454020320912807951347800027559188358554922⟩,
   ⟨35108740509796313435887247342337644600821790462, 35108740509796313435887247342338437488339286029⟩,
   ⟨16207925414029137566421896378130607525075014048345, 16207925414029137566421896378130616498948259801580⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026064621335881628848269304566070953013421089580, 2026064621335881628848269304566070957425778314742⟩,
   ⟨-6331455190433166515917368275069627933824797418, -6331455190433166515917368275069614682525241066⟩,
   ⟨-2922962131199157313409255042754715239747830730596, -2922962131199157313409255042754715160468961617130⟩,
   ⟨37988513293257868380255157071981033174217721298, 37988513293257868380255157071981543040297862572⟩,
   ⟨17537471070713862229197702032270838093364108487168, 17537471070713862229197702032270842392155665305500⟩,
   ⟨-506509364859791891032199965582195120329794682396, -506509364859791891032199965582148669910270006682⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054254150350126212067829750185120397106012273454, 1054254150350126212067829750185120399401963680172⟩,
   ⟨3294545910321898401618734651866361123187195723, 3294545910321898401618734651866368032794537117⟩,
   ⟨1520971564392024089635142162961223408132170523548, 1520971564392024089635142162961223456095564401010⟩,
   ⟨8750876320509022144394454813177021234236487863, 8750876320509022144394454813177347273892182507⟩,
   ⟨4039961493069384065428181694860985108851708761504, 4039961493069384065428181694860988195568001218714⟩,
   ⟨25164090761833153103141640192318286404681229711, 25164090761833153103141640192352131432645557112⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1582874106005253552182668287825732381076995498, 1582874106005253552182668287825732940102058370⟩,
   ⟨730754809752288658229699187849634706300846309520, 730754809752288658229699187849634711696814982736⟩,
   ⟨3685066754346412992038222194108075586151362022, 3685066754346412992038222194108096000046363559⟩,
   ⟨1701260920371461565910516974290858087935477244579, 1701260920371461565910516974290858274976534323807⟩,
   ⟨9982115105392106766080118206580306588497075147, 9982115105392106766080118206581915433780820703⟩,
   ⟨4608383687935088880327605595184424261194064675217, 4608383687935088880327605595184443233875157634233⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2194314594073770098989448753203826882493168599, 2194314594073770098989448753203827652697958922⟩,
   ⟨1013020700358302165342900802888379017413674766490, 1013020700358302165342900802888379022694974828185⟩,
   ⟨-13885727018102653334376845327983519547518402944, -13885727018102653334376845327983491319744855843⟩,
   ⟨-6410366935789137274551494616496881113170328022826, -6410366935789137274551494616496880887258090256258⟩,
   ⟨193392605110009373135007410999183193856299399699, 193392605110009373135007410999185192209017099952⟩,
   ⟨89278495260979482352866611176652950285063717661811, 89278495260979482352866611176652972286439113241257⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013034414831552215148431308477400936130131606571, 1013034414831552215148431308477400941387553496857⟩,
   ⟨-1222915659653970111805147410883544925551079912, -1222915659653970111805147410883521754998130498⟩,
   ⟨-564579817222460802780049252914407789486673253148, -564579817222460802780049252914407590539541363849⟩,
   ⟨-9210871494545973985148732155485848853074065274, -9210871494545973985148732155483413533765779155⟩,
   ⟨-4252014073217248706794369440571406334356954699987, -4252014073217248706794369440571366324632667587684⟩,
   ⟨403504417749724589869109577401842521256436360047, 403504417749724589869109577402645120029010909909⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108503921138832087221542866146931801441332748404, 2108503921138832087221542866146931812383996204308⟩,
   ⟨2545345376081063551791249366023755705473925694, 2545345376081063551791249366023803958489758252⟩,
   ⟨1175108136965699594425487423621253790314575833728, 1175108136965699594425487423621254216828049014557⟩,
   ⟨27682657727924554397272142082346206002035634183, 27682657727924554397272142082351439409957429862⟩,
   ⟨12779695707570134853916346646975525181607285076054, 12779695707570134853916346646975611433985396271938⟩,
   ⟨-448164020610940215259094152617850797759943993649, -448164020610940215259094152616119271862615972087⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3165730921975805690978045145457355712637022203, 3165730921975805690978045145457356840238541423⟩,
   ⟨1461485673111963690177312200597413984363154981126, 1461485673111963690177312200597413999641023065839⟩,
   ⟨-14740029890937347422637524884909354349556046298, -14740029890937347422637524884909245351532449007⟩,
   ⟨-6804715266654565962741707107835144258042081836624, -6804715266654565962741707107835142975092268535879⟩,
   ⟨263300686256359760643399398650784557888083789933, 263300686256359760643399398650803097506523131948⟩,
   ⟨121548566697285950497288297728407845681091744362307, 121548566697285950497288297728408200921112547069025⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨6331473370622869194598116286542490383615030475, 6331473370622869194598116286542491511216680768⟩,
   ⟨2922987310442866608380997033313697004019087524102, 2922987310442866608380997033313697019296955608815⟩,
   ⟨-14740029890937347422637524884909354349556046298, -14740029890937347422637524884909245351532449007⟩,
   ⟨-6804715266654565962741707107835144258042081836624, -6804715266654565962741707107835142975092268535879⟩,
   ⟨263300686256359760643399398650784557888083789933, 263300686256359760643399398650803097506523131948⟩,
   ⟨121548566697285950497288297728407845681091744362307, 121548566697285950497288297728408200921112547069025⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨18268770466636286477546060408953536099085598152, 18268770466636286477546060408953539392312715425⟩,
   ⟨8433958594714585236907999009066037460820925715482, 8433958594714585236907999009066037523211349938141⟩,
   ⟨-42530736052420798547661488428319598329658777625, -42530736052420798547661488428319283735519972093⟩,
   ⟨-19634257939727925154719254135221921657522321070676, -19634257939727925154719254135221917913091055553621⟩,
   ⟨759725188649422140700959169840259974003068517609, 759725188649422140700959169840313469683388740065⟩,
   ⟨350715028802671700510115491769755742342934181601309, 350715028802671700510115491769756768110273170091293⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1582874106005253552182668287825732381076995498, 1582874106005253552182668287825732940102058370⟩,
   ⟨126630850619743249020233341174841845897315017202, 126630850619743249020233341174841847769125195478⟩,
   ⟨221314524607007466789834433436025195760076745, 221314524607007466789834433436026633823627416⟩,
   ⟨17705596808118317863179685074883424752435764010, 17705596808118317863179685074883428338708470004⟩,
   ⟨104362266605305867120722042765871393188335998, 104362266605305867120722042765878145430604468⟩,
   ⟨8349290430043719010106249004370552396340747351, 8349290430043719010106249004370574575818246534⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0005StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0005GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0006GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0006GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0006PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨3165742448647063503620071141085134670978008272, 3165742448647063503620071141085134670978139345⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1455183847209450510423929547351191475581853796619, 1455183847209450510423929547351191477780877052172⟩,
   ⟨-2910367694418901020847859094702382955561754104344, -2910367694418901020847859094702382951163707593238⟩,
   ⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2916685484540353428627614380067474495237786339595, 2916685484540353428627614380067474497436809595148⟩,
   ⟨-2910367694418901020847859094702382955561754104344, -2910367694418901020847859094702382951163707593238⟩,
   ⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1455183847209450510423929547351191477780877052172, -1455183847209450510423929547351191475581853796619⟩,
   ⟨2910367694418901020847859094702382951163707593238, 2910367694418901020847859094702382955561754104344⟩,
   ⟨-5820735388837802041695718189404765911123508208688, -5820735388837802041695718189404765902327415186476⟩,
   ⟨11641470777675604083391436378809531804654830372952, 11641470777675604083391436378809531822247016417376⟩,
   ⟨-23282941555351208166782872757619063644494032834752, -23282941555351208166782872757619063609309660745904⟩,
   ⟨46565883110702416333565745515238127218619321491808, 46565883110702416333565745515238127288988065669504⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨6317790121452407779755285365091541875055490804, 6317790121452407779755285365091544074078746357⟩,
   ⟨2910367694418901020847859094702382951163707593238, 2910367694418901020847859094702382955561754104344⟩,
   ⟨-5820735388837802041695718189404765911123508208688, -5820735388837802041695718189404765902327415186476⟩,
   ⟨11641470777675604083391436378809531804654830372952, 11641470777675604083391436378809531822247016417376⟩,
   ⟨-23282941555351208166782872757619063644494032834752, -23282941555351208166782872757619063609309660745904⟩,
   ⟨46565883110702416333565745515238127218619321491808, 46565883110702416333565745515238127288988065669504⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732333687414200146751666367797233241977277884198, 732333687414200146751666367797233242529417913689⟩,
   ⟨730747390036414353255079013483189758276273844180, 730747390036414353255079013483189760482441997127⟩,
   ⟨-3165722644090125483777940309445342039332241981, -3165722644090125483777940309445329920939629788⟩,
   ⟨-1461474208395127321413702826276473449598156002578, -1461474208395127321413702826276473361580685614669⟩,
   ⟨25325602912670299197971919818208161714705809545, 25325602912670299197971919818208961619232190312⟩,
   ⟨11691546808959017892422700282393992692624128902965, 11691546808959017892422700282394001418557117274483⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨3165737497497375299647902878183464298623225420, 3165737497497375299647902878183465402903284402⟩,
   ⟨1461494780072828706510158026966379516552547688362, 1461494780072828706510158026966379520964883994253⟩,
   ⟨-6331445288180250967555880618890681884414796087, -6331445288180250967555880618890662036128947458⟩,
   ⟨-2922948416790254642827405652552946875064297735735, -2922948416790254642827405652552946747293385498721⟩,
   ⟨50651205825340598395943839636416551441468213567, 50651205825340598395943839636417695226407785898⟩,
   ⟨23383093617918035784845400564787987663279178948066, 23383093617918035784845400564788000559083313407547⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩,
   ⟨93131766221404832667131491030476254437238642983616, 93131766221404832667131491030476254577976131339008⟩,
   ⟨-186263532442809665334262982060952509155952262678016, -186263532442809665334262982060952508874477285967232⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5820762699427813843697902082924574923217751631647, 5820762699427813843697902082924574931994832745770⟩,
   ⟨-11616308859549841660281150811428401738232092602488, -11616308859549841660281150811428401711919861168208⟩,
   ⟨34823764660523762557733166866904075043024614299881, 34823764660523762557733166866904075130681353992572⟩,
   ⟨-116012117086743842064149794709997236878231383135534, -116012117086743842064149794709997236562788796453626⟩,
   ⟨417482585236272951923033433324750819032535864322699, 417482585236272951923033433324750820223937466872632⟩,
   ⟨-1576798574723686975025002242268527026317773736151508, -1576798574723686975025002242268527021692904814307188⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨366959992395992970124126861055638362287000932616, 366959992395992970124126861055638362840336944617⟩,
   ⟨732330251358459415996967983637912425435746279368, 732330251358459415996967983637912429303105497825⟩,
   ⟨727571381553473535223073472828791347508894545099, 727571381553473535223073472828791386120254391772⟩,
   ⟨-1474137009851462471012688786185577941945391040820, -1474137009851462471012688786185577430900419575306⟩,
   ⟨-5820447801566838647013378221378794192984473556311, -5820447801566838647013378221378785739272211600128⟩,
   ⟨11906812383968676669790001359607885927118736094112, 11906812383968676669790001359608053755884645988574⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461494780072828706510158026966379516552547688360, 1461494780072828706510158026966379520964883994254⟩,
   ⟨-6331445288180250967555880618890686277667104258, -6331445288180250967555880618890657642876639283⟩,
   ⟨-2922948416790254642827405652552946938702106168077, -2922948416790254642827405652552946683655577066307⟩,
   ⟨50651205825340598395943839636415490246033617976, 50651205825340598395943839636418756421842385110⟩,
   ⟨23383093617918035784845400564787966832326146466299, 23383093617918035784845400564788021390036345588828⟩,
   ⟨-861062300038635109469204308856441978125717241897, -861062300038635109469204308855340309162801957695⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1009873425488092576137085252579843090075366491834, 1009873425488092576137085252579843092274389747387⟩,
   ⟨-1458335899833405542904036929838099556456815786506, -1458335899833405542904036929838099553153522789625⟩,
   ⟨1461494780072828706510158026966379512159285062592, 1461494780072828706510158026966379525358146620025⟩,
   ⟨-6331445288180250967555880618890703822179377604, -6331445288180250967555880618890640098364365948⟩,
   ⟨-2922948416790254642827405652552947026206259094056, -2922948416790254642827405652552946596151424140362⟩,
   ⟨50651205825340598395943839636415186560138489559, 50651205825340598395943839636419060107737509656⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013039167936739639640705323720928224746344500106, 1013039167936739639640705323720928226945367886732⟩,
   ⟨3165737497497375299647902878183463199116756470, 3165737497497375299647902878183466502409753351⟩,
   ⟨1461494780072828706510158026966379512159285062592, 1461494780072828706510158026966379525358146620025⟩,
   ⟨-6331445288180250967555880618890703822179377604, -6331445288180250967555880618890640098364365948⟩,
   ⟨-2922948416790254642827405652552947026206259094056, -2922948416790254642827405652552946596151424140362⟩,
   ⟨50651205825340598395943839636415186560138489559, 50651205825340598395943839636419060107737509656⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨6331484897294127007240142282170269341956016544, 6331484897294127007240142282170269341956278690⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨6304115107403708153800815813967588634781314355, 6304115107403708153800815813967588644308135022⟩,
   ⟨2897759464204093604540257463074447773875091323195, 2897759464204093604540257463074447778292191475634⟩,
   ⟨-11616254317245989250776233115553661467707891159956, -11616254317245989250776233115553661450077597832867⟩,
   ⟨34873979412167582584943902609916854704810026038687, 34873979412167582584943902609916854757662798737288⟩,
   ⟨-93030900379686373336670677977452773159819630309328, -93030900379686373336670677977452773018929712823278⟩,
   ⟨232627683870075163006907101470143673256478747138365, 232627683870075163006907101470143673608627326288159⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3158885179848238287049399703192386431344052956, 3158885179848238287049399703192386438499409984⟩,
   ⟨1455170172238188959646078245700564742489903387797, 1455170172238188959646078245700564745812260169092⟩,
   ⟨-2922975845672407363214785548343737132033200427890, -2922975845672407363214785548343737105592627428590⟩,
   ⟨25325701934809185157683459154881220409288238253, 25325701934809185157683459154881411618513297234⟩,
   ⟨11691683952147185757426256668688366072888313337640, 11691683952147185757426256668688367792229256793112⟩,
   ⟨-303905888255236543912043822427512746725035830757, -303905888255236543912043822427493395062872512997⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013032310667940814424134652283035476506710544790, 1013032310667940814424134652283035478712889157371⟩,
   ⟨-3165727595216583257958684137534813966912398709, -3165727595216583257958684137534807341262620533⟩,
   ⟨-1461481065599578656704627521377357619873915365298, -1461481065599578656704627521377357580234480808565⟩,
   ⟨18994256646628934190127578535990516587108860649, 18994256646628934190127578535990771520148931286⟩,
   ⟨8768735535356931114598851016135419046682054243584, 8768735535356931114598851016135421196077832652750⟩,
   ⟨-253254682429895945516099982791097560164897341198, -253254682429895945516099982791074334955135003341⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2194322020783202608922500783837593197402534350, 2194322020783202608922500783837593967594416160⟩,
   ⟨1013030986210558559380113357906848181938121234761, 1013030986210558559380113357906848187195532642770⟩,
   ⟨-4388623450371691380801997168610179643736171572, -4388623450371691380801997168610165876426296590⟩,
   ⟨-2026033454020320912807951347800027652150370099736, -2026033454020320912807951347800027559188358554922⟩,
   ⟨35108740509796313435887247342337644600821790462, 35108740509796313435887247342338437488339286029⟩,
   ⟨16207925414029137566421896378130607525075014048345, 16207925414029137566421896378130616498948259801580⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026064621335881628848269304566070953013421089580, 2026064621335881628848269304566070957425778314742⟩,
   ⟨-6331455190433166515917368275069627933824797418, -6331455190433166515917368275069614682525241066⟩,
   ⟨-2922962131199157313409255042754715239747830730596, -2922962131199157313409255042754715160468961617130⟩,
   ⟨37988513293257868380255157071981033174217721298, 37988513293257868380255157071981543040297862572⟩,
   ⟨17537471070713862229197702032270838093364108487168, 17537471070713862229197702032270842392155665305500⟩,
   ⟨-506509364859791891032199965582195120329794682396, -506509364859791891032199965582148669910270006682⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054254150350126212067829750185120397106012273454, 1054254150350126212067829750185120399401963680172⟩,
   ⟨3294545910321898401618734651866361123187195723, 3294545910321898401618734651866368032794537117⟩,
   ⟨1520971564392024089635142162961223408132170523548, 1520971564392024089635142162961223456095564401010⟩,
   ⟨8750876320509022144394454813177021234236487863, 8750876320509022144394454813177347273892182507⟩,
   ⟨4039961493069384065428181694860985108851708761504, 4039961493069384065428181694860988195568001218714⟩,
   ⟨25164090761833153103141640192318286404681229711, 25164090761833153103141640192352131432645557112⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1582874106005253552182668287825732381076995498, 1582874106005253552182668287825732940102058370⟩,
   ⟨730754809752288658229699187849634706300846309520, 730754809752288658229699187849634711696814982736⟩,
   ⟨3685066754346412992038222194108075586151362022, 3685066754346412992038222194108096000046363559⟩,
   ⟨1701260920371461565910516974290858087935477244579, 1701260920371461565910516974290858274976534323807⟩,
   ⟨9982115105392106766080118206580306588497075147, 9982115105392106766080118206581915433780820703⟩,
   ⟨4608383687935088880327605595184424261194064675217, 4608383687935088880327605595184443233875157634233⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2194314594073770098989448753203826882493168599, 2194314594073770098989448753203827652697958922⟩,
   ⟨1013020700358302165342900802888379017413674766490, 1013020700358302165342900802888379022694974828185⟩,
   ⟨-13885727018102653334376845327983519547518402944, -13885727018102653334376845327983491319744855843⟩,
   ⟨-6410366935789137274551494616496881113170328022826, -6410366935789137274551494616496880887258090256258⟩,
   ⟨193392605110009373135007410999183193856299399699, 193392605110009373135007410999185192209017099952⟩,
   ⟨89278495260979482352866611176652950285063717661811, 89278495260979482352866611176652972286439113241257⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013034414831552215148431308477400936130131606571, 1013034414831552215148431308477400941387553496857⟩,
   ⟨-1222915659653970111805147410883544925551079912, -1222915659653970111805147410883521754998130498⟩,
   ⟨-564579817222460802780049252914407789486673253148, -564579817222460802780049252914407590539541363849⟩,
   ⟨-9210871494545973985148732155485848853074065274, -9210871494545973985148732155483413533765779155⟩,
   ⟨-4252014073217248706794369440571406334356954699987, -4252014073217248706794369440571366324632667587684⟩,
   ⟨403504417749724589869109577401842521256436360047, 403504417749724589869109577402645120029010909909⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108503921138832087221542866146931801441332748404, 2108503921138832087221542866146931812383996204308⟩,
   ⟨2545345376081063551791249366023755705473925694, 2545345376081063551791249366023803958489758252⟩,
   ⟨1175108136965699594425487423621253790314575833728, 1175108136965699594425487423621254216828049014557⟩,
   ⟨27682657727924554397272142082346206002035634183, 27682657727924554397272142082351439409957429862⟩,
   ⟨12779695707570134853916346646975525181607285076054, 12779695707570134853916346646975611433985396271938⟩,
   ⟨-448164020610940215259094152617850797759943993649, -448164020610940215259094152616119271862615972087⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3165730921975805690978045145457355712637022203, 3165730921975805690978045145457356840238541423⟩,
   ⟨1461485673111963690177312200597413984363154981126, 1461485673111963690177312200597413999641023065839⟩,
   ⟨-14740029890937347422637524884909354349556046298, -14740029890937347422637524884909245351532449007⟩,
   ⟨-6804715266654565962741707107835144258042081836624, -6804715266654565962741707107835142975092268535879⟩,
   ⟨263300686256359760643399398650784557888083789933, 263300686256359760643399398650803097506523131948⟩,
   ⟨121548566697285950497288297728407845681091744362307, 121548566697285950497288297728408200921112547069025⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨6331473370622869194598116286542490383615030475, 6331473370622869194598116286542491511216680768⟩,
   ⟨2922987310442866608380997033313697004019087524102, 2922987310442866608380997033313697019296955608815⟩,
   ⟨-14740029890937347422637524884909354349556046298, -14740029890937347422637524884909245351532449007⟩,
   ⟨-6804715266654565962741707107835144258042081836624, -6804715266654565962741707107835142975092268535879⟩,
   ⟨263300686256359760643399398650784557888083789933, 263300686256359760643399398650803097506523131948⟩,
   ⟨121548566697285950497288297728407845681091744362307, 121548566697285950497288297728408200921112547069025⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨18268770466636286477546060408953536099085598152, 18268770466636286477546060408953539392312715425⟩,
   ⟨8433958594714585236907999009066037460820925715482, 8433958594714585236907999009066037523211349938141⟩,
   ⟨-42530736052420798547661488428319598329658777625, -42530736052420798547661488428319283735519972093⟩,
   ⟨-19634257939727925154719254135221921657522321070676, -19634257939727925154719254135221917913091055553621⟩,
   ⟨759725188649422140700959169840259974003068517609, 759725188649422140700959169840313469683388740065⟩,
   ⟨350715028802671700510115491769755742342934181601309, 350715028802671700510115491769756768110273170091293⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1582874106005253552182668287825732381076995498, 1582874106005253552182668287825732940102058370⟩,
   ⟨126630850619743249020233341174841845897315017202, 126630850619743249020233341174841847769125195478⟩,
   ⟨221314524607007466789834433436025195760076745, 221314524607007466789834433436026633823627416⟩,
   ⟨17705596808118317863179685074883424752435764010, 17705596808118317863179685074883428338708470004⟩,
   ⟨104362266605305867120722042765871393188335998, 104362266605305867120722042765878145430604468⟩,
   ⟨8349290430043719010106249004370552396340747351, 8349290430043719010106249004370574575818246534⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0006StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0006GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0007GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0007GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0007PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨4432047174048269527644776165804031130864610368, 4432047174048269527644776165804031130864741441⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1452664369350591901250217311774540048662792202314, 1452664369350591901250217311774540050861815457867⟩,
   ⟨-2905328738701183802500434623549080101723630915734, -2905328738701183802500434623549080097325584404628⟩,
   ⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2914166006681494819453902144490823068318724745290, 2914166006681494819453902144490823070517748000843⟩,
   ⟨-2905328738701183802500434623549080101723630915734, -2905328738701183802500434623549080097325584404628⟩,
   ⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1452664369350591901250217311774540050861815457867, -1452664369350591901250217311774540048662792202314⟩,
   ⟨2905328738701183802500434623549080097325584404628, 2905328738701183802500434623549080101723630915734⟩,
   ⟨-5810657477402367605000869247098160203447261831468, -5810657477402367605000869247098160194651168809256⟩,
   ⟨11621314954804735210001738494196320389302337618512, 11621314954804735210001738494196320406894523662936⟩,
   ⟨-23242629909609470420003476988392640813789047325872, -23242629909609470420003476988392640778604675237024⟩,
   ⟨46485259819218940840006953976785281557209350474048, 46485259819218940840006953976785281627578094651744⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨8837267980311016953467520941742968794117085109, 8837267980311016953467520941742970993140340662⟩,
   ⟨2905328738701183802500434623549080097325584404628, 2905328738701183802500434623549080101723630915734⟩,
   ⟨-5810657477402367605000869247098160203447261831468, -5810657477402367605000869247098160194651168809256⟩,
   ⟨11621314954804735210001738494196320389302337618512, 11621314954804735210001738494196320406894523662936⟩,
   ⟨-23242629909609470420003476988392640813789047325872, -23242629909609470420003476988392640778604675237024⟩,
   ⟨46485259819218940840006953976785281557209350474048, 46485259819218940840006953976785281627578094651744⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732966835459474844068944539400417960471577297066, 732966835459474844068944539400417961024672458094⟩,
   ⟨730744098549228583015715606743482241962158623375, 730744098549228583015715606743482244171184722726⟩,
   ⟨-4431992830267162163059527575029509575009018245, -4431992830267162163059527575029497447139494592⟩,
   ⟨-1461447876771916308742275629481501399426066539811, -1461447876771916308742275629481501311386326796832⟩,
   ⟨35455453553279794689427642435122216197774916317, 35455453553279794689427642435123015882717733672⟩,
   ⟨11691099177672699968810214078521691172883847834939, 11691099177672699968810214078521699891827607409534⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨4432033588046769934204246084552901287222051157, 4432033588046769934204246084552902393412373211⟩,
   ⟨1461488197098457166031431213486964483924317246753, 1461488197098457166031431213486964488342369445448⟩,
   ⟨-8863985660534324326119055150059016957683525184, -8863985660534324326119055150058997086613500495⟩,
   ⟨-2922895753543832617484551258963002774743061309587, -2922895753543832617484551258963002646881725363642⟩,
   ⟨70910907106559589378855284870244660132811488205, 70910907106559589378855284870245804028173810870⟩,
   ⟨23382198355345399937620428157043384620218281456178, 23382198355345399937620428157043397509204629044174⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩,
   ⟨92970519638437881680013907953570563114418700948096, 92970519638437881680013907953570563255156189303488⟩,
   ⟨-185941039276875763360027815907141126510312378606976, -185941039276875763360027815907141126228837401896192⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5810710913747124944549651419447906622553342564299, 5810710913747124944549651419447906631322841900528⟩,
   ⟨-11586179628262520500382997099828334243220375598738, -11586179628262520500382997099828334216938471276036⟩,
   ⟨34723403558245346791530249905117016478451547485637, 34723403558245346791530249905117016565986978732015⟩,
   ⟨-115650984323371916746117522632075425450158867602180, -115650984323371916746117522632075425135201514705530⟩,
   ⟨416118677474268726144463136551516418983596708348075, 416118677474268726144463136551516420173057375756968⟩,
   ⟨-1571504190258637022897838638252495117437073313724376, -1571504190258637022897838638252495112819968132444212⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨367594786184860552561086736028676838937402824350, 367594786184860552561086736028676839492175257759⟩,
   ⟨732960094964362164097245370530996992884711181181, 732960094964362164097245370530996996759706421332⟩,
   ⟨726291945555690992208078287165721154860697372096, 726291945555690992208078287165721193523350783326⟩,
   ⟨-1479175603548556206086989450699062919121756008962, -1479175603548556206086989450699062407730883653933⟩,
   ⟨-5810094135283070189715679396825729377097792480795, -5810094135283070189715679396825720923177442460572⟩,
   ⟨11992464908421183182740211608502358951428614031149, 11992464908421183182740211608502526674941518443917⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461488197098457166031431213486964483924317246751, 1461488197098457166031431213486964488342369445447⟩,
   ⟨-8863985660534324326119055150059021349000847022, -8863985660534324326119055150058992695296178683⟩,
   ⟨-2922895753543832617484551258963002838327047168981, -2922895753543832617484551258963002583297739504344⟩,
   ⟨70910907106559589378855284870243600194070585429, 70910907106559589378855284870246863966914708940⟩,
   ⟨23382198355345399937620428157043363823768807736807, 23382198355345399937620428157043418305654102932555⟩,
   ⟨-1205462922993932855719990119923538837765319099007, -1205462922993932855719990119922439408869411527636⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1008610412272733567070593870872814919869682069664, 1008610412272733567070593870872814922068705325217⟩,
   ⟨-1457069603742856148269480586631730119468212008290, -1457069603742856148269480586631730116163018653294⟩,
   ⟨1461488197098457166031431213486964479532979702513, 1461488197098457166031431213486964492733706989687⟩,
   ⟨-8863985660534324326119055150059038874420783811, -8863985660534324326119055150058975169876241873⟩,
   ⟨-2922895753543832617484551258963002925648768510430, -2922895753543832617484551258963002495976018162741⟩,
   ⟨70910907106559589378855284870243298171103995214, 70910907106559589378855284870247165989881302958⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013042459446781836598238647038618951000546680032, 1013042459446781836598238647038618953199570066658⟩,
   ⟨4432033588046769934204246084552900187720534686, 4432033588046769934204246084552903492913889682⟩,
   ⟨1461488197098457166031431213486964479532979702513, 1461488197098457166031431213486964492733706989687⟩,
   ⟨-8863985660534324326119055150059038874420783811, -8863985660534324326119055150058975169876241873⟩,
   ⟨-2922895753543832617484551258963002925648768510430, -2922895753543832617484551258963002495976018162741⟩,
   ⟨70910907106559589378855284870243298171103995214, 70910907106559589378855284870247165989881302958⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨8864094348096539055289552331608062261729220736, 8864094348096539055289552331608062261729482882⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨8810495792230430583996800065075990662720253411, 8810495792230430583996800065075990676057720797⟩,
   ⟨2887707747116722941332441023418928115973468963034, 2887707747116722941332441023418928120398190408911⟩,
   ⟨-11586072971635813487665751293936016444243642649289, -11586072971635813487665751293936016426598106735324⟩,
   ⟨34793460898076362185333241082068353242498551089161, 34793460898076362185333241082068353295381808961514⟩,
   ⟨-92829551705762194790669959152529347404552665248900, -92829551705762194790669959152529347263601777415347⟩,
   ⟨232144363230743330421346872281843976084412905304743, 232144363230743330421346872281843976436683425149544⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨4418606900402690112352105789787325213058437751, 4418606900402690112352105789787325223081665559⟩,
   ⟨1452637597326712425831212391237869855436739162058, 1452637597326712425831212391237869858768627422544⟩,
   ⟨-2922949513896821530479419821052529082063644322445, -2922949513896821530479419821052529055602211839667⟩,
   ⟨35455725268712037531765014203345594015342870300, 35455725268712037531765014203345785181684020631⟩,
   ⟨11691367974740941064868663038304167230909607283494, 11691367974740941064868663038304168948369765436401⟩,
   ⟨-425461747332507530080414671061717681725015800271, -425461747332507530080414671061698365134348485197⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013029019173136257182945976662602245082740507415, 1013029019173136257182945976662602247291786990776⟩,
   ⟨-4432006416143722438268195393860264031472846232, -4432006416143722438268195393860257394391230750⟩,
   ⟨-1461461316798364364447988607565564602530664619932, -1461461316798364364447988607565564562868504849980⟩,
   ⟨26591739608177713205645959053286555140922086489, 26591739608177713205645959053286810011807778758⟩,
   ⟨8768472221197108447384111779341164305260838773064, 8768472221197108447384111779341166452393747273660⟩,
   ⟨-354550840225947940701559386191474383553911805057, -354550840225947940701559386191451199144467182239⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3072051585701596706808872791108439333462739790, 3072051585701596706808872791108440106884025656⟩,
   ⟨1013026423240433227719406659210676427881362027508, 1013026423240433227719406659210676433142725485540⟩,
   ⟨-6144046669123151393212624303142428212549485031, -6144046669123151393212624303142414425636279418⟩,
   ⟨-2025996950639544352313850594809509851933875240103, -2025996950639544352313850594809509758909265995234⟩,
   ⟨49151695331859968700750605744156539127354371408, 49151695331859968700750605744157332121894495477⟩,
   ⟨16207304865301054185672751681403318838756218222757, 16207304865301054185672751681403327807902387186960⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026058038346272514365891953325204490165481014830, 2026058038346272514365891953325204494583573981552⟩,
   ⟨-8864012832287444876536390787720528062945692464, -8864012832287444876536390787720514788782461500⟩,
   ⟨-2922922633596728728895977215131129205061329239864, -2922922633596728728895977215131129125737009699960⟩,
   ⟨53183479216355426411291918106573110281844172978, 53183479216355426411291918106573620023615557516⟩,
   ⟨17536944442394216894768223558682328610521677546128, 17536944442394216894768223558682332904787494547320⟩,
   ⟨-709101680451895881403118772382948767107823610114, -709101680451895881403118772382902398288934364478⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054257575792036447495006725271995438108165491024, 1054257575792036447495006725271995440407116405838⟩,
   ⟨4612381532754356182049742886291375590478682018, 4612381532754356182049742886291382517794061799⟩,
   ⟨1520980662951213887539816428495391202698847008625, 1520980662951213887539816428495391250729560465588⟩,
   ⟨12251274707922461985046496241121292771063839230, 12251274707922461985046496241121619271169823467⟩,
   ⟨4039987656965937276141588236698124812490751651809, 4039987656965937276141588236698127901424155699901⟩,
   ⟨35229881169160705361391263356189127259187129407, 35229881169160705361391263356222983923705074203⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨2216031494405062752508497619575344887591657153, 2216031494405062752508497619575345450333240672⟩,
   ⟨730758641230949245924073005866500360178179100662, 730758641230949245924073005866500365583974407022⟩,
   ⟨5159112963951755155733510886673696771294920908, 5159112963951755155733510886673717268457096354⟩,
   ⟨1701271299090202638490222947537057671540755860439, 1701271299090202638490222947537057859044456654650⟩,
   ⟨13975021569952707808520703419710272363178803552, 13975021569952707808520703419711885403980784883⟩,
   ⟨4608419299961120060495352122370001824709232543618, 4608419299961120060495352122370020831837225637959⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3072031206780558049127021368370408476218695460, 3072031206780558049127021368370409249665290598⟩,
   ⟨1013006263025663507566285128056668557845118515545, 1013006263025663507566285128056668563139966404432⟩,
   ⟨-19439848544091577363064335565327144283006266190, -19439848544091577363064335565327115968850862486⟩,
   ⟨-6410165861538449246924091535764809883486675270253, -6410165861538449246924091535764809657108865540066⟩,
   ⟨270745114576272462809589920379253191653171583895, 270745114576272462809589920379255192898699650808⟩,
   ⟨89273543274863423554384306293082501043088598184224, 89273543274863423554384306293082523060830605944772⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013033143325756309149727733978068461295609119232, 1013033143325756309149727733978068466556993023032⟩,
   ⟨-1712094596448188483537431662099466168344241519, -1712094596448188483537431662099442975080047615⟩,
   ⟨-564589393885173417024531015386647201785069949337, -564589393885173417024531015386647002780671487365⟩,
   ⟨-12894818543115888513114180941964584232004549749, -12894818543115888513114180941962149753517911390⟩,
   ⟨-4251594544358857111163726330284692234218123645183, -4251594544358857111163726330284652265279650350850⟩,
   ⟨564888796082169251791165846680904505391179251353, 564888796082169251791165846681705769680203527223⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108506567621796718558678379524329774465166048588, 2108506567621796718558678379524329785416103428112⟩,
   ⟨3563518849096486418568061931465055220460039351, 3563518849096486418568061931465103531463762478⟩,
   ⟨1175136919282828557301909706713512770389759583068, 1175136919282828557301909706713513197126474808429⟩,
   ⟨38755317528568187924353410762939106746247959560, 38755317528568187924353410762944339913358403268⟩,
   ⟨12779229747488392007337929737251823165483434960211, 12779229747488392007337929737251909356071675209382⟩,
   ⟨-627405053349202334927841138810676930461046576513, -627405053349202334927841138808947735582306231168⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨4432015544823747344792586635355455626083042929, 4432015544823747344792586635355456764952001001⟩,
   ⟨1461470347562211001295325898301966062640113123257, 1461470347562211001295325898301966077972808092558⟩,
   ⟨-20635801182202413106903140272200161142480304420, -20635801182202413106903140272200051631992921925⟩,
   ⟨-6804441508924516936735345023571718818435998372264, -6804441508924516936735345023571717530534307112688⟩,
   ⟨368611063248632116416029443291967759925022186370, 368611063248632116416029443291986367074043331088⟩,
   ⟨121538138339702979192258419718343542677269055509978, 121538138339702979192258419718343898992496337694387⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨8864062718872016872437362801159486756947653297, 8864062718872016872437362801159487895816742442⟩,
   ⟨2922971984893113919499010731018249082296045666233, 2922971984893113919499010731018249097628740635534⟩,
   ⟨-20635801182202413106903140272200161142480304420, -20635801182202413106903140272200051631992921925⟩,
   ⟨-6804441508924516936735345023571718818435998372264, -6804441508924516936735345023571717530534307112688⟩,
   ⟨368611063248632116416029443291967759925022186370, 368611063248632116416029443291986367074043331088⟩,
   ⟨121538138339702979192258419718343542677269055509978, 121538138339702979192258419718343898992496337694387⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨25576278653290801068564484572534951173178482847, 25576278653290801068564484572534954514779156158⟩,
   ⟨8433914374525331034248733813007775839547330741177, 8433914374525331034248733813007775902095855922917⟩,
   ⟨-59542336060668059595785538615968330763643121054, -59542336060668059595785538615968014653918865998⟩,
   ⟨-19633468041888831655957843959201495907483665007312, -19633468041888831655957843959201492148766014593632⟩,
   ⟨1063586705931219175828353935967259045607470201994, 1063586705931219175828353935967312736799461541812⟩,
   ⟨350684938923132561473077375896348019888618937927828, 350684938923132561473077375896349048758282721275202⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨2216031494405062752508497619575344887591657153, 2216031494405062752508497619575345450333240672⟩,
   ⟨126632178514718030923125166737428383839271906335, 126632178514718030923125166737428385715178394759⟩,
   ⟨309843987121568699484257837874234365890079494, 309843987121568699484257837874235813062452185⟩,
   ⟨17706222987281792287792134564265096069608050215, 17706222987281792287792134564265099670368624518⟩,
   ⟨146109769710439925921990774554117754074375165, 146109769710439925921990774554124544852966631⟩,
   ⟨8349735541304469347322506340359990025433997372, 8349735541304469347322506340360012316988034835⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0007StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0007GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0008GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0008GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0008PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨4432047174048269527644776165804031130864610368, 4432047174048269527644776165804031130864741441⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1452664369350591901250217311774540048662792202314, 1452664369350591901250217311774540050861815457867⟩,
   ⟨-2905328738701183802500434623549080101723630915734, -2905328738701183802500434623549080097325584404628⟩,
   ⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2914166006681494819453902144490823068318724745290, 2914166006681494819453902144490823070517748000843⟩,
   ⟨-2905328738701183802500434623549080101723630915734, -2905328738701183802500434623549080097325584404628⟩,
   ⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1452664369350591901250217311774540050861815457867, -1452664369350591901250217311774540048662792202314⟩,
   ⟨2905328738701183802500434623549080097325584404628, 2905328738701183802500434623549080101723630915734⟩,
   ⟨-5810657477402367605000869247098160203447261831468, -5810657477402367605000869247098160194651168809256⟩,
   ⟨11621314954804735210001738494196320389302337618512, 11621314954804735210001738494196320406894523662936⟩,
   ⟨-23242629909609470420003476988392640813789047325872, -23242629909609470420003476988392640778604675237024⟩,
   ⟨46485259819218940840006953976785281557209350474048, 46485259819218940840006953976785281627578094651744⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨8837267980311016953467520941742968794117085109, 8837267980311016953467520941742970993140340662⟩,
   ⟨2905328738701183802500434623549080097325584404628, 2905328738701183802500434623549080101723630915734⟩,
   ⟨-5810657477402367605000869247098160203447261831468, -5810657477402367605000869247098160194651168809256⟩,
   ⟨11621314954804735210001738494196320389302337618512, 11621314954804735210001738494196320406894523662936⟩,
   ⟨-23242629909609470420003476988392640813789047325872, -23242629909609470420003476988392640778604675237024⟩,
   ⟨46485259819218940840006953976785281557209350474048, 46485259819218940840006953976785281627578094651744⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732966835459474844068944539400417960471577297066, 732966835459474844068944539400417961024672458094⟩,
   ⟨730744098549228583015715606743482241962158623375, 730744098549228583015715606743482244171184722726⟩,
   ⟨-4431992830267162163059527575029509575009018245, -4431992830267162163059527575029497447139494592⟩,
   ⟨-1461447876771916308742275629481501399426066539811, -1461447876771916308742275629481501311386326796832⟩,
   ⟨35455453553279794689427642435122216197774916317, 35455453553279794689427642435123015882717733672⟩,
   ⟨11691099177672699968810214078521691172883847834939, 11691099177672699968810214078521699891827607409534⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨4432033588046769934204246084552901287222051157, 4432033588046769934204246084552902393412373211⟩,
   ⟨1461488197098457166031431213486964483924317246753, 1461488197098457166031431213486964488342369445448⟩,
   ⟨-8863985660534324326119055150059016957683525184, -8863985660534324326119055150058997086613500495⟩,
   ⟨-2922895753543832617484551258963002774743061309587, -2922895753543832617484551258963002646881725363642⟩,
   ⟨70910907106559589378855284870244660132811488205, 70910907106559589378855284870245804028173810870⟩,
   ⟨23382198355345399937620428157043384620218281456178, 23382198355345399937620428157043397509204629044174⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩,
   ⟨92970519638437881680013907953570563114418700948096, 92970519638437881680013907953570563255156189303488⟩,
   ⟨-185941039276875763360027815907141126510312378606976, -185941039276875763360027815907141126228837401896192⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5810710913747124944549651419447906622553342564299, 5810710913747124944549651419447906631322841900528⟩,
   ⟨-11586179628262520500382997099828334243220375598738, -11586179628262520500382997099828334216938471276036⟩,
   ⟨34723403558245346791530249905117016478451547485637, 34723403558245346791530249905117016565986978732015⟩,
   ⟨-115650984323371916746117522632075425450158867602180, -115650984323371916746117522632075425135201514705530⟩,
   ⟨416118677474268726144463136551516418983596708348075, 416118677474268726144463136551516420173057375756968⟩,
   ⟨-1571504190258637022897838638252495117437073313724376, -1571504190258637022897838638252495112819968132444212⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨367594786184860552561086736028676838937402824350, 367594786184860552561086736028676839492175257759⟩,
   ⟨732960094964362164097245370530996992884711181181, 732960094964362164097245370530996996759706421332⟩,
   ⟨726291945555690992208078287165721154860697372096, 726291945555690992208078287165721193523350783326⟩,
   ⟨-1479175603548556206086989450699062919121756008962, -1479175603548556206086989450699062407730883653933⟩,
   ⟨-5810094135283070189715679396825729377097792480795, -5810094135283070189715679396825720923177442460572⟩,
   ⟨11992464908421183182740211608502358951428614031149, 11992464908421183182740211608502526674941518443917⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461488197098457166031431213486964483924317246751, 1461488197098457166031431213486964488342369445447⟩,
   ⟨-8863985660534324326119055150059021349000847022, -8863985660534324326119055150058992695296178683⟩,
   ⟨-2922895753543832617484551258963002838327047168981, -2922895753543832617484551258963002583297739504344⟩,
   ⟨70910907106559589378855284870243600194070585429, 70910907106559589378855284870246863966914708940⟩,
   ⟨23382198355345399937620428157043363823768807736807, 23382198355345399937620428157043418305654102932555⟩,
   ⟨-1205462922993932855719990119923538837765319099007, -1205462922993932855719990119922439408869411527636⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1008610412272733567070593870872814919869682069664, 1008610412272733567070593870872814922068705325217⟩,
   ⟨-1457069603742856148269480586631730119468212008290, -1457069603742856148269480586631730116163018653294⟩,
   ⟨1461488197098457166031431213486964479532979702513, 1461488197098457166031431213486964492733706989687⟩,
   ⟨-8863985660534324326119055150059038874420783811, -8863985660534324326119055150058975169876241873⟩,
   ⟨-2922895753543832617484551258963002925648768510430, -2922895753543832617484551258963002495976018162741⟩,
   ⟨70910907106559589378855284870243298171103995214, 70910907106559589378855284870247165989881302958⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013042459446781836598238647038618951000546680032, 1013042459446781836598238647038618953199570066658⟩,
   ⟨4432033588046769934204246084552900187720534686, 4432033588046769934204246084552903492913889682⟩,
   ⟨1461488197098457166031431213486964479532979702513, 1461488197098457166031431213486964492733706989687⟩,
   ⟨-8863985660534324326119055150059038874420783811, -8863985660534324326119055150058975169876241873⟩,
   ⟨-2922895753543832617484551258963002925648768510430, -2922895753543832617484551258963002495976018162741⟩,
   ⟨70910907106559589378855284870243298171103995214, 70910907106559589378855284870247165989881302958⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨8864094348096539055289552331608062261729220736, 8864094348096539055289552331608062261729482882⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨8810495792230430583996800065075990662720253411, 8810495792230430583996800065075990676057720797⟩,
   ⟨2887707747116722941332441023418928115973468963034, 2887707747116722941332441023418928120398190408911⟩,
   ⟨-11586072971635813487665751293936016444243642649289, -11586072971635813487665751293936016426598106735324⟩,
   ⟨34793460898076362185333241082068353242498551089161, 34793460898076362185333241082068353295381808961514⟩,
   ⟨-92829551705762194790669959152529347404552665248900, -92829551705762194790669959152529347263601777415347⟩,
   ⟨232144363230743330421346872281843976084412905304743, 232144363230743330421346872281843976436683425149544⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨4418606900402690112352105789787325213058437751, 4418606900402690112352105789787325223081665559⟩,
   ⟨1452637597326712425831212391237869855436739162058, 1452637597326712425831212391237869858768627422544⟩,
   ⟨-2922949513896821530479419821052529082063644322445, -2922949513896821530479419821052529055602211839667⟩,
   ⟨35455725268712037531765014203345594015342870300, 35455725268712037531765014203345785181684020631⟩,
   ⟨11691367974740941064868663038304167230909607283494, 11691367974740941064868663038304168948369765436401⟩,
   ⟨-425461747332507530080414671061717681725015800271, -425461747332507530080414671061698365134348485197⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013029019173136257182945976662602245082740507415, 1013029019173136257182945976662602247291786990776⟩,
   ⟨-4432006416143722438268195393860264031472846232, -4432006416143722438268195393860257394391230750⟩,
   ⟨-1461461316798364364447988607565564602530664619932, -1461461316798364364447988607565564562868504849980⟩,
   ⟨26591739608177713205645959053286555140922086489, 26591739608177713205645959053286810011807778758⟩,
   ⟨8768472221197108447384111779341164305260838773064, 8768472221197108447384111779341166452393747273660⟩,
   ⟨-354550840225947940701559386191474383553911805057, -354550840225947940701559386191451199144467182239⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3072051585701596706808872791108439333462739790, 3072051585701596706808872791108440106884025656⟩,
   ⟨1013026423240433227719406659210676427881362027508, 1013026423240433227719406659210676433142725485540⟩,
   ⟨-6144046669123151393212624303142428212549485031, -6144046669123151393212624303142414425636279418⟩,
   ⟨-2025996950639544352313850594809509851933875240103, -2025996950639544352313850594809509758909265995234⟩,
   ⟨49151695331859968700750605744156539127354371408, 49151695331859968700750605744157332121894495477⟩,
   ⟨16207304865301054185672751681403318838756218222757, 16207304865301054185672751681403327807902387186960⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026058038346272514365891953325204490165481014830, 2026058038346272514365891953325204494583573981552⟩,
   ⟨-8864012832287444876536390787720528062945692464, -8864012832287444876536390787720514788782461500⟩,
   ⟨-2922922633596728728895977215131129205061329239864, -2922922633596728728895977215131129125737009699960⟩,
   ⟨53183479216355426411291918106573110281844172978, 53183479216355426411291918106573620023615557516⟩,
   ⟨17536944442394216894768223558682328610521677546128, 17536944442394216894768223558682332904787494547320⟩,
   ⟨-709101680451895881403118772382948767107823610114, -709101680451895881403118772382902398288934364478⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054257575792036447495006725271995438108165491024, 1054257575792036447495006725271995440407116405838⟩,
   ⟨4612381532754356182049742886291375590478682018, 4612381532754356182049742886291382517794061799⟩,
   ⟨1520980662951213887539816428495391202698847008625, 1520980662951213887539816428495391250729560465588⟩,
   ⟨12251274707922461985046496241121292771063839230, 12251274707922461985046496241121619271169823467⟩,
   ⟨4039987656965937276141588236698124812490751651809, 4039987656965937276141588236698127901424155699901⟩,
   ⟨35229881169160705361391263356189127259187129407, 35229881169160705361391263356222983923705074203⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨2216031494405062752508497619575344887591657153, 2216031494405062752508497619575345450333240672⟩,
   ⟨730758641230949245924073005866500360178179100662, 730758641230949245924073005866500365583974407022⟩,
   ⟨5159112963951755155733510886673696771294920908, 5159112963951755155733510886673717268457096354⟩,
   ⟨1701271299090202638490222947537057671540755860439, 1701271299090202638490222947537057859044456654650⟩,
   ⟨13975021569952707808520703419710272363178803552, 13975021569952707808520703419711885403980784883⟩,
   ⟨4608419299961120060495352122370001824709232543618, 4608419299961120060495352122370020831837225637959⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3072031206780558049127021368370408476218695460, 3072031206780558049127021368370409249665290598⟩,
   ⟨1013006263025663507566285128056668557845118515545, 1013006263025663507566285128056668563139966404432⟩,
   ⟨-19439848544091577363064335565327144283006266190, -19439848544091577363064335565327115968850862486⟩,
   ⟨-6410165861538449246924091535764809883486675270253, -6410165861538449246924091535764809657108865540066⟩,
   ⟨270745114576272462809589920379253191653171583895, 270745114576272462809589920379255192898699650808⟩,
   ⟨89273543274863423554384306293082501043088598184224, 89273543274863423554384306293082523060830605944772⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013033143325756309149727733978068461295609119232, 1013033143325756309149727733978068466556993023032⟩,
   ⟨-1712094596448188483537431662099466168344241519, -1712094596448188483537431662099442975080047615⟩,
   ⟨-564589393885173417024531015386647201785069949337, -564589393885173417024531015386647002780671487365⟩,
   ⟨-12894818543115888513114180941964584232004549749, -12894818543115888513114180941962149753517911390⟩,
   ⟨-4251594544358857111163726330284692234218123645183, -4251594544358857111163726330284652265279650350850⟩,
   ⟨564888796082169251791165846680904505391179251353, 564888796082169251791165846681705769680203527223⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108506567621796718558678379524329774465166048588, 2108506567621796718558678379524329785416103428112⟩,
   ⟨3563518849096486418568061931465055220460039351, 3563518849096486418568061931465103531463762478⟩,
   ⟨1175136919282828557301909706713512770389759583068, 1175136919282828557301909706713513197126474808429⟩,
   ⟨38755317528568187924353410762939106746247959560, 38755317528568187924353410762944339913358403268⟩,
   ⟨12779229747488392007337929737251823165483434960211, 12779229747488392007337929737251909356071675209382⟩,
   ⟨-627405053349202334927841138810676930461046576513, -627405053349202334927841138808947735582306231168⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨4432015544823747344792586635355455626083042929, 4432015544823747344792586635355456764952001001⟩,
   ⟨1461470347562211001295325898301966062640113123257, 1461470347562211001295325898301966077972808092558⟩,
   ⟨-20635801182202413106903140272200161142480304420, -20635801182202413106903140272200051631992921925⟩,
   ⟨-6804441508924516936735345023571718818435998372264, -6804441508924516936735345023571717530534307112688⟩,
   ⟨368611063248632116416029443291967759925022186370, 368611063248632116416029443291986367074043331088⟩,
   ⟨121538138339702979192258419718343542677269055509978, 121538138339702979192258419718343898992496337694387⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨8864062718872016872437362801159486756947653297, 8864062718872016872437362801159487895816742442⟩,
   ⟨2922971984893113919499010731018249082296045666233, 2922971984893113919499010731018249097628740635534⟩,
   ⟨-20635801182202413106903140272200161142480304420, -20635801182202413106903140272200051631992921925⟩,
   ⟨-6804441508924516936735345023571718818435998372264, -6804441508924516936735345023571717530534307112688⟩,
   ⟨368611063248632116416029443291967759925022186370, 368611063248632116416029443291986367074043331088⟩,
   ⟨121538138339702979192258419718343542677269055509978, 121538138339702979192258419718343898992496337694387⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨25576278653290801068564484572534951173178482847, 25576278653290801068564484572534954514779156158⟩,
   ⟨8433914374525331034248733813007775839547330741177, 8433914374525331034248733813007775902095855922917⟩,
   ⟨-59542336060668059595785538615968330763643121054, -59542336060668059595785538615968014653918865998⟩,
   ⟨-19633468041888831655957843959201495907483665007312, -19633468041888831655957843959201492148766014593632⟩,
   ⟨1063586705931219175828353935967259045607470201994, 1063586705931219175828353935967312736799461541812⟩,
   ⟨350684938923132561473077375896348019888618937927828, 350684938923132561473077375896349048758282721275202⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨2216031494405062752508497619575344887591657153, 2216031494405062752508497619575345450333240672⟩,
   ⟨126632178514718030923125166737428383839271906335, 126632178514718030923125166737428385715178394759⟩,
   ⟨309843987121568699484257837874234365890079494, 309843987121568699484257837874235813062452185⟩,
   ⟨17706222987281792287792134564265096069608050215, 17706222987281792287792134564265099670368624518⟩,
   ⟨146109769710439925921990774554117754074375165, 146109769710439925921990774554124544852966631⟩,
   ⟨8349735541304469347322506340359990025433997372, 8349735541304469347322506340360012316988034835⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0008StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0008GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0009GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0009GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0009PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨3165742448647063503620071141085134670978008272, 3165742448647063503620071141085134670978139345⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1455183847209450510423929547351191475581853796619, 1455183847209450510423929547351191477780877052172⟩,
   ⟨-2910367694418901020847859094702382955561754104344, -2910367694418901020847859094702382951163707593238⟩,
   ⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2916685484540353428627614380067474495237786339595, 2916685484540353428627614380067474497436809595148⟩,
   ⟨-2910367694418901020847859094702382955561754104344, -2910367694418901020847859094702382951163707593238⟩,
   ⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1455183847209450510423929547351191477780877052172, -1455183847209450510423929547351191475581853796619⟩,
   ⟨2910367694418901020847859094702382951163707593238, 2910367694418901020847859094702382955561754104344⟩,
   ⟨-5820735388837802041695718189404765911123508208688, -5820735388837802041695718189404765902327415186476⟩,
   ⟨11641470777675604083391436378809531804654830372952, 11641470777675604083391436378809531822247016417376⟩,
   ⟨-23282941555351208166782872757619063644494032834752, -23282941555351208166782872757619063609309660745904⟩,
   ⟨46565883110702416333565745515238127218619321491808, 46565883110702416333565745515238127288988065669504⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨6317790121452407779755285365091541875055490804, 6317790121452407779755285365091544074078746357⟩,
   ⟨2910367694418901020847859094702382951163707593238, 2910367694418901020847859094702382955561754104344⟩,
   ⟨-5820735388837802041695718189404765911123508208688, -5820735388837802041695718189404765902327415186476⟩,
   ⟨11641470777675604083391436378809531804654830372952, 11641470777675604083391436378809531822247016417376⟩,
   ⟨-23282941555351208166782872757619063644494032834752, -23282941555351208166782872757619063609309660745904⟩,
   ⟨46565883110702416333565745515238127218619321491808, 46565883110702416333565745515238127288988065669504⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732333687414200146751666367797233241977277884198, 732333687414200146751666367797233242529417913689⟩,
   ⟨730747390036414353255079013483189758276273844180, 730747390036414353255079013483189760482441997127⟩,
   ⟨-3165722644090125483777940309445342039332241981, -3165722644090125483777940309445329920939629788⟩,
   ⟨-1461474208395127321413702826276473449598156002578, -1461474208395127321413702826276473361580685614669⟩,
   ⟨25325602912670299197971919818208161714705809545, 25325602912670299197971919818208961619232190312⟩,
   ⟨11691546808959017892422700282393992692624128902965, 11691546808959017892422700282394001418557117274483⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨3165737497497375299647902878183464298623225420, 3165737497497375299647902878183465402903284402⟩,
   ⟨1461494780072828706510158026966379516552547688362, 1461494780072828706510158026966379520964883994253⟩,
   ⟨-6331445288180250967555880618890681884414796087, -6331445288180250967555880618890662036128947458⟩,
   ⟨-2922948416790254642827405652552946875064297735735, -2922948416790254642827405652552946747293385498721⟩,
   ⟨50651205825340598395943839636416551441468213567, 50651205825340598395943839636417695226407785898⟩,
   ⟨23383093617918035784845400564787987663279178948066, 23383093617918035784845400564788000559083313407547⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩,
   ⟨93131766221404832667131491030476254437238642983616, 93131766221404832667131491030476254577976131339008⟩,
   ⟨-186263532442809665334262982060952509155952262678016, -186263532442809665334262982060952508874477285967232⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5820762699427813843697902082924574923217751631647, 5820762699427813843697902082924574931994832745770⟩,
   ⟨-11616308859549841660281150811428401738232092602488, -11616308859549841660281150811428401711919861168208⟩,
   ⟨34823764660523762557733166866904075043024614299881, 34823764660523762557733166866904075130681353992572⟩,
   ⟨-116012117086743842064149794709997236878231383135534, -116012117086743842064149794709997236562788796453626⟩,
   ⟨417482585236272951923033433324750819032535864322699, 417482585236272951923033433324750820223937466872632⟩,
   ⟨-1576798574723686975025002242268527026317773736151508, -1576798574723686975025002242268527021692904814307188⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨366959992395992970124126861055638362287000932616, 366959992395992970124126861055638362840336944617⟩,
   ⟨732330251358459415996967983637912425435746279368, 732330251358459415996967983637912429303105497825⟩,
   ⟨727571381553473535223073472828791347508894545099, 727571381553473535223073472828791386120254391772⟩,
   ⟨-1474137009851462471012688786185577941945391040820, -1474137009851462471012688786185577430900419575306⟩,
   ⟨-5820447801566838647013378221378794192984473556311, -5820447801566838647013378221378785739272211600128⟩,
   ⟨11906812383968676669790001359607885927118736094112, 11906812383968676669790001359608053755884645988574⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461494780072828706510158026966379516552547688360, 1461494780072828706510158026966379520964883994254⟩,
   ⟨-6331445288180250967555880618890686277667104258, -6331445288180250967555880618890657642876639283⟩,
   ⟨-2922948416790254642827405652552946938702106168077, -2922948416790254642827405652552946683655577066307⟩,
   ⟨50651205825340598395943839636415490246033617976, 50651205825340598395943839636418756421842385110⟩,
   ⟨23383093617918035784845400564787966832326146466299, 23383093617918035784845400564788021390036345588828⟩,
   ⟨-861062300038635109469204308856441978125717241897, -861062300038635109469204308855340309162801957695⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1009873425488092576137085252579843090075366491834, 1009873425488092576137085252579843092274389747387⟩,
   ⟨-1458335899833405542904036929838099556456815786506, -1458335899833405542904036929838099553153522789625⟩,
   ⟨1461494780072828706510158026966379512159285062592, 1461494780072828706510158026966379525358146620025⟩,
   ⟨-6331445288180250967555880618890703822179377604, -6331445288180250967555880618890640098364365948⟩,
   ⟨-2922948416790254642827405652552947026206259094056, -2922948416790254642827405652552946596151424140362⟩,
   ⟨50651205825340598395943839636415186560138489559, 50651205825340598395943839636419060107737509656⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013039167936739639640705323720928224746344500106, 1013039167936739639640705323720928226945367886732⟩,
   ⟨3165737497497375299647902878183463199116756470, 3165737497497375299647902878183466502409753351⟩,
   ⟨1461494780072828706510158026966379512159285062592, 1461494780072828706510158026966379525358146620025⟩,
   ⟨-6331445288180250967555880618890703822179377604, -6331445288180250967555880618890640098364365948⟩,
   ⟨-2922948416790254642827405652552947026206259094056, -2922948416790254642827405652552946596151424140362⟩,
   ⟨50651205825340598395943839636415186560138489559, 50651205825340598395943839636419060107737509656⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨6331484897294127007240142282170269341956016544, 6331484897294127007240142282170269341956278690⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨6304115107403708153800815813967588634781314355, 6304115107403708153800815813967588644308135022⟩,
   ⟨2897759464204093604540257463074447773875091323195, 2897759464204093604540257463074447778292191475634⟩,
   ⟨-11616254317245989250776233115553661467707891159956, -11616254317245989250776233115553661450077597832867⟩,
   ⟨34873979412167582584943902609916854704810026038687, 34873979412167582584943902609916854757662798737288⟩,
   ⟨-93030900379686373336670677977452773159819630309328, -93030900379686373336670677977452773018929712823278⟩,
   ⟨232627683870075163006907101470143673256478747138365, 232627683870075163006907101470143673608627326288159⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3158885179848238287049399703192386431344052956, 3158885179848238287049399703192386438499409984⟩,
   ⟨1455170172238188959646078245700564742489903387797, 1455170172238188959646078245700564745812260169092⟩,
   ⟨-2922975845672407363214785548343737132033200427890, -2922975845672407363214785548343737105592627428590⟩,
   ⟨25325701934809185157683459154881220409288238253, 25325701934809185157683459154881411618513297234⟩,
   ⟨11691683952147185757426256668688366072888313337640, 11691683952147185757426256668688367792229256793112⟩,
   ⟨-303905888255236543912043822427512746725035830757, -303905888255236543912043822427493395062872512997⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013032310667940814424134652283035476506710544790, 1013032310667940814424134652283035478712889157371⟩,
   ⟨-3165727595216583257958684137534813966912398709, -3165727595216583257958684137534807341262620533⟩,
   ⟨-1461481065599578656704627521377357619873915365298, -1461481065599578656704627521377357580234480808565⟩,
   ⟨18994256646628934190127578535990516587108860649, 18994256646628934190127578535990771520148931286⟩,
   ⟨8768735535356931114598851016135419046682054243584, 8768735535356931114598851016135421196077832652750⟩,
   ⟨-253254682429895945516099982791097560164897341198, -253254682429895945516099982791074334955135003341⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2194322020783202608922500783837593197402534350, 2194322020783202608922500783837593967594416160⟩,
   ⟨1013030986210558559380113357906848181938121234761, 1013030986210558559380113357906848187195532642770⟩,
   ⟨-4388623450371691380801997168610179643736171572, -4388623450371691380801997168610165876426296590⟩,
   ⟨-2026033454020320912807951347800027652150370099736, -2026033454020320912807951347800027559188358554922⟩,
   ⟨35108740509796313435887247342337644600821790462, 35108740509796313435887247342338437488339286029⟩,
   ⟨16207925414029137566421896378130607525075014048345, 16207925414029137566421896378130616498948259801580⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026064621335881628848269304566070953013421089580, 2026064621335881628848269304566070957425778314742⟩,
   ⟨-6331455190433166515917368275069627933824797418, -6331455190433166515917368275069614682525241066⟩,
   ⟨-2922962131199157313409255042754715239747830730596, -2922962131199157313409255042754715160468961617130⟩,
   ⟨37988513293257868380255157071981033174217721298, 37988513293257868380255157071981543040297862572⟩,
   ⟨17537471070713862229197702032270838093364108487168, 17537471070713862229197702032270842392155665305500⟩,
   ⟨-506509364859791891032199965582195120329794682396, -506509364859791891032199965582148669910270006682⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054254150350126212067829750185120397106012273454, 1054254150350126212067829750185120399401963680172⟩,
   ⟨3294545910321898401618734651866361123187195723, 3294545910321898401618734651866368032794537117⟩,
   ⟨1520971564392024089635142162961223408132170523548, 1520971564392024089635142162961223456095564401010⟩,
   ⟨8750876320509022144394454813177021234236487863, 8750876320509022144394454813177347273892182507⟩,
   ⟨4039961493069384065428181694860985108851708761504, 4039961493069384065428181694860988195568001218714⟩,
   ⟨25164090761833153103141640192318286404681229711, 25164090761833153103141640192352131432645557112⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1582874106005253552182668287825732381076995498, 1582874106005253552182668287825732940102058370⟩,
   ⟨730754809752288658229699187849634706300846309520, 730754809752288658229699187849634711696814982736⟩,
   ⟨3685066754346412992038222194108075586151362022, 3685066754346412992038222194108096000046363559⟩,
   ⟨1701260920371461565910516974290858087935477244579, 1701260920371461565910516974290858274976534323807⟩,
   ⟨9982115105392106766080118206580306588497075147, 9982115105392106766080118206581915433780820703⟩,
   ⟨4608383687935088880327605595184424261194064675217, 4608383687935088880327605595184443233875157634233⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2194314594073770098989448753203826882493168599, 2194314594073770098989448753203827652697958922⟩,
   ⟨1013020700358302165342900802888379017413674766490, 1013020700358302165342900802888379022694974828185⟩,
   ⟨-13885727018102653334376845327983519547518402944, -13885727018102653334376845327983491319744855843⟩,
   ⟨-6410366935789137274551494616496881113170328022826, -6410366935789137274551494616496880887258090256258⟩,
   ⟨193392605110009373135007410999183193856299399699, 193392605110009373135007410999185192209017099952⟩,
   ⟨89278495260979482352866611176652950285063717661811, 89278495260979482352866611176652972286439113241257⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013034414831552215148431308477400936130131606571, 1013034414831552215148431308477400941387553496857⟩,
   ⟨-1222915659653970111805147410883544925551079912, -1222915659653970111805147410883521754998130498⟩,
   ⟨-564579817222460802780049252914407789486673253148, -564579817222460802780049252914407590539541363849⟩,
   ⟨-9210871494545973985148732155485848853074065274, -9210871494545973985148732155483413533765779155⟩,
   ⟨-4252014073217248706794369440571406334356954699987, -4252014073217248706794369440571366324632667587684⟩,
   ⟨403504417749724589869109577401842521256436360047, 403504417749724589869109577402645120029010909909⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108503921138832087221542866146931801441332748404, 2108503921138832087221542866146931812383996204308⟩,
   ⟨2545345376081063551791249366023755705473925694, 2545345376081063551791249366023803958489758252⟩,
   ⟨1175108136965699594425487423621253790314575833728, 1175108136965699594425487423621254216828049014557⟩,
   ⟨27682657727924554397272142082346206002035634183, 27682657727924554397272142082351439409957429862⟩,
   ⟨12779695707570134853916346646975525181607285076054, 12779695707570134853916346646975611433985396271938⟩,
   ⟨-448164020610940215259094152617850797759943993649, -448164020610940215259094152616119271862615972087⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3165730921975805690978045145457355712637022203, 3165730921975805690978045145457356840238541423⟩,
   ⟨1461485673111963690177312200597413984363154981126, 1461485673111963690177312200597413999641023065839⟩,
   ⟨-14740029890937347422637524884909354349556046298, -14740029890937347422637524884909245351532449007⟩,
   ⟨-6804715266654565962741707107835144258042081836624, -6804715266654565962741707107835142975092268535879⟩,
   ⟨263300686256359760643399398650784557888083789933, 263300686256359760643399398650803097506523131948⟩,
   ⟨121548566697285950497288297728407845681091744362307, 121548566697285950497288297728408200921112547069025⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨6331473370622869194598116286542490383615030475, 6331473370622869194598116286542491511216680768⟩,
   ⟨2922987310442866608380997033313697004019087524102, 2922987310442866608380997033313697019296955608815⟩,
   ⟨-14740029890937347422637524884909354349556046298, -14740029890937347422637524884909245351532449007⟩,
   ⟨-6804715266654565962741707107835144258042081836624, -6804715266654565962741707107835142975092268535879⟩,
   ⟨263300686256359760643399398650784557888083789933, 263300686256359760643399398650803097506523131948⟩,
   ⟨121548566697285950497288297728407845681091744362307, 121548566697285950497288297728408200921112547069025⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨18268770466636286477546060408953536099085598152, 18268770466636286477546060408953539392312715425⟩,
   ⟨8433958594714585236907999009066037460820925715482, 8433958594714585236907999009066037523211349938141⟩,
   ⟨-42530736052420798547661488428319598329658777625, -42530736052420798547661488428319283735519972093⟩,
   ⟨-19634257939727925154719254135221921657522321070676, -19634257939727925154719254135221917913091055553621⟩,
   ⟨759725188649422140700959169840259974003068517609, 759725188649422140700959169840313469683388740065⟩,
   ⟨350715028802671700510115491769755742342934181601309, 350715028802671700510115491769756768110273170091293⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1582874106005253552182668287825732381076995498, 1582874106005253552182668287825732940102058370⟩,
   ⟨126630850619743249020233341174841845897315017202, 126630850619743249020233341174841847769125195478⟩,
   ⟨221314524607007466789834433436025195760076745, 221314524607007466789834433436026633823627416⟩,
   ⟨17705596808118317863179685074883424752435764010, 17705596808118317863179685074883428338708470004⟩,
   ⟨104362266605305867120722042765871393188335998, 104362266605305867120722042765878145430604468⟩,
   ⟨8349290430043719010106249004370552396340747351, 8349290430043719010106249004370574575818246534⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0009StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0009GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0010GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0010GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0010PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨3165742448647063503620071141085134670978008272, 3165742448647063503620071141085134670978139345⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1455183847209450510423929547351191475581853796619, 1455183847209450510423929547351191477780877052172⟩,
   ⟨-2910367694418901020847859094702382955561754104344, -2910367694418901020847859094702382951163707593238⟩,
   ⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2916685484540353428627614380067474495237786339595, 2916685484540353428627614380067474497436809595148⟩,
   ⟨-2910367694418901020847859094702382955561754104344, -2910367694418901020847859094702382951163707593238⟩,
   ⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1455183847209450510423929547351191477780877052172, -1455183847209450510423929547351191475581853796619⟩,
   ⟨2910367694418901020847859094702382951163707593238, 2910367694418901020847859094702382955561754104344⟩,
   ⟨-5820735388837802041695718189404765911123508208688, -5820735388837802041695718189404765902327415186476⟩,
   ⟨11641470777675604083391436378809531804654830372952, 11641470777675604083391436378809531822247016417376⟩,
   ⟨-23282941555351208166782872757619063644494032834752, -23282941555351208166782872757619063609309660745904⟩,
   ⟨46565883110702416333565745515238127218619321491808, 46565883110702416333565745515238127288988065669504⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨6317790121452407779755285365091541875055490804, 6317790121452407779755285365091544074078746357⟩,
   ⟨2910367694418901020847859094702382951163707593238, 2910367694418901020847859094702382955561754104344⟩,
   ⟨-5820735388837802041695718189404765911123508208688, -5820735388837802041695718189404765902327415186476⟩,
   ⟨11641470777675604083391436378809531804654830372952, 11641470777675604083391436378809531822247016417376⟩,
   ⟨-23282941555351208166782872757619063644494032834752, -23282941555351208166782872757619063609309660745904⟩,
   ⟨46565883110702416333565745515238127218619321491808, 46565883110702416333565745515238127288988065669504⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732333687414200146751666367797233241977277884198, 732333687414200146751666367797233242529417913689⟩,
   ⟨730747390036414353255079013483189758276273844180, 730747390036414353255079013483189760482441997127⟩,
   ⟨-3165722644090125483777940309445342039332241981, -3165722644090125483777940309445329920939629788⟩,
   ⟨-1461474208395127321413702826276473449598156002578, -1461474208395127321413702826276473361580685614669⟩,
   ⟨25325602912670299197971919818208161714705809545, 25325602912670299197971919818208961619232190312⟩,
   ⟨11691546808959017892422700282393992692624128902965, 11691546808959017892422700282394001418557117274483⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨3165737497497375299647902878183464298623225420, 3165737497497375299647902878183465402903284402⟩,
   ⟨1461494780072828706510158026966379516552547688362, 1461494780072828706510158026966379520964883994253⟩,
   ⟨-6331445288180250967555880618890681884414796087, -6331445288180250967555880618890662036128947458⟩,
   ⟨-2922948416790254642827405652552946875064297735735, -2922948416790254642827405652552946747293385498721⟩,
   ⟨50651205825340598395943839636416551441468213567, 50651205825340598395943839636417695226407785898⟩,
   ⟨23383093617918035784845400564787987663279178948066, 23383093617918035784845400564788000559083313407547⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩,
   ⟨93131766221404832667131491030476254437238642983616, 93131766221404832667131491030476254577976131339008⟩,
   ⟨-186263532442809665334262982060952509155952262678016, -186263532442809665334262982060952508874477285967232⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5820762699427813843697902082924574923217751631647, 5820762699427813843697902082924574931994832745770⟩,
   ⟨-11616308859549841660281150811428401738232092602488, -11616308859549841660281150811428401711919861168208⟩,
   ⟨34823764660523762557733166866904075043024614299881, 34823764660523762557733166866904075130681353992572⟩,
   ⟨-116012117086743842064149794709997236878231383135534, -116012117086743842064149794709997236562788796453626⟩,
   ⟨417482585236272951923033433324750819032535864322699, 417482585236272951923033433324750820223937466872632⟩,
   ⟨-1576798574723686975025002242268527026317773736151508, -1576798574723686975025002242268527021692904814307188⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨366959992395992970124126861055638362287000932616, 366959992395992970124126861055638362840336944617⟩,
   ⟨732330251358459415996967983637912425435746279368, 732330251358459415996967983637912429303105497825⟩,
   ⟨727571381553473535223073472828791347508894545099, 727571381553473535223073472828791386120254391772⟩,
   ⟨-1474137009851462471012688786185577941945391040820, -1474137009851462471012688786185577430900419575306⟩,
   ⟨-5820447801566838647013378221378794192984473556311, -5820447801566838647013378221378785739272211600128⟩,
   ⟨11906812383968676669790001359607885927118736094112, 11906812383968676669790001359608053755884645988574⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461494780072828706510158026966379516552547688360, 1461494780072828706510158026966379520964883994254⟩,
   ⟨-6331445288180250967555880618890686277667104258, -6331445288180250967555880618890657642876639283⟩,
   ⟨-2922948416790254642827405652552946938702106168077, -2922948416790254642827405652552946683655577066307⟩,
   ⟨50651205825340598395943839636415490246033617976, 50651205825340598395943839636418756421842385110⟩,
   ⟨23383093617918035784845400564787966832326146466299, 23383093617918035784845400564788021390036345588828⟩,
   ⟨-861062300038635109469204308856441978125717241897, -861062300038635109469204308855340309162801957695⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1009873425488092576137085252579843090075366491834, 1009873425488092576137085252579843092274389747387⟩,
   ⟨-1458335899833405542904036929838099556456815786506, -1458335899833405542904036929838099553153522789625⟩,
   ⟨1461494780072828706510158026966379512159285062592, 1461494780072828706510158026966379525358146620025⟩,
   ⟨-6331445288180250967555880618890703822179377604, -6331445288180250967555880618890640098364365948⟩,
   ⟨-2922948416790254642827405652552947026206259094056, -2922948416790254642827405652552946596151424140362⟩,
   ⟨50651205825340598395943839636415186560138489559, 50651205825340598395943839636419060107737509656⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013039167936739639640705323720928224746344500106, 1013039167936739639640705323720928226945367886732⟩,
   ⟨3165737497497375299647902878183463199116756470, 3165737497497375299647902878183466502409753351⟩,
   ⟨1461494780072828706510158026966379512159285062592, 1461494780072828706510158026966379525358146620025⟩,
   ⟨-6331445288180250967555880618890703822179377604, -6331445288180250967555880618890640098364365948⟩,
   ⟨-2922948416790254642827405652552947026206259094056, -2922948416790254642827405652552946596151424140362⟩,
   ⟨50651205825340598395943839636415186560138489559, 50651205825340598395943839636419060107737509656⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨6331484897294127007240142282170269341956016544, 6331484897294127007240142282170269341956278690⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨6304115107403708153800815813967588634781314355, 6304115107403708153800815813967588644308135022⟩,
   ⟨2897759464204093604540257463074447773875091323195, 2897759464204093604540257463074447778292191475634⟩,
   ⟨-11616254317245989250776233115553661467707891159956, -11616254317245989250776233115553661450077597832867⟩,
   ⟨34873979412167582584943902609916854704810026038687, 34873979412167582584943902609916854757662798737288⟩,
   ⟨-93030900379686373336670677977452773159819630309328, -93030900379686373336670677977452773018929712823278⟩,
   ⟨232627683870075163006907101470143673256478747138365, 232627683870075163006907101470143673608627326288159⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3158885179848238287049399703192386431344052956, 3158885179848238287049399703192386438499409984⟩,
   ⟨1455170172238188959646078245700564742489903387797, 1455170172238188959646078245700564745812260169092⟩,
   ⟨-2922975845672407363214785548343737132033200427890, -2922975845672407363214785548343737105592627428590⟩,
   ⟨25325701934809185157683459154881220409288238253, 25325701934809185157683459154881411618513297234⟩,
   ⟨11691683952147185757426256668688366072888313337640, 11691683952147185757426256668688367792229256793112⟩,
   ⟨-303905888255236543912043822427512746725035830757, -303905888255236543912043822427493395062872512997⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013032310667940814424134652283035476506710544790, 1013032310667940814424134652283035478712889157371⟩,
   ⟨-3165727595216583257958684137534813966912398709, -3165727595216583257958684137534807341262620533⟩,
   ⟨-1461481065599578656704627521377357619873915365298, -1461481065599578656704627521377357580234480808565⟩,
   ⟨18994256646628934190127578535990516587108860649, 18994256646628934190127578535990771520148931286⟩,
   ⟨8768735535356931114598851016135419046682054243584, 8768735535356931114598851016135421196077832652750⟩,
   ⟨-253254682429895945516099982791097560164897341198, -253254682429895945516099982791074334955135003341⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2194322020783202608922500783837593197402534350, 2194322020783202608922500783837593967594416160⟩,
   ⟨1013030986210558559380113357906848181938121234761, 1013030986210558559380113357906848187195532642770⟩,
   ⟨-4388623450371691380801997168610179643736171572, -4388623450371691380801997168610165876426296590⟩,
   ⟨-2026033454020320912807951347800027652150370099736, -2026033454020320912807951347800027559188358554922⟩,
   ⟨35108740509796313435887247342337644600821790462, 35108740509796313435887247342338437488339286029⟩,
   ⟨16207925414029137566421896378130607525075014048345, 16207925414029137566421896378130616498948259801580⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026064621335881628848269304566070953013421089580, 2026064621335881628848269304566070957425778314742⟩,
   ⟨-6331455190433166515917368275069627933824797418, -6331455190433166515917368275069614682525241066⟩,
   ⟨-2922962131199157313409255042754715239747830730596, -2922962131199157313409255042754715160468961617130⟩,
   ⟨37988513293257868380255157071981033174217721298, 37988513293257868380255157071981543040297862572⟩,
   ⟨17537471070713862229197702032270838093364108487168, 17537471070713862229197702032270842392155665305500⟩,
   ⟨-506509364859791891032199965582195120329794682396, -506509364859791891032199965582148669910270006682⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054254150350126212067829750185120397106012273454, 1054254150350126212067829750185120399401963680172⟩,
   ⟨3294545910321898401618734651866361123187195723, 3294545910321898401618734651866368032794537117⟩,
   ⟨1520971564392024089635142162961223408132170523548, 1520971564392024089635142162961223456095564401010⟩,
   ⟨8750876320509022144394454813177021234236487863, 8750876320509022144394454813177347273892182507⟩,
   ⟨4039961493069384065428181694860985108851708761504, 4039961493069384065428181694860988195568001218714⟩,
   ⟨25164090761833153103141640192318286404681229711, 25164090761833153103141640192352131432645557112⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1582874106005253552182668287825732381076995498, 1582874106005253552182668287825732940102058370⟩,
   ⟨730754809752288658229699187849634706300846309520, 730754809752288658229699187849634711696814982736⟩,
   ⟨3685066754346412992038222194108075586151362022, 3685066754346412992038222194108096000046363559⟩,
   ⟨1701260920371461565910516974290858087935477244579, 1701260920371461565910516974290858274976534323807⟩,
   ⟨9982115105392106766080118206580306588497075147, 9982115105392106766080118206581915433780820703⟩,
   ⟨4608383687935088880327605595184424261194064675217, 4608383687935088880327605595184443233875157634233⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2194314594073770098989448753203826882493168599, 2194314594073770098989448753203827652697958922⟩,
   ⟨1013020700358302165342900802888379017413674766490, 1013020700358302165342900802888379022694974828185⟩,
   ⟨-13885727018102653334376845327983519547518402944, -13885727018102653334376845327983491319744855843⟩,
   ⟨-6410366935789137274551494616496881113170328022826, -6410366935789137274551494616496880887258090256258⟩,
   ⟨193392605110009373135007410999183193856299399699, 193392605110009373135007410999185192209017099952⟩,
   ⟨89278495260979482352866611176652950285063717661811, 89278495260979482352866611176652972286439113241257⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013034414831552215148431308477400936130131606571, 1013034414831552215148431308477400941387553496857⟩,
   ⟨-1222915659653970111805147410883544925551079912, -1222915659653970111805147410883521754998130498⟩,
   ⟨-564579817222460802780049252914407789486673253148, -564579817222460802780049252914407590539541363849⟩,
   ⟨-9210871494545973985148732155485848853074065274, -9210871494545973985148732155483413533765779155⟩,
   ⟨-4252014073217248706794369440571406334356954699987, -4252014073217248706794369440571366324632667587684⟩,
   ⟨403504417749724589869109577401842521256436360047, 403504417749724589869109577402645120029010909909⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108503921138832087221542866146931801441332748404, 2108503921138832087221542866146931812383996204308⟩,
   ⟨2545345376081063551791249366023755705473925694, 2545345376081063551791249366023803958489758252⟩,
   ⟨1175108136965699594425487423621253790314575833728, 1175108136965699594425487423621254216828049014557⟩,
   ⟨27682657727924554397272142082346206002035634183, 27682657727924554397272142082351439409957429862⟩,
   ⟨12779695707570134853916346646975525181607285076054, 12779695707570134853916346646975611433985396271938⟩,
   ⟨-448164020610940215259094152617850797759943993649, -448164020610940215259094152616119271862615972087⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3165730921975805690978045145457355712637022203, 3165730921975805690978045145457356840238541423⟩,
   ⟨1461485673111963690177312200597413984363154981126, 1461485673111963690177312200597413999641023065839⟩,
   ⟨-14740029890937347422637524884909354349556046298, -14740029890937347422637524884909245351532449007⟩,
   ⟨-6804715266654565962741707107835144258042081836624, -6804715266654565962741707107835142975092268535879⟩,
   ⟨263300686256359760643399398650784557888083789933, 263300686256359760643399398650803097506523131948⟩,
   ⟨121548566697285950497288297728407845681091744362307, 121548566697285950497288297728408200921112547069025⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨6331473370622869194598116286542490383615030475, 6331473370622869194598116286542491511216680768⟩,
   ⟨2922987310442866608380997033313697004019087524102, 2922987310442866608380997033313697019296955608815⟩,
   ⟨-14740029890937347422637524884909354349556046298, -14740029890937347422637524884909245351532449007⟩,
   ⟨-6804715266654565962741707107835144258042081836624, -6804715266654565962741707107835142975092268535879⟩,
   ⟨263300686256359760643399398650784557888083789933, 263300686256359760643399398650803097506523131948⟩,
   ⟨121548566697285950497288297728407845681091744362307, 121548566697285950497288297728408200921112547069025⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨18268770466636286477546060408953536099085598152, 18268770466636286477546060408953539392312715425⟩,
   ⟨8433958594714585236907999009066037460820925715482, 8433958594714585236907999009066037523211349938141⟩,
   ⟨-42530736052420798547661488428319598329658777625, -42530736052420798547661488428319283735519972093⟩,
   ⟨-19634257939727925154719254135221921657522321070676, -19634257939727925154719254135221917913091055553621⟩,
   ⟨759725188649422140700959169840259974003068517609, 759725188649422140700959169840313469683388740065⟩,
   ⟨350715028802671700510115491769755742342934181601309, 350715028802671700510115491769756768110273170091293⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1582874106005253552182668287825732381076995498, 1582874106005253552182668287825732940102058370⟩,
   ⟨126630850619743249020233341174841845897315017202, 126630850619743249020233341174841847769125195478⟩,
   ⟨221314524607007466789834433436025195760076745, 221314524607007466789834433436026633823627416⟩,
   ⟨17705596808118317863179685074883424752435764010, 17705596808118317863179685074883428338708470004⟩,
   ⟨104362266605305867120722042765871393188335998, 104362266605305867120722042765878145430604468⟩,
   ⟨8349290430043719010106249004370552396340747351, 8349290430043719010106249004370574575818246534⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0010StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0010GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0011GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0011GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0011PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨1899443256066344012630337314537754309230211955, 1899443256066344012630337314537754309230343028⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1457707683773513925477741956702213444480153619489, 1457707683773513925477741956702213446679176875042⟩,
   ⟨-2915415367547027850955483913404426893358353750084, -2915415367547027850955483913404426888960307238978⟩,
   ⟨5830830735094055701910967826808853777920614477956, 5830830735094055701910967826808853786716707500168⟩,
   ⟨-11661661470188111403821935653617707573433415000336, -11661661470188111403821935653617707555841228955912⟩,
   ⟨23323322940376222807643871307235415111682457911824, 23323322940376222807643871307235415146866830000672⟩,
   ⟨-46646645880752445615287742614470830293733660001344, -46646645880752445615287742614470830223364915823648⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2919209321104416843681426789418496464136086162465, 2919209321104416843681426789418496466335109418018⟩,
   ⟨-2915415367547027850955483913404426893358353750084, -2915415367547027850955483913404426888960307238978⟩,
   ⟨5830830735094055701910967826808853777920614477956, 5830830735094055701910967826808853786716707500168⟩,
   ⟨-11661661470188111403821935653617707573433415000336, -11661661470188111403821935653617707555841228955912⟩,
   ⟨23323322940376222807643871307235415111682457911824, 23323322940376222807643871307235415146866830000672⟩,
   ⟨-46646645880752445615287742614470830293733660001344, -46646645880752445615287742614470830223364915823648⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1457707683773513925477741956702213446679176875042, -1457707683773513925477741956702213444480153619489⟩,
   ⟨2915415367547027850955483913404426888960307238978, 2915415367547027850955483913404426893358353750084⟩,
   ⟨-5830830735094055701910967826808853786716707500168, -5830830735094055701910967826808853777920614477956⟩,
   ⟨11661661470188111403821935653617707555841228955912, 11661661470188111403821935653617707573433415000336⟩,
   ⟨-23323322940376222807643871307235415146866830000672, -23323322940376222807643871307235415111682457911824⟩,
   ⟨46646645880752445615287742614470830223364915823648, 46646645880752445615287742614470830293733660001344⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3793953557388992725942876014069572976755667934, 3793953557388992725942876014069575175778923487⟩,
   ⟨2915415367547027850955483913404426888960307238978, 2915415367547027850955483913404426893358353750084⟩,
   ⟨-5830830735094055701910967826808853786716707500168, -5830830735094055701910967826808853777920614477956⟩,
   ⟨11661661470188111403821935653617707555841228955912, 11661661470188111403821935653617707573433415000336⟩,
   ⟨-23323322940376222807643871307235415146866830000672, -23323322940376222807643871307235415111682457911824⟩,
   ⟨46646645880752445615287742614470830223364915823648, 46646645880752445615287742614470830293733660001344⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨731700539758761691592110218231442272612756675512, 731700539758761691592110218231442273163942399468⟩,
   ⟨730749584359403433559203965400724756618658587628, 730749584359403433559203965400724758821968785206⟩,
   ⟨-1899438978286079393148450246486495298282410343, -1899438978286079393148450246486483189383276236⟩,
   ⟨-1461491762895027859644786078784948710912840881783, -1461491762895027859644786078784948622917837974719⟩,
   ⟨15195473326341038196024113925631532071078887639, 15195473326341038196024113925632332193128324312⟩,
   ⟨11691845233525057280536807190764856960471973967784, 11691845233525057280536807190764865693373742796873⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨1899442186620464980535603746601525569580808048, 1899442186620464980535603746601526671952255960⟩,
   ⟨1461499168718806867118407930801449513237317175259, 1461499168718806867118407930801449517643937570412⟩,
   ⟨-3798877956572158786296900492972988400403237605, -3798877956572158786296900492972968574928135562⟩,
   ⟨-2922983525790055719289572157569897397670751164716, -2922983525790055719289572157569897269990606548211⟩,
   ⟨30390946652682076392048227851263292428866951134, 30390946652682076392048227851264436099547471742⟩,
   ⟨23383690467050114561073614381529716202555765586603, 23383690467050114561073614381529729105135667956799⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5830830735094055701910967826808853777920614477956, 5830830735094055701910967826808853786716707500168⟩,
   ⟨-11661661470188111403821935653617707573433415000336, -11661661470188111403821935653617707555841228955912⟩,
   ⟨23323322940376222807643871307235415111682457911824, 23323322940376222807643871307235415146866830000672⟩,
   ⟨-46646645880752445615287742614470830293733660001344, -46646645880752445615287742614470830223364915823648⟩,
   ⟨93293291761504891230575485228941660446729831647296, 93293291761504891230575485228941660587467320002688⟩,
   ⟨-186586583523009782461150970457883321174934640005376, -186586583523009782461150970457883320893459663294592⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5830840583925714838523884752588801998161773896847, 5830840583925714838523884752588802006946449905367⟩,
   ⟨-11646525051285191979369831852681222162445361949396, -11646525051285191979369831852681222136102750937530⟩,
   ⟨34924438734952656513657391757107180988569774794213, 34924438734952656513657391757107181076348032797243⟩,
   ⟨-116374431999434403246985695721193309158525301188294, -116374431999434403246985695721193308842596641265036⟩,
   ⟨418851082116985167372655040270302405147021649236503, 418851082116985167372655040270302406340367544751823⟩,
   ⟨-1582111036706435778260044675852267964774002859004596, -1582111036706435778260044675852267960141356765298722⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨366325747579059974812508235531079893752241657741, 366325747579059974812508235531079894304143730821⟩,
   ⟨731699303848546473255778190523968000412366052594, 731699303848546473255778190523968004272094163529⟩,
   ⟨728846442469227850429244589145987824933828819519, 728846442469227850429244589145987863493844922018⟩,
   ⟨-1469089499558198378742798135747764888330146054840, -1469089499558198378742798135747764377632636406050⟩,
   ⟨-5830727143436187602072379481456802958064655228095, -5830727143436187602072379481456794504593995913929⟩,
   ⟨11821006314050534190132239127990037391410299669534, 11821006314050534190132239127990205324753645634713⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461499168718806867118407930801449513237317175257, 1461499168718806867118407930801449517643937570412⟩,
   ⟨-3798877956572158786296900492972992795580647561, -3798877956572158786296900492972964179750725608⟩,
   ⟨-2922983525790055719289572157569897461362224517993, -2922983525790055719289572157569897206299133195405⟩,
   ⟨30390946652682076392048227851262229978999801594, 30390946652682076392048227851265498549414629831⟩,
   ⟨23383690467050114561073614381529695337122521440762, 23383690467050114561073614381529749970568912166252⟩,
   ⟨-516644322101907638381727748901592079229879411078, -516644322101907638381727748900488170043041271601⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1011137530350683182654731711817158197559546439255, 1011137530350683182654731711817158199758569694808⟩,
   ⟨-1459602195144282453223149228969681495185861505528, -1459602195144282453223149228969681491884470516416⟩,
   ⟨1461499168718806867118407930801449508842136050989, 1461499168718806867118407930801449522039118694685⟩,
   ⟨-3798877956572158786296900492973010359172253247, -3798877956572158786296900492972946616159119928⟩,
   ⟨-2922983525790055719289572157569897549048968931756, -2922983525790055719289572157569897118612388781095⟩,
   ⟨30390946652682076392048227851261924625596302531, 30390946652682076392048227851265803902818119320⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013036973606749526667362049131695951868776651210, 1013036973606749526667362049131695954067800037836⟩,
   ⟨1899442186620464980535603746601524470071037448, 1899442186620464980535603746601527771462026560⟩,
   ⟨1461499168718806867118407930801449508842136050989, 1461499168718806867118407930801449522039118694685⟩,
   ⟨-3798877956572158786296900492973010359172253247, -3798877956572158786296900492972946616159119928⟩,
   ⟨-2922983525790055719289572157569897549048968931756, -2922983525790055719289572157569897118612388781095⟩,
   ⟨30390946652682076392048227851261924625596302531, 30390946652682076392048227851265803902818119320⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨3798886512132688025260674629075508618460423910, 3798886512132688025260674629075508618460686056⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨3789024874876403768315336345602443365715916449, 3789024874876403768315336345602443371432107048⟩,
   ⟨2907837317797275043418853240713222002217443024883, 2907837317797275043418853240713222006626921917185⟩,
   ⟨-11646505370688605788748674308235297799970551334538, -11646505370688605788748674308235297782355500527722⟩,
   ⟨34954672211565322981319284270088303120552230011357, 34954672211565322981319284270088303173374517669411⟩,
   ⟨-93232667363506868770282439847412021493615865339493, -93232667363506868770282439847412021352786917934539⟩,
   ⟨233111980607766183155852622309294872928938751692726, 233111980607766183155852622309294873280965390680329⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨1896974642580386431832320094920842032142626327, 1896974642580386431832320094920842036433416023⟩,
   ⟨1457702755096552301191389033004895661902865361116, 1457702755096552301191389033004895665215692305740⟩,
   ⟨-2922993400218981254292054891412951358995850124983, -2922993400218981254292054891412951332576169547948⟩,
   ⟨15195494715192143605238421151292147784222162578, 15195494715192143605238421151292339036009531046⟩,
   ⟨11691894605511236091169247952957114254905000265537, 11691894605511236091169247952957115976124754878134⟩,
   ⟨-182345389028050378387494909305796467435666385290, -182345389028050378387494909305777080696266575779⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013034504993263569086564031912079039591689065582, 1013034504993263569086564031912079041795003110831⟩,
   ⟨-1899440047730152031760195964785833282996144412, -1899440047730152031760195964785826668778210676⟩,
   ⟨-1461494231500174387173646960611501850153714073994, -1461494231500174387173646960611501810537050853263⟩,
   ⟨11396616758619984818941520658319137425049909331, 11396616758619984818941520658319392419850411118⟩,
   ⟨8768911079721180371879675795387216705856031333781, 8768911079721180371879675795387218857512366097039⟩,
   ⟨-151954442375368301995446681454534542810070082759, -151954442375368301995446681454511276793448456459⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨1316592996292592774454348848914783984374880307, 1316592996292592774454348848914784751338504315⟩,
   ⟨1013034028188144797149039027318508052439935335683, 1013034028188144797149039027318508057693391379580⟩,
   ⟨-2633181544889318222065019160816224205685527539, -2633181544889318222065019160816210457997441036⟩,
   ⟨-2026057789724545308638423380743592487387182695304, -2026057789724545308638423380743592394488033644580⟩,
   ⟨21065398986854288714611463648228473358428692937, 21065398986854288714611463648229266136263599088⟩,
   ⟨16208339118322257620574271078439190189764943582999, 16208339118322257620574271078439199168335691798437⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026069009986527138173128063824158079183378131164, 2026069009986527138173128063824158083590006221662⟩,
   ⟨-3798880095460304063520391929571666565992288824, -3798880095460304063520391929571653337556421352⟩,
   ⟨-2922988463000348774347293921223003700307428147988, -2922988463000348774347293921223003621074101706526⟩,
   ⟨22793233517239969637883041316638274850099818662, 22793233517239969637883041316638784839700822236⟩,
   ⟨17537822159442360743759351590774433411712062667562, 17537822159442360743759351590774437715024732194078⟩,
   ⟨-303908884750736603990893362909069085620140165518, -303908884750736603990893362909022553586896912918⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054251866739284399856805415722734459801657053454, 1054251866739284399856805415722734462094617395642⟩,
   ⟨1976722615279707866446171403912355199474662044, 1976722615279707866446171403912362091404058973⟩,
   ⟨1520965498732146368651545137421945005373606608811, 1520965498732146368651545137421945053269886978232⟩,
   ⟨5250512118333857224147780855904008843885375045, 5250512118333857224147780855904334424214691647⟩,
   ⟨4039944050611474133074252606081923919704411773963, 4039944050611474133074252606081927004214259690066⟩,
   ⟨15098410428069859997329104509777041408093546325, 15098410428069859997329104509810874891387941506⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨949722250473995064982360484956962278197650736, 949722250473995064982360484956962833511245418⟩,
   ⟨730752255452390808142318996721715342169544822429, 730752255452390808142318996721715347555719173714⟩,
   ⟨2211034478966918714270517946800783113554482877, 2211034478966918714270517946800803444312394658⟩,
   ⟨1701254001280795323634517057299942123806813943428, 1701254001280795323634517057299942310386205390498⟩,
   ⟨5989251799800796622092500030946144609084327416, 5989251799800796622092500030947749263528569572⟩,
   ⟨4608359946743469772694939386776486378701490529596, 4608359946743469772694939386776505316968859012914⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨1316591392124948382542583581792937199631577116, 1316591392124948382542583581792937966599846649⟩,
   ⟨1013030325274517913344812224191226635680224061888, 1013030325274517913344812224191226640947996038777⟩,
   ⟨-8331484576982740859944328184033785400220322211, -8331484576982740859944328184033757258816476572⟩,
   ⟨-6410500986573996830296242510274605136631436407840, -6410500986573996830296242510274604911185354646948⟩,
   ⟨116036858096676907479622901967445866113152944860, 116036858096676907479622901967447861562840914800⟩,
   ⟨89281796645394073387593963147312679987468543958040, 89281796645394073387593963147312701972326466766941⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013035262493150393289573194381174320782625011254, 1013035262493150393289573194381174326036084907825⟩,
   ⟨-733745774934914827299708018687496468651123530, -733745774934914827299708018687473320816727998⟩,
   ⟨-564573432642872177706138872457284675499681756671, -564573432642872177706138872457284476610069580269⟩,
   ⟨-5526637626009318123775551635813399777634807183, -5526637626009318123775551635810963621475448659⟩,
   ⟨-4252293765075284655994240569097550493978897752433, -4252293765075284655994240569097510443514961380718⟩,
   ⟨242107618935233435167190823385953664360906450139, 242107618935233435167190823386757597728090963540⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108502156839138156770190869685177659383825669758, 2108502156839138156770190869685177670318224434444⟩,
   ⟨1527197133507811580140747024242595183805708040, 1527197133507811580140747024242643378875213091⟩,
   ⟨1175088948671724228003280313719381933821120860252, 1175088948671724228003280313719382360111472654305⟩,
   ⟨16609709864235942291282021087716397895736767180, 16609709864235942291282021087721631542836141828⟩,
   ⟨12780006356407060285319646934212332107390124608554, 12780006356407060285319646934212418421544707088346⟩,
   ⟨-268905434101319421502263291129805269089734886379, -268905434101319421502263291128071410907666649031⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨1899440766307377504128532457387739701043198251, 1899440766307377504128532457387740817395273511⟩,
   ⟨1461495890199787378905155918811177975087060170157, 1461495890199787378905155918811177990310177318565⟩,
   ⟨-8844086696482969950747816299822769030585673146, -8844086696482969950747816299822660544877342600⟩,
   ⟨-6804897775094157581506358344443195137359961141767, -6804897775094157581506358344443193859365606011600⟩,
   ⟨157983239662052331930161464198432930091539952772, 157983239662052331930161464198451402025033011694⟩,
   ⟨121555519180262061671853809440420553451406162747674, 121555519180262061671853809440420907611595454306812⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨3798884022373721516758869771925494010273410206, 3798884022373721516758869771925495126625616539⟩,
   ⟨2922997527530690297108840751527460994742992713133, 2922997527530690297108840751527461009966109861541⟩,
   ⟨-8844086696482969950747816299822769030585673146, -8844086696482969950747816299822660544877342600⟩,
   ⟨-6804897775094157581506358344443195137359961141767, -6804897775094157581506358344443193859365606011600⟩,
   ⟨157983239662052331930161464198432930091539952772, 157983239662052331930161464198451402025033011694⟩,
   ⟨121555519180262061671853809440420553451406162747674, 121555519180262061671853809440420907611595454306812⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨10961262279981771886527636245372121024966752313, 10961262279981771886527636245372124269872235830⟩,
   ⟨8433988074998456362386737177248121713094066370187, 8433988074998456362386737177248121775326576777889⟩,
   ⟨-25518640036416071274209999668931147515878094084, -25518640036416071274209999668930834436897281082⟩,
   ⟨-19634784547769363577402583284785663834736070692867, -19634784547769363577402583284785660104602091909972⟩,
   ⟨455843272808030989063630415084315288836235971379, 455843272808030989063630415084368588559439056090⟩,
   ⟨350735089428094701576096078892860780050093537552765, 350735089428094701576096078892861802701740939912132⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨949722250473995064982360484956962278197650736, 949722250473995064982360484956962833511245418⟩,
   ⟨126629965365123529209445389840507851245153033015, 126629965365123529209445389840507853112881933127⟩,
   ⟨132787671152975157987367825503735047191208767, 132787671152975157987367825503736476171925911⟩,
   ⟨17705179361524705610566247446414133955608709432, 17705179361524705610566247446414137527458031949⟩,
   ⟨62616618121089738418425503945903165425844314, 62616618121089738418425503945909879270397026⟩,
   ⟨8348993692190501132743352942516818255714862967, 8348993692190501132743352942516840323600737498⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0011StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0011GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0012GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0012GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0012PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨1899443256066344012630337314537754309230211955, 1899443256066344012630337314537754309230343028⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1457707683773513925477741956702213444480153619489, 1457707683773513925477741956702213446679176875042⟩,
   ⟨-2915415367547027850955483913404426893358353750084, -2915415367547027850955483913404426888960307238978⟩,
   ⟨5830830735094055701910967826808853777920614477956, 5830830735094055701910967826808853786716707500168⟩,
   ⟨-11661661470188111403821935653617707573433415000336, -11661661470188111403821935653617707555841228955912⟩,
   ⟨23323322940376222807643871307235415111682457911824, 23323322940376222807643871307235415146866830000672⟩,
   ⟨-46646645880752445615287742614470830293733660001344, -46646645880752445615287742614470830223364915823648⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2919209321104416843681426789418496464136086162465, 2919209321104416843681426789418496466335109418018⟩,
   ⟨-2915415367547027850955483913404426893358353750084, -2915415367547027850955483913404426888960307238978⟩,
   ⟨5830830735094055701910967826808853777920614477956, 5830830735094055701910967826808853786716707500168⟩,
   ⟨-11661661470188111403821935653617707573433415000336, -11661661470188111403821935653617707555841228955912⟩,
   ⟨23323322940376222807643871307235415111682457911824, 23323322940376222807643871307235415146866830000672⟩,
   ⟨-46646645880752445615287742614470830293733660001344, -46646645880752445615287742614470830223364915823648⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1457707683773513925477741956702213446679176875042, -1457707683773513925477741956702213444480153619489⟩,
   ⟨2915415367547027850955483913404426888960307238978, 2915415367547027850955483913404426893358353750084⟩,
   ⟨-5830830735094055701910967826808853786716707500168, -5830830735094055701910967826808853777920614477956⟩,
   ⟨11661661470188111403821935653617707555841228955912, 11661661470188111403821935653617707573433415000336⟩,
   ⟨-23323322940376222807643871307235415146866830000672, -23323322940376222807643871307235415111682457911824⟩,
   ⟨46646645880752445615287742614470830223364915823648, 46646645880752445615287742614470830293733660001344⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3793953557388992725942876014069572976755667934, 3793953557388992725942876014069575175778923487⟩,
   ⟨2915415367547027850955483913404426888960307238978, 2915415367547027850955483913404426893358353750084⟩,
   ⟨-5830830735094055701910967826808853786716707500168, -5830830735094055701910967826808853777920614477956⟩,
   ⟨11661661470188111403821935653617707555841228955912, 11661661470188111403821935653617707573433415000336⟩,
   ⟨-23323322940376222807643871307235415146866830000672, -23323322940376222807643871307235415111682457911824⟩,
   ⟨46646645880752445615287742614470830223364915823648, 46646645880752445615287742614470830293733660001344⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨731700539758761691592110218231442272612756675512, 731700539758761691592110218231442273163942399468⟩,
   ⟨730749584359403433559203965400724756618658587628, 730749584359403433559203965400724758821968785206⟩,
   ⟨-1899438978286079393148450246486495298282410343, -1899438978286079393148450246486483189383276236⟩,
   ⟨-1461491762895027859644786078784948710912840881783, -1461491762895027859644786078784948622917837974719⟩,
   ⟨15195473326341038196024113925631532071078887639, 15195473326341038196024113925632332193128324312⟩,
   ⟨11691845233525057280536807190764856960471973967784, 11691845233525057280536807190764865693373742796873⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨1899442186620464980535603746601525569580808048, 1899442186620464980535603746601526671952255960⟩,
   ⟨1461499168718806867118407930801449513237317175259, 1461499168718806867118407930801449517643937570412⟩,
   ⟨-3798877956572158786296900492972988400403237605, -3798877956572158786296900492972968574928135562⟩,
   ⟨-2922983525790055719289572157569897397670751164716, -2922983525790055719289572157569897269990606548211⟩,
   ⟨30390946652682076392048227851263292428866951134, 30390946652682076392048227851264436099547471742⟩,
   ⟨23383690467050114561073614381529716202555765586603, 23383690467050114561073614381529729105135667956799⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5830830735094055701910967826808853777920614477956, 5830830735094055701910967826808853786716707500168⟩,
   ⟨-11661661470188111403821935653617707573433415000336, -11661661470188111403821935653617707555841228955912⟩,
   ⟨23323322940376222807643871307235415111682457911824, 23323322940376222807643871307235415146866830000672⟩,
   ⟨-46646645880752445615287742614470830293733660001344, -46646645880752445615287742614470830223364915823648⟩,
   ⟨93293291761504891230575485228941660446729831647296, 93293291761504891230575485228941660587467320002688⟩,
   ⟨-186586583523009782461150970457883321174934640005376, -186586583523009782461150970457883320893459663294592⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5830840583925714838523884752588801998161773896847, 5830840583925714838523884752588802006946449905367⟩,
   ⟨-11646525051285191979369831852681222162445361949396, -11646525051285191979369831852681222136102750937530⟩,
   ⟨34924438734952656513657391757107180988569774794213, 34924438734952656513657391757107181076348032797243⟩,
   ⟨-116374431999434403246985695721193309158525301188294, -116374431999434403246985695721193308842596641265036⟩,
   ⟨418851082116985167372655040270302405147021649236503, 418851082116985167372655040270302406340367544751823⟩,
   ⟨-1582111036706435778260044675852267964774002859004596, -1582111036706435778260044675852267960141356765298722⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨366325747579059974812508235531079893752241657741, 366325747579059974812508235531079894304143730821⟩,
   ⟨731699303848546473255778190523968000412366052594, 731699303848546473255778190523968004272094163529⟩,
   ⟨728846442469227850429244589145987824933828819519, 728846442469227850429244589145987863493844922018⟩,
   ⟨-1469089499558198378742798135747764888330146054840, -1469089499558198378742798135747764377632636406050⟩,
   ⟨-5830727143436187602072379481456802958064655228095, -5830727143436187602072379481456794504593995913929⟩,
   ⟨11821006314050534190132239127990037391410299669534, 11821006314050534190132239127990205324753645634713⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461499168718806867118407930801449513237317175257, 1461499168718806867118407930801449517643937570412⟩,
   ⟨-3798877956572158786296900492972992795580647561, -3798877956572158786296900492972964179750725608⟩,
   ⟨-2922983525790055719289572157569897461362224517993, -2922983525790055719289572157569897206299133195405⟩,
   ⟨30390946652682076392048227851262229978999801594, 30390946652682076392048227851265498549414629831⟩,
   ⟨23383690467050114561073614381529695337122521440762, 23383690467050114561073614381529749970568912166252⟩,
   ⟨-516644322101907638381727748901592079229879411078, -516644322101907638381727748900488170043041271601⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1011137530350683182654731711817158197559546439255, 1011137530350683182654731711817158199758569694808⟩,
   ⟨-1459602195144282453223149228969681495185861505528, -1459602195144282453223149228969681491884470516416⟩,
   ⟨1461499168718806867118407930801449508842136050989, 1461499168718806867118407930801449522039118694685⟩,
   ⟨-3798877956572158786296900492973010359172253247, -3798877956572158786296900492972946616159119928⟩,
   ⟨-2922983525790055719289572157569897549048968931756, -2922983525790055719289572157569897118612388781095⟩,
   ⟨30390946652682076392048227851261924625596302531, 30390946652682076392048227851265803902818119320⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013036973606749526667362049131695951868776651210, 1013036973606749526667362049131695954067800037836⟩,
   ⟨1899442186620464980535603746601524470071037448, 1899442186620464980535603746601527771462026560⟩,
   ⟨1461499168718806867118407930801449508842136050989, 1461499168718806867118407930801449522039118694685⟩,
   ⟨-3798877956572158786296900492973010359172253247, -3798877956572158786296900492972946616159119928⟩,
   ⟨-2922983525790055719289572157569897549048968931756, -2922983525790055719289572157569897118612388781095⟩,
   ⟨30390946652682076392048227851261924625596302531, 30390946652682076392048227851265803902818119320⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨3798886512132688025260674629075508618460423910, 3798886512132688025260674629075508618460686056⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨3789024874876403768315336345602443365715916449, 3789024874876403768315336345602443371432107048⟩,
   ⟨2907837317797275043418853240713222002217443024883, 2907837317797275043418853240713222006626921917185⟩,
   ⟨-11646505370688605788748674308235297799970551334538, -11646505370688605788748674308235297782355500527722⟩,
   ⟨34954672211565322981319284270088303120552230011357, 34954672211565322981319284270088303173374517669411⟩,
   ⟨-93232667363506868770282439847412021493615865339493, -93232667363506868770282439847412021352786917934539⟩,
   ⟨233111980607766183155852622309294872928938751692726, 233111980607766183155852622309294873280965390680329⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨1896974642580386431832320094920842032142626327, 1896974642580386431832320094920842036433416023⟩,
   ⟨1457702755096552301191389033004895661902865361116, 1457702755096552301191389033004895665215692305740⟩,
   ⟨-2922993400218981254292054891412951358995850124983, -2922993400218981254292054891412951332576169547948⟩,
   ⟨15195494715192143605238421151292147784222162578, 15195494715192143605238421151292339036009531046⟩,
   ⟨11691894605511236091169247952957114254905000265537, 11691894605511236091169247952957115976124754878134⟩,
   ⟨-182345389028050378387494909305796467435666385290, -182345389028050378387494909305777080696266575779⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013034504993263569086564031912079039591689065582, 1013034504993263569086564031912079041795003110831⟩,
   ⟨-1899440047730152031760195964785833282996144412, -1899440047730152031760195964785826668778210676⟩,
   ⟨-1461494231500174387173646960611501850153714073994, -1461494231500174387173646960611501810537050853263⟩,
   ⟨11396616758619984818941520658319137425049909331, 11396616758619984818941520658319392419850411118⟩,
   ⟨8768911079721180371879675795387216705856031333781, 8768911079721180371879675795387218857512366097039⟩,
   ⟨-151954442375368301995446681454534542810070082759, -151954442375368301995446681454511276793448456459⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨1316592996292592774454348848914783984374880307, 1316592996292592774454348848914784751338504315⟩,
   ⟨1013034028188144797149039027318508052439935335683, 1013034028188144797149039027318508057693391379580⟩,
   ⟨-2633181544889318222065019160816224205685527539, -2633181544889318222065019160816210457997441036⟩,
   ⟨-2026057789724545308638423380743592487387182695304, -2026057789724545308638423380743592394488033644580⟩,
   ⟨21065398986854288714611463648228473358428692937, 21065398986854288714611463648229266136263599088⟩,
   ⟨16208339118322257620574271078439190189764943582999, 16208339118322257620574271078439199168335691798437⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026069009986527138173128063824158079183378131164, 2026069009986527138173128063824158083590006221662⟩,
   ⟨-3798880095460304063520391929571666565992288824, -3798880095460304063520391929571653337556421352⟩,
   ⟨-2922988463000348774347293921223003700307428147988, -2922988463000348774347293921223003621074101706526⟩,
   ⟨22793233517239969637883041316638274850099818662, 22793233517239969637883041316638784839700822236⟩,
   ⟨17537822159442360743759351590774433411712062667562, 17537822159442360743759351590774437715024732194078⟩,
   ⟨-303908884750736603990893362909069085620140165518, -303908884750736603990893362909022553586896912918⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054251866739284399856805415722734459801657053454, 1054251866739284399856805415722734462094617395642⟩,
   ⟨1976722615279707866446171403912355199474662044, 1976722615279707866446171403912362091404058973⟩,
   ⟨1520965498732146368651545137421945005373606608811, 1520965498732146368651545137421945053269886978232⟩,
   ⟨5250512118333857224147780855904008843885375045, 5250512118333857224147780855904334424214691647⟩,
   ⟨4039944050611474133074252606081923919704411773963, 4039944050611474133074252606081927004214259690066⟩,
   ⟨15098410428069859997329104509777041408093546325, 15098410428069859997329104509810874891387941506⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨949722250473995064982360484956962278197650736, 949722250473995064982360484956962833511245418⟩,
   ⟨730752255452390808142318996721715342169544822429, 730752255452390808142318996721715347555719173714⟩,
   ⟨2211034478966918714270517946800783113554482877, 2211034478966918714270517946800803444312394658⟩,
   ⟨1701254001280795323634517057299942123806813943428, 1701254001280795323634517057299942310386205390498⟩,
   ⟨5989251799800796622092500030946144609084327416, 5989251799800796622092500030947749263528569572⟩,
   ⟨4608359946743469772694939386776486378701490529596, 4608359946743469772694939386776505316968859012914⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨1316591392124948382542583581792937199631577116, 1316591392124948382542583581792937966599846649⟩,
   ⟨1013030325274517913344812224191226635680224061888, 1013030325274517913344812224191226640947996038777⟩,
   ⟨-8331484576982740859944328184033785400220322211, -8331484576982740859944328184033757258816476572⟩,
   ⟨-6410500986573996830296242510274605136631436407840, -6410500986573996830296242510274604911185354646948⟩,
   ⟨116036858096676907479622901967445866113152944860, 116036858096676907479622901967447861562840914800⟩,
   ⟨89281796645394073387593963147312679987468543958040, 89281796645394073387593963147312701972326466766941⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013035262493150393289573194381174320782625011254, 1013035262493150393289573194381174326036084907825⟩,
   ⟨-733745774934914827299708018687496468651123530, -733745774934914827299708018687473320816727998⟩,
   ⟨-564573432642872177706138872457284675499681756671, -564573432642872177706138872457284476610069580269⟩,
   ⟨-5526637626009318123775551635813399777634807183, -5526637626009318123775551635810963621475448659⟩,
   ⟨-4252293765075284655994240569097550493978897752433, -4252293765075284655994240569097510443514961380718⟩,
   ⟨242107618935233435167190823385953664360906450139, 242107618935233435167190823386757597728090963540⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108502156839138156770190869685177659383825669758, 2108502156839138156770190869685177670318224434444⟩,
   ⟨1527197133507811580140747024242595183805708040, 1527197133507811580140747024242643378875213091⟩,
   ⟨1175088948671724228003280313719381933821120860252, 1175088948671724228003280313719382360111472654305⟩,
   ⟨16609709864235942291282021087716397895736767180, 16609709864235942291282021087721631542836141828⟩,
   ⟨12780006356407060285319646934212332107390124608554, 12780006356407060285319646934212418421544707088346⟩,
   ⟨-268905434101319421502263291129805269089734886379, -268905434101319421502263291128071410907666649031⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨1899440766307377504128532457387739701043198251, 1899440766307377504128532457387740817395273511⟩,
   ⟨1461495890199787378905155918811177975087060170157, 1461495890199787378905155918811177990310177318565⟩,
   ⟨-8844086696482969950747816299822769030585673146, -8844086696482969950747816299822660544877342600⟩,
   ⟨-6804897775094157581506358344443195137359961141767, -6804897775094157581506358344443193859365606011600⟩,
   ⟨157983239662052331930161464198432930091539952772, 157983239662052331930161464198451402025033011694⟩,
   ⟨121555519180262061671853809440420553451406162747674, 121555519180262061671853809440420907611595454306812⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨3798884022373721516758869771925494010273410206, 3798884022373721516758869771925495126625616539⟩,
   ⟨2922997527530690297108840751527460994742992713133, 2922997527530690297108840751527461009966109861541⟩,
   ⟨-8844086696482969950747816299822769030585673146, -8844086696482969950747816299822660544877342600⟩,
   ⟨-6804897775094157581506358344443195137359961141767, -6804897775094157581506358344443193859365606011600⟩,
   ⟨157983239662052331930161464198432930091539952772, 157983239662052331930161464198451402025033011694⟩,
   ⟨121555519180262061671853809440420553451406162747674, 121555519180262061671853809440420907611595454306812⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨10961262279981771886527636245372121024966752313, 10961262279981771886527636245372124269872235830⟩,
   ⟨8433988074998456362386737177248121713094066370187, 8433988074998456362386737177248121775326576777889⟩,
   ⟨-25518640036416071274209999668931147515878094084, -25518640036416071274209999668930834436897281082⟩,
   ⟨-19634784547769363577402583284785663834736070692867, -19634784547769363577402583284785660104602091909972⟩,
   ⟨455843272808030989063630415084315288836235971379, 455843272808030989063630415084368588559439056090⟩,
   ⟨350735089428094701576096078892860780050093537552765, 350735089428094701576096078892861802701740939912132⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨949722250473995064982360484956962278197650736, 949722250473995064982360484956962833511245418⟩,
   ⟨126629965365123529209445389840507851245153033015, 126629965365123529209445389840507853112881933127⟩,
   ⟨132787671152975157987367825503735047191208767, 132787671152975157987367825503736476171925911⟩,
   ⟨17705179361524705610566247446414133955608709432, 17705179361524705610566247446414137527458031949⟩,
   ⟨62616618121089738418425503945903165425844314, 62616618121089738418425503945909879270397026⟩,
   ⟨8348993692190501132743352942516818255714862967, 8348993692190501132743352942516840323600737498⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0012StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0012GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0013GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0013GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0013PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨1899443256066344012630337314537754309230211955, 1899443256066344012630337314537754309230343028⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1457707683773513925477741956702213444480153619489, 1457707683773513925477741956702213446679176875042⟩,
   ⟨-2915415367547027850955483913404426893358353750084, -2915415367547027850955483913404426888960307238978⟩,
   ⟨5830830735094055701910967826808853777920614477956, 5830830735094055701910967826808853786716707500168⟩,
   ⟨-11661661470188111403821935653617707573433415000336, -11661661470188111403821935653617707555841228955912⟩,
   ⟨23323322940376222807643871307235415111682457911824, 23323322940376222807643871307235415146866830000672⟩,
   ⟨-46646645880752445615287742614470830293733660001344, -46646645880752445615287742614470830223364915823648⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2919209321104416843681426789418496464136086162465, 2919209321104416843681426789418496466335109418018⟩,
   ⟨-2915415367547027850955483913404426893358353750084, -2915415367547027850955483913404426888960307238978⟩,
   ⟨5830830735094055701910967826808853777920614477956, 5830830735094055701910967826808853786716707500168⟩,
   ⟨-11661661470188111403821935653617707573433415000336, -11661661470188111403821935653617707555841228955912⟩,
   ⟨23323322940376222807643871307235415111682457911824, 23323322940376222807643871307235415146866830000672⟩,
   ⟨-46646645880752445615287742614470830293733660001344, -46646645880752445615287742614470830223364915823648⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1457707683773513925477741956702213446679176875042, -1457707683773513925477741956702213444480153619489⟩,
   ⟨2915415367547027850955483913404426888960307238978, 2915415367547027850955483913404426893358353750084⟩,
   ⟨-5830830735094055701910967826808853786716707500168, -5830830735094055701910967826808853777920614477956⟩,
   ⟨11661661470188111403821935653617707555841228955912, 11661661470188111403821935653617707573433415000336⟩,
   ⟨-23323322940376222807643871307235415146866830000672, -23323322940376222807643871307235415111682457911824⟩,
   ⟨46646645880752445615287742614470830223364915823648, 46646645880752445615287742614470830293733660001344⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3793953557388992725942876014069572976755667934, 3793953557388992725942876014069575175778923487⟩,
   ⟨2915415367547027850955483913404426888960307238978, 2915415367547027850955483913404426893358353750084⟩,
   ⟨-5830830735094055701910967826808853786716707500168, -5830830735094055701910967826808853777920614477956⟩,
   ⟨11661661470188111403821935653617707555841228955912, 11661661470188111403821935653617707573433415000336⟩,
   ⟨-23323322940376222807643871307235415146866830000672, -23323322940376222807643871307235415111682457911824⟩,
   ⟨46646645880752445615287742614470830223364915823648, 46646645880752445615287742614470830293733660001344⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨731700539758761691592110218231442272612756675512, 731700539758761691592110218231442273163942399468⟩,
   ⟨730749584359403433559203965400724756618658587628, 730749584359403433559203965400724758821968785206⟩,
   ⟨-1899438978286079393148450246486495298282410343, -1899438978286079393148450246486483189383276236⟩,
   ⟨-1461491762895027859644786078784948710912840881783, -1461491762895027859644786078784948622917837974719⟩,
   ⟨15195473326341038196024113925631532071078887639, 15195473326341038196024113925632332193128324312⟩,
   ⟨11691845233525057280536807190764856960471973967784, 11691845233525057280536807190764865693373742796873⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨1899442186620464980535603746601525569580808048, 1899442186620464980535603746601526671952255960⟩,
   ⟨1461499168718806867118407930801449513237317175259, 1461499168718806867118407930801449517643937570412⟩,
   ⟨-3798877956572158786296900492972988400403237605, -3798877956572158786296900492972968574928135562⟩,
   ⟨-2922983525790055719289572157569897397670751164716, -2922983525790055719289572157569897269990606548211⟩,
   ⟨30390946652682076392048227851263292428866951134, 30390946652682076392048227851264436099547471742⟩,
   ⟨23383690467050114561073614381529716202555765586603, 23383690467050114561073614381529729105135667956799⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5830830735094055701910967826808853777920614477956, 5830830735094055701910967826808853786716707500168⟩,
   ⟨-11661661470188111403821935653617707573433415000336, -11661661470188111403821935653617707555841228955912⟩,
   ⟨23323322940376222807643871307235415111682457911824, 23323322940376222807643871307235415146866830000672⟩,
   ⟨-46646645880752445615287742614470830293733660001344, -46646645880752445615287742614470830223364915823648⟩,
   ⟨93293291761504891230575485228941660446729831647296, 93293291761504891230575485228941660587467320002688⟩,
   ⟨-186586583523009782461150970457883321174934640005376, -186586583523009782461150970457883320893459663294592⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5830840583925714838523884752588801998161773896847, 5830840583925714838523884752588802006946449905367⟩,
   ⟨-11646525051285191979369831852681222162445361949396, -11646525051285191979369831852681222136102750937530⟩,
   ⟨34924438734952656513657391757107180988569774794213, 34924438734952656513657391757107181076348032797243⟩,
   ⟨-116374431999434403246985695721193309158525301188294, -116374431999434403246985695721193308842596641265036⟩,
   ⟨418851082116985167372655040270302405147021649236503, 418851082116985167372655040270302406340367544751823⟩,
   ⟨-1582111036706435778260044675852267964774002859004596, -1582111036706435778260044675852267960141356765298722⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨366325747579059974812508235531079893752241657741, 366325747579059974812508235531079894304143730821⟩,
   ⟨731699303848546473255778190523968000412366052594, 731699303848546473255778190523968004272094163529⟩,
   ⟨728846442469227850429244589145987824933828819519, 728846442469227850429244589145987863493844922018⟩,
   ⟨-1469089499558198378742798135747764888330146054840, -1469089499558198378742798135747764377632636406050⟩,
   ⟨-5830727143436187602072379481456802958064655228095, -5830727143436187602072379481456794504593995913929⟩,
   ⟨11821006314050534190132239127990037391410299669534, 11821006314050534190132239127990205324753645634713⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461499168718806867118407930801449513237317175257, 1461499168718806867118407930801449517643937570412⟩,
   ⟨-3798877956572158786296900492972992795580647561, -3798877956572158786296900492972964179750725608⟩,
   ⟨-2922983525790055719289572157569897461362224517993, -2922983525790055719289572157569897206299133195405⟩,
   ⟨30390946652682076392048227851262229978999801594, 30390946652682076392048227851265498549414629831⟩,
   ⟨23383690467050114561073614381529695337122521440762, 23383690467050114561073614381529749970568912166252⟩,
   ⟨-516644322101907638381727748901592079229879411078, -516644322101907638381727748900488170043041271601⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1011137530350683182654731711817158197559546439255, 1011137530350683182654731711817158199758569694808⟩,
   ⟨-1459602195144282453223149228969681495185861505528, -1459602195144282453223149228969681491884470516416⟩,
   ⟨1461499168718806867118407930801449508842136050989, 1461499168718806867118407930801449522039118694685⟩,
   ⟨-3798877956572158786296900492973010359172253247, -3798877956572158786296900492972946616159119928⟩,
   ⟨-2922983525790055719289572157569897549048968931756, -2922983525790055719289572157569897118612388781095⟩,
   ⟨30390946652682076392048227851261924625596302531, 30390946652682076392048227851265803902818119320⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013036973606749526667362049131695951868776651210, 1013036973606749526667362049131695954067800037836⟩,
   ⟨1899442186620464980535603746601524470071037448, 1899442186620464980535603746601527771462026560⟩,
   ⟨1461499168718806867118407930801449508842136050989, 1461499168718806867118407930801449522039118694685⟩,
   ⟨-3798877956572158786296900492973010359172253247, -3798877956572158786296900492972946616159119928⟩,
   ⟨-2922983525790055719289572157569897549048968931756, -2922983525790055719289572157569897118612388781095⟩,
   ⟨30390946652682076392048227851261924625596302531, 30390946652682076392048227851265803902818119320⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨3798886512132688025260674629075508618460423910, 3798886512132688025260674629075508618460686056⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨3789024874876403768315336345602443365715916449, 3789024874876403768315336345602443371432107048⟩,
   ⟨2907837317797275043418853240713222002217443024883, 2907837317797275043418853240713222006626921917185⟩,
   ⟨-11646505370688605788748674308235297799970551334538, -11646505370688605788748674308235297782355500527722⟩,
   ⟨34954672211565322981319284270088303120552230011357, 34954672211565322981319284270088303173374517669411⟩,
   ⟨-93232667363506868770282439847412021493615865339493, -93232667363506868770282439847412021352786917934539⟩,
   ⟨233111980607766183155852622309294872928938751692726, 233111980607766183155852622309294873280965390680329⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨1896974642580386431832320094920842032142626327, 1896974642580386431832320094920842036433416023⟩,
   ⟨1457702755096552301191389033004895661902865361116, 1457702755096552301191389033004895665215692305740⟩,
   ⟨-2922993400218981254292054891412951358995850124983, -2922993400218981254292054891412951332576169547948⟩,
   ⟨15195494715192143605238421151292147784222162578, 15195494715192143605238421151292339036009531046⟩,
   ⟨11691894605511236091169247952957114254905000265537, 11691894605511236091169247952957115976124754878134⟩,
   ⟨-182345389028050378387494909305796467435666385290, -182345389028050378387494909305777080696266575779⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013034504993263569086564031912079039591689065582, 1013034504993263569086564031912079041795003110831⟩,
   ⟨-1899440047730152031760195964785833282996144412, -1899440047730152031760195964785826668778210676⟩,
   ⟨-1461494231500174387173646960611501850153714073994, -1461494231500174387173646960611501810537050853263⟩,
   ⟨11396616758619984818941520658319137425049909331, 11396616758619984818941520658319392419850411118⟩,
   ⟨8768911079721180371879675795387216705856031333781, 8768911079721180371879675795387218857512366097039⟩,
   ⟨-151954442375368301995446681454534542810070082759, -151954442375368301995446681454511276793448456459⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨1316592996292592774454348848914783984374880307, 1316592996292592774454348848914784751338504315⟩,
   ⟨1013034028188144797149039027318508052439935335683, 1013034028188144797149039027318508057693391379580⟩,
   ⟨-2633181544889318222065019160816224205685527539, -2633181544889318222065019160816210457997441036⟩,
   ⟨-2026057789724545308638423380743592487387182695304, -2026057789724545308638423380743592394488033644580⟩,
   ⟨21065398986854288714611463648228473358428692937, 21065398986854288714611463648229266136263599088⟩,
   ⟨16208339118322257620574271078439190189764943582999, 16208339118322257620574271078439199168335691798437⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026069009986527138173128063824158079183378131164, 2026069009986527138173128063824158083590006221662⟩,
   ⟨-3798880095460304063520391929571666565992288824, -3798880095460304063520391929571653337556421352⟩,
   ⟨-2922988463000348774347293921223003700307428147988, -2922988463000348774347293921223003621074101706526⟩,
   ⟨22793233517239969637883041316638274850099818662, 22793233517239969637883041316638784839700822236⟩,
   ⟨17537822159442360743759351590774433411712062667562, 17537822159442360743759351590774437715024732194078⟩,
   ⟨-303908884750736603990893362909069085620140165518, -303908884750736603990893362909022553586896912918⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054251866739284399856805415722734459801657053454, 1054251866739284399856805415722734462094617395642⟩,
   ⟨1976722615279707866446171403912355199474662044, 1976722615279707866446171403912362091404058973⟩,
   ⟨1520965498732146368651545137421945005373606608811, 1520965498732146368651545137421945053269886978232⟩,
   ⟨5250512118333857224147780855904008843885375045, 5250512118333857224147780855904334424214691647⟩,
   ⟨4039944050611474133074252606081923919704411773963, 4039944050611474133074252606081927004214259690066⟩,
   ⟨15098410428069859997329104509777041408093546325, 15098410428069859997329104509810874891387941506⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨949722250473995064982360484956962278197650736, 949722250473995064982360484956962833511245418⟩,
   ⟨730752255452390808142318996721715342169544822429, 730752255452390808142318996721715347555719173714⟩,
   ⟨2211034478966918714270517946800783113554482877, 2211034478966918714270517946800803444312394658⟩,
   ⟨1701254001280795323634517057299942123806813943428, 1701254001280795323634517057299942310386205390498⟩,
   ⟨5989251799800796622092500030946144609084327416, 5989251799800796622092500030947749263528569572⟩,
   ⟨4608359946743469772694939386776486378701490529596, 4608359946743469772694939386776505316968859012914⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨1316591392124948382542583581792937199631577116, 1316591392124948382542583581792937966599846649⟩,
   ⟨1013030325274517913344812224191226635680224061888, 1013030325274517913344812224191226640947996038777⟩,
   ⟨-8331484576982740859944328184033785400220322211, -8331484576982740859944328184033757258816476572⟩,
   ⟨-6410500986573996830296242510274605136631436407840, -6410500986573996830296242510274604911185354646948⟩,
   ⟨116036858096676907479622901967445866113152944860, 116036858096676907479622901967447861562840914800⟩,
   ⟨89281796645394073387593963147312679987468543958040, 89281796645394073387593963147312701972326466766941⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013035262493150393289573194381174320782625011254, 1013035262493150393289573194381174326036084907825⟩,
   ⟨-733745774934914827299708018687496468651123530, -733745774934914827299708018687473320816727998⟩,
   ⟨-564573432642872177706138872457284675499681756671, -564573432642872177706138872457284476610069580269⟩,
   ⟨-5526637626009318123775551635813399777634807183, -5526637626009318123775551635810963621475448659⟩,
   ⟨-4252293765075284655994240569097550493978897752433, -4252293765075284655994240569097510443514961380718⟩,
   ⟨242107618935233435167190823385953664360906450139, 242107618935233435167190823386757597728090963540⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108502156839138156770190869685177659383825669758, 2108502156839138156770190869685177670318224434444⟩,
   ⟨1527197133507811580140747024242595183805708040, 1527197133507811580140747024242643378875213091⟩,
   ⟨1175088948671724228003280313719381933821120860252, 1175088948671724228003280313719382360111472654305⟩,
   ⟨16609709864235942291282021087716397895736767180, 16609709864235942291282021087721631542836141828⟩,
   ⟨12780006356407060285319646934212332107390124608554, 12780006356407060285319646934212418421544707088346⟩,
   ⟨-268905434101319421502263291129805269089734886379, -268905434101319421502263291128071410907666649031⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨1899440766307377504128532457387739701043198251, 1899440766307377504128532457387740817395273511⟩,
   ⟨1461495890199787378905155918811177975087060170157, 1461495890199787378905155918811177990310177318565⟩,
   ⟨-8844086696482969950747816299822769030585673146, -8844086696482969950747816299822660544877342600⟩,
   ⟨-6804897775094157581506358344443195137359961141767, -6804897775094157581506358344443193859365606011600⟩,
   ⟨157983239662052331930161464198432930091539952772, 157983239662052331930161464198451402025033011694⟩,
   ⟨121555519180262061671853809440420553451406162747674, 121555519180262061671853809440420907611595454306812⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨3798884022373721516758869771925494010273410206, 3798884022373721516758869771925495126625616539⟩,
   ⟨2922997527530690297108840751527460994742992713133, 2922997527530690297108840751527461009966109861541⟩,
   ⟨-8844086696482969950747816299822769030585673146, -8844086696482969950747816299822660544877342600⟩,
   ⟨-6804897775094157581506358344443195137359961141767, -6804897775094157581506358344443193859365606011600⟩,
   ⟨157983239662052331930161464198432930091539952772, 157983239662052331930161464198451402025033011694⟩,
   ⟨121555519180262061671853809440420553451406162747674, 121555519180262061671853809440420907611595454306812⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨10961262279981771886527636245372121024966752313, 10961262279981771886527636245372124269872235830⟩,
   ⟨8433988074998456362386737177248121713094066370187, 8433988074998456362386737177248121775326576777889⟩,
   ⟨-25518640036416071274209999668931147515878094084, -25518640036416071274209999668930834436897281082⟩,
   ⟨-19634784547769363577402583284785663834736070692867, -19634784547769363577402583284785660104602091909972⟩,
   ⟨455843272808030989063630415084315288836235971379, 455843272808030989063630415084368588559439056090⟩,
   ⟨350735089428094701576096078892860780050093537552765, 350735089428094701576096078892861802701740939912132⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨949722250473995064982360484956962278197650736, 949722250473995064982360484956962833511245418⟩,
   ⟨126629965365123529209445389840507851245153033015, 126629965365123529209445389840507853112881933127⟩,
   ⟨132787671152975157987367825503735047191208767, 132787671152975157987367825503736476171925911⟩,
   ⟨17705179361524705610566247446414133955608709432, 17705179361524705610566247446414137527458031949⟩,
   ⟨62616618121089738418425503945903165425844314, 62616618121089738418425503945909879270397026⟩,
   ⟨8348993692190501132743352942516818255714862967, 8348993692190501132743352942516840323600737498⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0013StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0013GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0014GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0014GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0014PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨1899443256066344012630337314537754309230211955, 1899443256066344012630337314537754309230343028⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1457707683773513925477741956702213444480153619489, 1457707683773513925477741956702213446679176875042⟩,
   ⟨-2915415367547027850955483913404426893358353750084, -2915415367547027850955483913404426888960307238978⟩,
   ⟨5830830735094055701910967826808853777920614477956, 5830830735094055701910967826808853786716707500168⟩,
   ⟨-11661661470188111403821935653617707573433415000336, -11661661470188111403821935653617707555841228955912⟩,
   ⟨23323322940376222807643871307235415111682457911824, 23323322940376222807643871307235415146866830000672⟩,
   ⟨-46646645880752445615287742614470830293733660001344, -46646645880752445615287742614470830223364915823648⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2919209321104416843681426789418496464136086162465, 2919209321104416843681426789418496466335109418018⟩,
   ⟨-2915415367547027850955483913404426893358353750084, -2915415367547027850955483913404426888960307238978⟩,
   ⟨5830830735094055701910967826808853777920614477956, 5830830735094055701910967826808853786716707500168⟩,
   ⟨-11661661470188111403821935653617707573433415000336, -11661661470188111403821935653617707555841228955912⟩,
   ⟨23323322940376222807643871307235415111682457911824, 23323322940376222807643871307235415146866830000672⟩,
   ⟨-46646645880752445615287742614470830293733660001344, -46646645880752445615287742614470830223364915823648⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1457707683773513925477741956702213446679176875042, -1457707683773513925477741956702213444480153619489⟩,
   ⟨2915415367547027850955483913404426888960307238978, 2915415367547027850955483913404426893358353750084⟩,
   ⟨-5830830735094055701910967826808853786716707500168, -5830830735094055701910967826808853777920614477956⟩,
   ⟨11661661470188111403821935653617707555841228955912, 11661661470188111403821935653617707573433415000336⟩,
   ⟨-23323322940376222807643871307235415146866830000672, -23323322940376222807643871307235415111682457911824⟩,
   ⟨46646645880752445615287742614470830223364915823648, 46646645880752445615287742614470830293733660001344⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3793953557388992725942876014069572976755667934, 3793953557388992725942876014069575175778923487⟩,
   ⟨2915415367547027850955483913404426888960307238978, 2915415367547027850955483913404426893358353750084⟩,
   ⟨-5830830735094055701910967826808853786716707500168, -5830830735094055701910967826808853777920614477956⟩,
   ⟨11661661470188111403821935653617707555841228955912, 11661661470188111403821935653617707573433415000336⟩,
   ⟨-23323322940376222807643871307235415146866830000672, -23323322940376222807643871307235415111682457911824⟩,
   ⟨46646645880752445615287742614470830223364915823648, 46646645880752445615287742614470830293733660001344⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨731700539758761691592110218231442272612756675512, 731700539758761691592110218231442273163942399468⟩,
   ⟨730749584359403433559203965400724756618658587628, 730749584359403433559203965400724758821968785206⟩,
   ⟨-1899438978286079393148450246486495298282410343, -1899438978286079393148450246486483189383276236⟩,
   ⟨-1461491762895027859644786078784948710912840881783, -1461491762895027859644786078784948622917837974719⟩,
   ⟨15195473326341038196024113925631532071078887639, 15195473326341038196024113925632332193128324312⟩,
   ⟨11691845233525057280536807190764856960471973967784, 11691845233525057280536807190764865693373742796873⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨1899442186620464980535603746601525569580808048, 1899442186620464980535603746601526671952255960⟩,
   ⟨1461499168718806867118407930801449513237317175259, 1461499168718806867118407930801449517643937570412⟩,
   ⟨-3798877956572158786296900492972988400403237605, -3798877956572158786296900492972968574928135562⟩,
   ⟨-2922983525790055719289572157569897397670751164716, -2922983525790055719289572157569897269990606548211⟩,
   ⟨30390946652682076392048227851263292428866951134, 30390946652682076392048227851264436099547471742⟩,
   ⟨23383690467050114561073614381529716202555765586603, 23383690467050114561073614381529729105135667956799⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5830830735094055701910967826808853777920614477956, 5830830735094055701910967826808853786716707500168⟩,
   ⟨-11661661470188111403821935653617707573433415000336, -11661661470188111403821935653617707555841228955912⟩,
   ⟨23323322940376222807643871307235415111682457911824, 23323322940376222807643871307235415146866830000672⟩,
   ⟨-46646645880752445615287742614470830293733660001344, -46646645880752445615287742614470830223364915823648⟩,
   ⟨93293291761504891230575485228941660446729831647296, 93293291761504891230575485228941660587467320002688⟩,
   ⟨-186586583523009782461150970457883321174934640005376, -186586583523009782461150970457883320893459663294592⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5830840583925714838523884752588801998161773896847, 5830840583925714838523884752588802006946449905367⟩,
   ⟨-11646525051285191979369831852681222162445361949396, -11646525051285191979369831852681222136102750937530⟩,
   ⟨34924438734952656513657391757107180988569774794213, 34924438734952656513657391757107181076348032797243⟩,
   ⟨-116374431999434403246985695721193309158525301188294, -116374431999434403246985695721193308842596641265036⟩,
   ⟨418851082116985167372655040270302405147021649236503, 418851082116985167372655040270302406340367544751823⟩,
   ⟨-1582111036706435778260044675852267964774002859004596, -1582111036706435778260044675852267960141356765298722⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨366325747579059974812508235531079893752241657741, 366325747579059974812508235531079894304143730821⟩,
   ⟨731699303848546473255778190523968000412366052594, 731699303848546473255778190523968004272094163529⟩,
   ⟨728846442469227850429244589145987824933828819519, 728846442469227850429244589145987863493844922018⟩,
   ⟨-1469089499558198378742798135747764888330146054840, -1469089499558198378742798135747764377632636406050⟩,
   ⟨-5830727143436187602072379481456802958064655228095, -5830727143436187602072379481456794504593995913929⟩,
   ⟨11821006314050534190132239127990037391410299669534, 11821006314050534190132239127990205324753645634713⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461499168718806867118407930801449513237317175257, 1461499168718806867118407930801449517643937570412⟩,
   ⟨-3798877956572158786296900492972992795580647561, -3798877956572158786296900492972964179750725608⟩,
   ⟨-2922983525790055719289572157569897461362224517993, -2922983525790055719289572157569897206299133195405⟩,
   ⟨30390946652682076392048227851262229978999801594, 30390946652682076392048227851265498549414629831⟩,
   ⟨23383690467050114561073614381529695337122521440762, 23383690467050114561073614381529749970568912166252⟩,
   ⟨-516644322101907638381727748901592079229879411078, -516644322101907638381727748900488170043041271601⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1011137530350683182654731711817158197559546439255, 1011137530350683182654731711817158199758569694808⟩,
   ⟨-1459602195144282453223149228969681495185861505528, -1459602195144282453223149228969681491884470516416⟩,
   ⟨1461499168718806867118407930801449508842136050989, 1461499168718806867118407930801449522039118694685⟩,
   ⟨-3798877956572158786296900492973010359172253247, -3798877956572158786296900492972946616159119928⟩,
   ⟨-2922983525790055719289572157569897549048968931756, -2922983525790055719289572157569897118612388781095⟩,
   ⟨30390946652682076392048227851261924625596302531, 30390946652682076392048227851265803902818119320⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013036973606749526667362049131695951868776651210, 1013036973606749526667362049131695954067800037836⟩,
   ⟨1899442186620464980535603746601524470071037448, 1899442186620464980535603746601527771462026560⟩,
   ⟨1461499168718806867118407930801449508842136050989, 1461499168718806867118407930801449522039118694685⟩,
   ⟨-3798877956572158786296900492973010359172253247, -3798877956572158786296900492972946616159119928⟩,
   ⟨-2922983525790055719289572157569897549048968931756, -2922983525790055719289572157569897118612388781095⟩,
   ⟨30390946652682076392048227851261924625596302531, 30390946652682076392048227851265803902818119320⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨3798886512132688025260674629075508618460423910, 3798886512132688025260674629075508618460686056⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨3789024874876403768315336345602443365715916449, 3789024874876403768315336345602443371432107048⟩,
   ⟨2907837317797275043418853240713222002217443024883, 2907837317797275043418853240713222006626921917185⟩,
   ⟨-11646505370688605788748674308235297799970551334538, -11646505370688605788748674308235297782355500527722⟩,
   ⟨34954672211565322981319284270088303120552230011357, 34954672211565322981319284270088303173374517669411⟩,
   ⟨-93232667363506868770282439847412021493615865339493, -93232667363506868770282439847412021352786917934539⟩,
   ⟨233111980607766183155852622309294872928938751692726, 233111980607766183155852622309294873280965390680329⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨1896974642580386431832320094920842032142626327, 1896974642580386431832320094920842036433416023⟩,
   ⟨1457702755096552301191389033004895661902865361116, 1457702755096552301191389033004895665215692305740⟩,
   ⟨-2922993400218981254292054891412951358995850124983, -2922993400218981254292054891412951332576169547948⟩,
   ⟨15195494715192143605238421151292147784222162578, 15195494715192143605238421151292339036009531046⟩,
   ⟨11691894605511236091169247952957114254905000265537, 11691894605511236091169247952957115976124754878134⟩,
   ⟨-182345389028050378387494909305796467435666385290, -182345389028050378387494909305777080696266575779⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013034504993263569086564031912079039591689065582, 1013034504993263569086564031912079041795003110831⟩,
   ⟨-1899440047730152031760195964785833282996144412, -1899440047730152031760195964785826668778210676⟩,
   ⟨-1461494231500174387173646960611501850153714073994, -1461494231500174387173646960611501810537050853263⟩,
   ⟨11396616758619984818941520658319137425049909331, 11396616758619984818941520658319392419850411118⟩,
   ⟨8768911079721180371879675795387216705856031333781, 8768911079721180371879675795387218857512366097039⟩,
   ⟨-151954442375368301995446681454534542810070082759, -151954442375368301995446681454511276793448456459⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨1316592996292592774454348848914783984374880307, 1316592996292592774454348848914784751338504315⟩,
   ⟨1013034028188144797149039027318508052439935335683, 1013034028188144797149039027318508057693391379580⟩,
   ⟨-2633181544889318222065019160816224205685527539, -2633181544889318222065019160816210457997441036⟩,
   ⟨-2026057789724545308638423380743592487387182695304, -2026057789724545308638423380743592394488033644580⟩,
   ⟨21065398986854288714611463648228473358428692937, 21065398986854288714611463648229266136263599088⟩,
   ⟨16208339118322257620574271078439190189764943582999, 16208339118322257620574271078439199168335691798437⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026069009986527138173128063824158079183378131164, 2026069009986527138173128063824158083590006221662⟩,
   ⟨-3798880095460304063520391929571666565992288824, -3798880095460304063520391929571653337556421352⟩,
   ⟨-2922988463000348774347293921223003700307428147988, -2922988463000348774347293921223003621074101706526⟩,
   ⟨22793233517239969637883041316638274850099818662, 22793233517239969637883041316638784839700822236⟩,
   ⟨17537822159442360743759351590774433411712062667562, 17537822159442360743759351590774437715024732194078⟩,
   ⟨-303908884750736603990893362909069085620140165518, -303908884750736603990893362909022553586896912918⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054251866739284399856805415722734459801657053454, 1054251866739284399856805415722734462094617395642⟩,
   ⟨1976722615279707866446171403912355199474662044, 1976722615279707866446171403912362091404058973⟩,
   ⟨1520965498732146368651545137421945005373606608811, 1520965498732146368651545137421945053269886978232⟩,
   ⟨5250512118333857224147780855904008843885375045, 5250512118333857224147780855904334424214691647⟩,
   ⟨4039944050611474133074252606081923919704411773963, 4039944050611474133074252606081927004214259690066⟩,
   ⟨15098410428069859997329104509777041408093546325, 15098410428069859997329104509810874891387941506⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨949722250473995064982360484956962278197650736, 949722250473995064982360484956962833511245418⟩,
   ⟨730752255452390808142318996721715342169544822429, 730752255452390808142318996721715347555719173714⟩,
   ⟨2211034478966918714270517946800783113554482877, 2211034478966918714270517946800803444312394658⟩,
   ⟨1701254001280795323634517057299942123806813943428, 1701254001280795323634517057299942310386205390498⟩,
   ⟨5989251799800796622092500030946144609084327416, 5989251799800796622092500030947749263528569572⟩,
   ⟨4608359946743469772694939386776486378701490529596, 4608359946743469772694939386776505316968859012914⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨1316591392124948382542583581792937199631577116, 1316591392124948382542583581792937966599846649⟩,
   ⟨1013030325274517913344812224191226635680224061888, 1013030325274517913344812224191226640947996038777⟩,
   ⟨-8331484576982740859944328184033785400220322211, -8331484576982740859944328184033757258816476572⟩,
   ⟨-6410500986573996830296242510274605136631436407840, -6410500986573996830296242510274604911185354646948⟩,
   ⟨116036858096676907479622901967445866113152944860, 116036858096676907479622901967447861562840914800⟩,
   ⟨89281796645394073387593963147312679987468543958040, 89281796645394073387593963147312701972326466766941⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013035262493150393289573194381174320782625011254, 1013035262493150393289573194381174326036084907825⟩,
   ⟨-733745774934914827299708018687496468651123530, -733745774934914827299708018687473320816727998⟩,
   ⟨-564573432642872177706138872457284675499681756671, -564573432642872177706138872457284476610069580269⟩,
   ⟨-5526637626009318123775551635813399777634807183, -5526637626009318123775551635810963621475448659⟩,
   ⟨-4252293765075284655994240569097550493978897752433, -4252293765075284655994240569097510443514961380718⟩,
   ⟨242107618935233435167190823385953664360906450139, 242107618935233435167190823386757597728090963540⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108502156839138156770190869685177659383825669758, 2108502156839138156770190869685177670318224434444⟩,
   ⟨1527197133507811580140747024242595183805708040, 1527197133507811580140747024242643378875213091⟩,
   ⟨1175088948671724228003280313719381933821120860252, 1175088948671724228003280313719382360111472654305⟩,
   ⟨16609709864235942291282021087716397895736767180, 16609709864235942291282021087721631542836141828⟩,
   ⟨12780006356407060285319646934212332107390124608554, 12780006356407060285319646934212418421544707088346⟩,
   ⟨-268905434101319421502263291129805269089734886379, -268905434101319421502263291128071410907666649031⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨1899440766307377504128532457387739701043198251, 1899440766307377504128532457387740817395273511⟩,
   ⟨1461495890199787378905155918811177975087060170157, 1461495890199787378905155918811177990310177318565⟩,
   ⟨-8844086696482969950747816299822769030585673146, -8844086696482969950747816299822660544877342600⟩,
   ⟨-6804897775094157581506358344443195137359961141767, -6804897775094157581506358344443193859365606011600⟩,
   ⟨157983239662052331930161464198432930091539952772, 157983239662052331930161464198451402025033011694⟩,
   ⟨121555519180262061671853809440420553451406162747674, 121555519180262061671853809440420907611595454306812⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨3798884022373721516758869771925494010273410206, 3798884022373721516758869771925495126625616539⟩,
   ⟨2922997527530690297108840751527460994742992713133, 2922997527530690297108840751527461009966109861541⟩,
   ⟨-8844086696482969950747816299822769030585673146, -8844086696482969950747816299822660544877342600⟩,
   ⟨-6804897775094157581506358344443195137359961141767, -6804897775094157581506358344443193859365606011600⟩,
   ⟨157983239662052331930161464198432930091539952772, 157983239662052331930161464198451402025033011694⟩,
   ⟨121555519180262061671853809440420553451406162747674, 121555519180262061671853809440420907611595454306812⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨10961262279981771886527636245372121024966752313, 10961262279981771886527636245372124269872235830⟩,
   ⟨8433988074998456362386737177248121713094066370187, 8433988074998456362386737177248121775326576777889⟩,
   ⟨-25518640036416071274209999668931147515878094084, -25518640036416071274209999668930834436897281082⟩,
   ⟨-19634784547769363577402583284785663834736070692867, -19634784547769363577402583284785660104602091909972⟩,
   ⟨455843272808030989063630415084315288836235971379, 455843272808030989063630415084368588559439056090⟩,
   ⟨350735089428094701576096078892860780050093537552765, 350735089428094701576096078892861802701740939912132⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨949722250473995064982360484956962278197650736, 949722250473995064982360484956962833511245418⟩,
   ⟨126629965365123529209445389840507851245153033015, 126629965365123529209445389840507853112881933127⟩,
   ⟨132787671152975157987367825503735047191208767, 132787671152975157987367825503736476171925911⟩,
   ⟨17705179361524705610566247446414133955608709432, 17705179361524705610566247446414137527458031949⟩,
   ⟨62616618121089738418425503945903165425844314, 62616618121089738418425503945909879270397026⟩,
   ⟨8348993692190501132743352942516818255714862967, 8348993692190501132743352942516840323600737498⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0014StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0014GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0015GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0015GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0015PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨4432047174048269527644776165804031130864610368, 4432047174048269527644776165804031130864741441⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1452664369350591901250217311774540048662792202314, 1452664369350591901250217311774540050861815457867⟩,
   ⟨-2905328738701183802500434623549080101723630915734, -2905328738701183802500434623549080097325584404628⟩,
   ⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2914166006681494819453902144490823068318724745290, 2914166006681494819453902144490823070517748000843⟩,
   ⟨-2905328738701183802500434623549080101723630915734, -2905328738701183802500434623549080097325584404628⟩,
   ⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1452664369350591901250217311774540050861815457867, -1452664369350591901250217311774540048662792202314⟩,
   ⟨2905328738701183802500434623549080097325584404628, 2905328738701183802500434623549080101723630915734⟩,
   ⟨-5810657477402367605000869247098160203447261831468, -5810657477402367605000869247098160194651168809256⟩,
   ⟨11621314954804735210001738494196320389302337618512, 11621314954804735210001738494196320406894523662936⟩,
   ⟨-23242629909609470420003476988392640813789047325872, -23242629909609470420003476988392640778604675237024⟩,
   ⟨46485259819218940840006953976785281557209350474048, 46485259819218940840006953976785281627578094651744⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨8837267980311016953467520941742968794117085109, 8837267980311016953467520941742970993140340662⟩,
   ⟨2905328738701183802500434623549080097325584404628, 2905328738701183802500434623549080101723630915734⟩,
   ⟨-5810657477402367605000869247098160203447261831468, -5810657477402367605000869247098160194651168809256⟩,
   ⟨11621314954804735210001738494196320389302337618512, 11621314954804735210001738494196320406894523662936⟩,
   ⟨-23242629909609470420003476988392640813789047325872, -23242629909609470420003476988392640778604675237024⟩,
   ⟨46485259819218940840006953976785281557209350474048, 46485259819218940840006953976785281627578094651744⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732966835459474844068944539400417960471577297066, 732966835459474844068944539400417961024672458094⟩,
   ⟨730744098549228583015715606743482241962158623375, 730744098549228583015715606743482244171184722726⟩,
   ⟨-4431992830267162163059527575029509575009018245, -4431992830267162163059527575029497447139494592⟩,
   ⟨-1461447876771916308742275629481501399426066539811, -1461447876771916308742275629481501311386326796832⟩,
   ⟨35455453553279794689427642435122216197774916317, 35455453553279794689427642435123015882717733672⟩,
   ⟨11691099177672699968810214078521691172883847834939, 11691099177672699968810214078521699891827607409534⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨4432033588046769934204246084552901287222051157, 4432033588046769934204246084552902393412373211⟩,
   ⟨1461488197098457166031431213486964483924317246753, 1461488197098457166031431213486964488342369445448⟩,
   ⟨-8863985660534324326119055150059016957683525184, -8863985660534324326119055150058997086613500495⟩,
   ⟨-2922895753543832617484551258963002774743061309587, -2922895753543832617484551258963002646881725363642⟩,
   ⟨70910907106559589378855284870244660132811488205, 70910907106559589378855284870245804028173810870⟩,
   ⟨23382198355345399937620428157043384620218281456178, 23382198355345399937620428157043397509204629044174⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩,
   ⟨92970519638437881680013907953570563114418700948096, 92970519638437881680013907953570563255156189303488⟩,
   ⟨-185941039276875763360027815907141126510312378606976, -185941039276875763360027815907141126228837401896192⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5810710913747124944549651419447906622553342564299, 5810710913747124944549651419447906631322841900528⟩,
   ⟨-11586179628262520500382997099828334243220375598738, -11586179628262520500382997099828334216938471276036⟩,
   ⟨34723403558245346791530249905117016478451547485637, 34723403558245346791530249905117016565986978732015⟩,
   ⟨-115650984323371916746117522632075425450158867602180, -115650984323371916746117522632075425135201514705530⟩,
   ⟨416118677474268726144463136551516418983596708348075, 416118677474268726144463136551516420173057375756968⟩,
   ⟨-1571504190258637022897838638252495117437073313724376, -1571504190258637022897838638252495112819968132444212⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨367594786184860552561086736028676838937402824350, 367594786184860552561086736028676839492175257759⟩,
   ⟨732960094964362164097245370530996992884711181181, 732960094964362164097245370530996996759706421332⟩,
   ⟨726291945555690992208078287165721154860697372096, 726291945555690992208078287165721193523350783326⟩,
   ⟨-1479175603548556206086989450699062919121756008962, -1479175603548556206086989450699062407730883653933⟩,
   ⟨-5810094135283070189715679396825729377097792480795, -5810094135283070189715679396825720923177442460572⟩,
   ⟨11992464908421183182740211608502358951428614031149, 11992464908421183182740211608502526674941518443917⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461488197098457166031431213486964483924317246751, 1461488197098457166031431213486964488342369445447⟩,
   ⟨-8863985660534324326119055150059021349000847022, -8863985660534324326119055150058992695296178683⟩,
   ⟨-2922895753543832617484551258963002838327047168981, -2922895753543832617484551258963002583297739504344⟩,
   ⟨70910907106559589378855284870243600194070585429, 70910907106559589378855284870246863966914708940⟩,
   ⟨23382198355345399937620428157043363823768807736807, 23382198355345399937620428157043418305654102932555⟩,
   ⟨-1205462922993932855719990119923538837765319099007, -1205462922993932855719990119922439408869411527636⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1008610412272733567070593870872814919869682069664, 1008610412272733567070593870872814922068705325217⟩,
   ⟨-1457069603742856148269480586631730119468212008290, -1457069603742856148269480586631730116163018653294⟩,
   ⟨1461488197098457166031431213486964479532979702513, 1461488197098457166031431213486964492733706989687⟩,
   ⟨-8863985660534324326119055150059038874420783811, -8863985660534324326119055150058975169876241873⟩,
   ⟨-2922895753543832617484551258963002925648768510430, -2922895753543832617484551258963002495976018162741⟩,
   ⟨70910907106559589378855284870243298171103995214, 70910907106559589378855284870247165989881302958⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013042459446781836598238647038618951000546680032, 1013042459446781836598238647038618953199570066658⟩,
   ⟨4432033588046769934204246084552900187720534686, 4432033588046769934204246084552903492913889682⟩,
   ⟨1461488197098457166031431213486964479532979702513, 1461488197098457166031431213486964492733706989687⟩,
   ⟨-8863985660534324326119055150059038874420783811, -8863985660534324326119055150058975169876241873⟩,
   ⟨-2922895753543832617484551258963002925648768510430, -2922895753543832617484551258963002495976018162741⟩,
   ⟨70910907106559589378855284870243298171103995214, 70910907106559589378855284870247165989881302958⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨8864094348096539055289552331608062261729220736, 8864094348096539055289552331608062261729482882⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨8810495792230430583996800065075990662720253411, 8810495792230430583996800065075990676057720797⟩,
   ⟨2887707747116722941332441023418928115973468963034, 2887707747116722941332441023418928120398190408911⟩,
   ⟨-11586072971635813487665751293936016444243642649289, -11586072971635813487665751293936016426598106735324⟩,
   ⟨34793460898076362185333241082068353242498551089161, 34793460898076362185333241082068353295381808961514⟩,
   ⟨-92829551705762194790669959152529347404552665248900, -92829551705762194790669959152529347263601777415347⟩,
   ⟨232144363230743330421346872281843976084412905304743, 232144363230743330421346872281843976436683425149544⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨4418606900402690112352105789787325213058437751, 4418606900402690112352105789787325223081665559⟩,
   ⟨1452637597326712425831212391237869855436739162058, 1452637597326712425831212391237869858768627422544⟩,
   ⟨-2922949513896821530479419821052529082063644322445, -2922949513896821530479419821052529055602211839667⟩,
   ⟨35455725268712037531765014203345594015342870300, 35455725268712037531765014203345785181684020631⟩,
   ⟨11691367974740941064868663038304167230909607283494, 11691367974740941064868663038304168948369765436401⟩,
   ⟨-425461747332507530080414671061717681725015800271, -425461747332507530080414671061698365134348485197⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013029019173136257182945976662602245082740507415, 1013029019173136257182945976662602247291786990776⟩,
   ⟨-4432006416143722438268195393860264031472846232, -4432006416143722438268195393860257394391230750⟩,
   ⟨-1461461316798364364447988607565564602530664619932, -1461461316798364364447988607565564562868504849980⟩,
   ⟨26591739608177713205645959053286555140922086489, 26591739608177713205645959053286810011807778758⟩,
   ⟨8768472221197108447384111779341164305260838773064, 8768472221197108447384111779341166452393747273660⟩,
   ⟨-354550840225947940701559386191474383553911805057, -354550840225947940701559386191451199144467182239⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3072051585701596706808872791108439333462739790, 3072051585701596706808872791108440106884025656⟩,
   ⟨1013026423240433227719406659210676427881362027508, 1013026423240433227719406659210676433142725485540⟩,
   ⟨-6144046669123151393212624303142428212549485031, -6144046669123151393212624303142414425636279418⟩,
   ⟨-2025996950639544352313850594809509851933875240103, -2025996950639544352313850594809509758909265995234⟩,
   ⟨49151695331859968700750605744156539127354371408, 49151695331859968700750605744157332121894495477⟩,
   ⟨16207304865301054185672751681403318838756218222757, 16207304865301054185672751681403327807902387186960⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026058038346272514365891953325204490165481014830, 2026058038346272514365891953325204494583573981552⟩,
   ⟨-8864012832287444876536390787720528062945692464, -8864012832287444876536390787720514788782461500⟩,
   ⟨-2922922633596728728895977215131129205061329239864, -2922922633596728728895977215131129125737009699960⟩,
   ⟨53183479216355426411291918106573110281844172978, 53183479216355426411291918106573620023615557516⟩,
   ⟨17536944442394216894768223558682328610521677546128, 17536944442394216894768223558682332904787494547320⟩,
   ⟨-709101680451895881403118772382948767107823610114, -709101680451895881403118772382902398288934364478⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054257575792036447495006725271995438108165491024, 1054257575792036447495006725271995440407116405838⟩,
   ⟨4612381532754356182049742886291375590478682018, 4612381532754356182049742886291382517794061799⟩,
   ⟨1520980662951213887539816428495391202698847008625, 1520980662951213887539816428495391250729560465588⟩,
   ⟨12251274707922461985046496241121292771063839230, 12251274707922461985046496241121619271169823467⟩,
   ⟨4039987656965937276141588236698124812490751651809, 4039987656965937276141588236698127901424155699901⟩,
   ⟨35229881169160705361391263356189127259187129407, 35229881169160705361391263356222983923705074203⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨2216031494405062752508497619575344887591657153, 2216031494405062752508497619575345450333240672⟩,
   ⟨730758641230949245924073005866500360178179100662, 730758641230949245924073005866500365583974407022⟩,
   ⟨5159112963951755155733510886673696771294920908, 5159112963951755155733510886673717268457096354⟩,
   ⟨1701271299090202638490222947537057671540755860439, 1701271299090202638490222947537057859044456654650⟩,
   ⟨13975021569952707808520703419710272363178803552, 13975021569952707808520703419711885403980784883⟩,
   ⟨4608419299961120060495352122370001824709232543618, 4608419299961120060495352122370020831837225637959⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3072031206780558049127021368370408476218695460, 3072031206780558049127021368370409249665290598⟩,
   ⟨1013006263025663507566285128056668557845118515545, 1013006263025663507566285128056668563139966404432⟩,
   ⟨-19439848544091577363064335565327144283006266190, -19439848544091577363064335565327115968850862486⟩,
   ⟨-6410165861538449246924091535764809883486675270253, -6410165861538449246924091535764809657108865540066⟩,
   ⟨270745114576272462809589920379253191653171583895, 270745114576272462809589920379255192898699650808⟩,
   ⟨89273543274863423554384306293082501043088598184224, 89273543274863423554384306293082523060830605944772⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013033143325756309149727733978068461295609119232, 1013033143325756309149727733978068466556993023032⟩,
   ⟨-1712094596448188483537431662099466168344241519, -1712094596448188483537431662099442975080047615⟩,
   ⟨-564589393885173417024531015386647201785069949337, -564589393885173417024531015386647002780671487365⟩,
   ⟨-12894818543115888513114180941964584232004549749, -12894818543115888513114180941962149753517911390⟩,
   ⟨-4251594544358857111163726330284692234218123645183, -4251594544358857111163726330284652265279650350850⟩,
   ⟨564888796082169251791165846680904505391179251353, 564888796082169251791165846681705769680203527223⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108506567621796718558678379524329774465166048588, 2108506567621796718558678379524329785416103428112⟩,
   ⟨3563518849096486418568061931465055220460039351, 3563518849096486418568061931465103531463762478⟩,
   ⟨1175136919282828557301909706713512770389759583068, 1175136919282828557301909706713513197126474808429⟩,
   ⟨38755317528568187924353410762939106746247959560, 38755317528568187924353410762944339913358403268⟩,
   ⟨12779229747488392007337929737251823165483434960211, 12779229747488392007337929737251909356071675209382⟩,
   ⟨-627405053349202334927841138810676930461046576513, -627405053349202334927841138808947735582306231168⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨4432015544823747344792586635355455626083042929, 4432015544823747344792586635355456764952001001⟩,
   ⟨1461470347562211001295325898301966062640113123257, 1461470347562211001295325898301966077972808092558⟩,
   ⟨-20635801182202413106903140272200161142480304420, -20635801182202413106903140272200051631992921925⟩,
   ⟨-6804441508924516936735345023571718818435998372264, -6804441508924516936735345023571717530534307112688⟩,
   ⟨368611063248632116416029443291967759925022186370, 368611063248632116416029443291986367074043331088⟩,
   ⟨121538138339702979192258419718343542677269055509978, 121538138339702979192258419718343898992496337694387⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨8864062718872016872437362801159486756947653297, 8864062718872016872437362801159487895816742442⟩,
   ⟨2922971984893113919499010731018249082296045666233, 2922971984893113919499010731018249097628740635534⟩,
   ⟨-20635801182202413106903140272200161142480304420, -20635801182202413106903140272200051631992921925⟩,
   ⟨-6804441508924516936735345023571718818435998372264, -6804441508924516936735345023571717530534307112688⟩,
   ⟨368611063248632116416029443291967759925022186370, 368611063248632116416029443291986367074043331088⟩,
   ⟨121538138339702979192258419718343542677269055509978, 121538138339702979192258419718343898992496337694387⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨25576278653290801068564484572534951173178482847, 25576278653290801068564484572534954514779156158⟩,
   ⟨8433914374525331034248733813007775839547330741177, 8433914374525331034248733813007775902095855922917⟩,
   ⟨-59542336060668059595785538615968330763643121054, -59542336060668059595785538615968014653918865998⟩,
   ⟨-19633468041888831655957843959201495907483665007312, -19633468041888831655957843959201492148766014593632⟩,
   ⟨1063586705931219175828353935967259045607470201994, 1063586705931219175828353935967312736799461541812⟩,
   ⟨350684938923132561473077375896348019888618937927828, 350684938923132561473077375896349048758282721275202⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨2216031494405062752508497619575344887591657153, 2216031494405062752508497619575345450333240672⟩,
   ⟨126632178514718030923125166737428383839271906335, 126632178514718030923125166737428385715178394759⟩,
   ⟨309843987121568699484257837874234365890079494, 309843987121568699484257837874235813062452185⟩,
   ⟨17706222987281792287792134564265096069608050215, 17706222987281792287792134564265099670368624518⟩,
   ⟨146109769710439925921990774554117754074375165, 146109769710439925921990774554124544852966631⟩,
   ⟨8349735541304469347322506340359990025433997372, 8349735541304469347322506340360012316988034835⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0015StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0015GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0016GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0016GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0016PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨4432047174048269527644776165804031130864610368, 4432047174048269527644776165804031130864741441⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1452664369350591901250217311774540048662792202314, 1452664369350591901250217311774540050861815457867⟩,
   ⟨-2905328738701183802500434623549080101723630915734, -2905328738701183802500434623549080097325584404628⟩,
   ⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2914166006681494819453902144490823068318724745290, 2914166006681494819453902144490823070517748000843⟩,
   ⟨-2905328738701183802500434623549080101723630915734, -2905328738701183802500434623549080097325584404628⟩,
   ⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1452664369350591901250217311774540050861815457867, -1452664369350591901250217311774540048662792202314⟩,
   ⟨2905328738701183802500434623549080097325584404628, 2905328738701183802500434623549080101723630915734⟩,
   ⟨-5810657477402367605000869247098160203447261831468, -5810657477402367605000869247098160194651168809256⟩,
   ⟨11621314954804735210001738494196320389302337618512, 11621314954804735210001738494196320406894523662936⟩,
   ⟨-23242629909609470420003476988392640813789047325872, -23242629909609470420003476988392640778604675237024⟩,
   ⟨46485259819218940840006953976785281557209350474048, 46485259819218940840006953976785281627578094651744⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨8837267980311016953467520941742968794117085109, 8837267980311016953467520941742970993140340662⟩,
   ⟨2905328738701183802500434623549080097325584404628, 2905328738701183802500434623549080101723630915734⟩,
   ⟨-5810657477402367605000869247098160203447261831468, -5810657477402367605000869247098160194651168809256⟩,
   ⟨11621314954804735210001738494196320389302337618512, 11621314954804735210001738494196320406894523662936⟩,
   ⟨-23242629909609470420003476988392640813789047325872, -23242629909609470420003476988392640778604675237024⟩,
   ⟨46485259819218940840006953976785281557209350474048, 46485259819218940840006953976785281627578094651744⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732966835459474844068944539400417960471577297066, 732966835459474844068944539400417961024672458094⟩,
   ⟨730744098549228583015715606743482241962158623375, 730744098549228583015715606743482244171184722726⟩,
   ⟨-4431992830267162163059527575029509575009018245, -4431992830267162163059527575029497447139494592⟩,
   ⟨-1461447876771916308742275629481501399426066539811, -1461447876771916308742275629481501311386326796832⟩,
   ⟨35455453553279794689427642435122216197774916317, 35455453553279794689427642435123015882717733672⟩,
   ⟨11691099177672699968810214078521691172883847834939, 11691099177672699968810214078521699891827607409534⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨4432033588046769934204246084552901287222051157, 4432033588046769934204246084552902393412373211⟩,
   ⟨1461488197098457166031431213486964483924317246753, 1461488197098457166031431213486964488342369445448⟩,
   ⟨-8863985660534324326119055150059016957683525184, -8863985660534324326119055150058997086613500495⟩,
   ⟨-2922895753543832617484551258963002774743061309587, -2922895753543832617484551258963002646881725363642⟩,
   ⟨70910907106559589378855284870244660132811488205, 70910907106559589378855284870245804028173810870⟩,
   ⟨23382198355345399937620428157043384620218281456178, 23382198355345399937620428157043397509204629044174⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5810657477402367605000869247098160194651168809256, 5810657477402367605000869247098160203447261831468⟩,
   ⟨-11621314954804735210001738494196320406894523662936, -11621314954804735210001738494196320389302337618512⟩,
   ⟨23242629909609470420003476988392640778604675237024, 23242629909609470420003476988392640813789047325872⟩,
   ⟨-46485259819218940840006953976785281627578094651744, -46485259819218940840006953976785281557209350474048⟩,
   ⟨92970519638437881680013907953570563114418700948096, 92970519638437881680013907953570563255156189303488⟩,
   ⟨-185941039276875763360027815907141126510312378606976, -185941039276875763360027815907141126228837401896192⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5810710913747124944549651419447906622553342564299, 5810710913747124944549651419447906631322841900528⟩,
   ⟨-11586179628262520500382997099828334243220375598738, -11586179628262520500382997099828334216938471276036⟩,
   ⟨34723403558245346791530249905117016478451547485637, 34723403558245346791530249905117016565986978732015⟩,
   ⟨-115650984323371916746117522632075425450158867602180, -115650984323371916746117522632075425135201514705530⟩,
   ⟨416118677474268726144463136551516418983596708348075, 416118677474268726144463136551516420173057375756968⟩,
   ⟨-1571504190258637022897838638252495117437073313724376, -1571504190258637022897838638252495112819968132444212⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨367594786184860552561086736028676838937402824350, 367594786184860552561086736028676839492175257759⟩,
   ⟨732960094964362164097245370530996992884711181181, 732960094964362164097245370530996996759706421332⟩,
   ⟨726291945555690992208078287165721154860697372096, 726291945555690992208078287165721193523350783326⟩,
   ⟨-1479175603548556206086989450699062919121756008962, -1479175603548556206086989450699062407730883653933⟩,
   ⟨-5810094135283070189715679396825729377097792480795, -5810094135283070189715679396825720923177442460572⟩,
   ⟨11992464908421183182740211608502358951428614031149, 11992464908421183182740211608502526674941518443917⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461488197098457166031431213486964483924317246751, 1461488197098457166031431213486964488342369445447⟩,
   ⟨-8863985660534324326119055150059021349000847022, -8863985660534324326119055150058992695296178683⟩,
   ⟨-2922895753543832617484551258963002838327047168981, -2922895753543832617484551258963002583297739504344⟩,
   ⟨70910907106559589378855284870243600194070585429, 70910907106559589378855284870246863966914708940⟩,
   ⟨23382198355345399937620428157043363823768807736807, 23382198355345399937620428157043418305654102932555⟩,
   ⟨-1205462922993932855719990119923538837765319099007, -1205462922993932855719990119922439408869411527636⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1008610412272733567070593870872814919869682069664, 1008610412272733567070593870872814922068705325217⟩,
   ⟨-1457069603742856148269480586631730119468212008290, -1457069603742856148269480586631730116163018653294⟩,
   ⟨1461488197098457166031431213486964479532979702513, 1461488197098457166031431213486964492733706989687⟩,
   ⟨-8863985660534324326119055150059038874420783811, -8863985660534324326119055150058975169876241873⟩,
   ⟨-2922895753543832617484551258963002925648768510430, -2922895753543832617484551258963002495976018162741⟩,
   ⟨70910907106559589378855284870243298171103995214, 70910907106559589378855284870247165989881302958⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013042459446781836598238647038618951000546680032, 1013042459446781836598238647038618953199570066658⟩,
   ⟨4432033588046769934204246084552900187720534686, 4432033588046769934204246084552903492913889682⟩,
   ⟨1461488197098457166031431213486964479532979702513, 1461488197098457166031431213486964492733706989687⟩,
   ⟨-8863985660534324326119055150059038874420783811, -8863985660534324326119055150058975169876241873⟩,
   ⟨-2922895753543832617484551258963002925648768510430, -2922895753543832617484551258963002495976018162741⟩,
   ⟨70910907106559589378855284870243298171103995214, 70910907106559589378855284870247165989881302958⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨8864094348096539055289552331608062261729220736, 8864094348096539055289552331608062261729482882⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨8810495792230430583996800065075990662720253411, 8810495792230430583996800065075990676057720797⟩,
   ⟨2887707747116722941332441023418928115973468963034, 2887707747116722941332441023418928120398190408911⟩,
   ⟨-11586072971635813487665751293936016444243642649289, -11586072971635813487665751293936016426598106735324⟩,
   ⟨34793460898076362185333241082068353242498551089161, 34793460898076362185333241082068353295381808961514⟩,
   ⟨-92829551705762194790669959152529347404552665248900, -92829551705762194790669959152529347263601777415347⟩,
   ⟨232144363230743330421346872281843976084412905304743, 232144363230743330421346872281843976436683425149544⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨4418606900402690112352105789787325213058437751, 4418606900402690112352105789787325223081665559⟩,
   ⟨1452637597326712425831212391237869855436739162058, 1452637597326712425831212391237869858768627422544⟩,
   ⟨-2922949513896821530479419821052529082063644322445, -2922949513896821530479419821052529055602211839667⟩,
   ⟨35455725268712037531765014203345594015342870300, 35455725268712037531765014203345785181684020631⟩,
   ⟨11691367974740941064868663038304167230909607283494, 11691367974740941064868663038304168948369765436401⟩,
   ⟨-425461747332507530080414671061717681725015800271, -425461747332507530080414671061698365134348485197⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013029019173136257182945976662602245082740507415, 1013029019173136257182945976662602247291786990776⟩,
   ⟨-4432006416143722438268195393860264031472846232, -4432006416143722438268195393860257394391230750⟩,
   ⟨-1461461316798364364447988607565564602530664619932, -1461461316798364364447988607565564562868504849980⟩,
   ⟨26591739608177713205645959053286555140922086489, 26591739608177713205645959053286810011807778758⟩,
   ⟨8768472221197108447384111779341164305260838773064, 8768472221197108447384111779341166452393747273660⟩,
   ⟨-354550840225947940701559386191474383553911805057, -354550840225947940701559386191451199144467182239⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3072051585701596706808872791108439333462739790, 3072051585701596706808872791108440106884025656⟩,
   ⟨1013026423240433227719406659210676427881362027508, 1013026423240433227719406659210676433142725485540⟩,
   ⟨-6144046669123151393212624303142428212549485031, -6144046669123151393212624303142414425636279418⟩,
   ⟨-2025996950639544352313850594809509851933875240103, -2025996950639544352313850594809509758909265995234⟩,
   ⟨49151695331859968700750605744156539127354371408, 49151695331859968700750605744157332121894495477⟩,
   ⟨16207304865301054185672751681403318838756218222757, 16207304865301054185672751681403327807902387186960⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026058038346272514365891953325204490165481014830, 2026058038346272514365891953325204494583573981552⟩,
   ⟨-8864012832287444876536390787720528062945692464, -8864012832287444876536390787720514788782461500⟩,
   ⟨-2922922633596728728895977215131129205061329239864, -2922922633596728728895977215131129125737009699960⟩,
   ⟨53183479216355426411291918106573110281844172978, 53183479216355426411291918106573620023615557516⟩,
   ⟨17536944442394216894768223558682328610521677546128, 17536944442394216894768223558682332904787494547320⟩,
   ⟨-709101680451895881403118772382948767107823610114, -709101680451895881403118772382902398288934364478⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054257575792036447495006725271995438108165491024, 1054257575792036447495006725271995440407116405838⟩,
   ⟨4612381532754356182049742886291375590478682018, 4612381532754356182049742886291382517794061799⟩,
   ⟨1520980662951213887539816428495391202698847008625, 1520980662951213887539816428495391250729560465588⟩,
   ⟨12251274707922461985046496241121292771063839230, 12251274707922461985046496241121619271169823467⟩,
   ⟨4039987656965937276141588236698124812490751651809, 4039987656965937276141588236698127901424155699901⟩,
   ⟨35229881169160705361391263356189127259187129407, 35229881169160705361391263356222983923705074203⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨2216031494405062752508497619575344887591657153, 2216031494405062752508497619575345450333240672⟩,
   ⟨730758641230949245924073005866500360178179100662, 730758641230949245924073005866500365583974407022⟩,
   ⟨5159112963951755155733510886673696771294920908, 5159112963951755155733510886673717268457096354⟩,
   ⟨1701271299090202638490222947537057671540755860439, 1701271299090202638490222947537057859044456654650⟩,
   ⟨13975021569952707808520703419710272363178803552, 13975021569952707808520703419711885403980784883⟩,
   ⟨4608419299961120060495352122370001824709232543618, 4608419299961120060495352122370020831837225637959⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨3072031206780558049127021368370408476218695460, 3072031206780558049127021368370409249665290598⟩,
   ⟨1013006263025663507566285128056668557845118515545, 1013006263025663507566285128056668563139966404432⟩,
   ⟨-19439848544091577363064335565327144283006266190, -19439848544091577363064335565327115968850862486⟩,
   ⟨-6410165861538449246924091535764809883486675270253, -6410165861538449246924091535764809657108865540066⟩,
   ⟨270745114576272462809589920379253191653171583895, 270745114576272462809589920379255192898699650808⟩,
   ⟨89273543274863423554384306293082501043088598184224, 89273543274863423554384306293082523060830605944772⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013033143325756309149727733978068461295609119232, 1013033143325756309149727733978068466556993023032⟩,
   ⟨-1712094596448188483537431662099466168344241519, -1712094596448188483537431662099442975080047615⟩,
   ⟨-564589393885173417024531015386647201785069949337, -564589393885173417024531015386647002780671487365⟩,
   ⟨-12894818543115888513114180941964584232004549749, -12894818543115888513114180941962149753517911390⟩,
   ⟨-4251594544358857111163726330284692234218123645183, -4251594544358857111163726330284652265279650350850⟩,
   ⟨564888796082169251791165846680904505391179251353, 564888796082169251791165846681705769680203527223⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108506567621796718558678379524329774465166048588, 2108506567621796718558678379524329785416103428112⟩,
   ⟨3563518849096486418568061931465055220460039351, 3563518849096486418568061931465103531463762478⟩,
   ⟨1175136919282828557301909706713512770389759583068, 1175136919282828557301909706713513197126474808429⟩,
   ⟨38755317528568187924353410762939106746247959560, 38755317528568187924353410762944339913358403268⟩,
   ⟨12779229747488392007337929737251823165483434960211, 12779229747488392007337929737251909356071675209382⟩,
   ⟨-627405053349202334927841138810676930461046576513, -627405053349202334927841138808947735582306231168⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨4432015544823747344792586635355455626083042929, 4432015544823747344792586635355456764952001001⟩,
   ⟨1461470347562211001295325898301966062640113123257, 1461470347562211001295325898301966077972808092558⟩,
   ⟨-20635801182202413106903140272200161142480304420, -20635801182202413106903140272200051631992921925⟩,
   ⟨-6804441508924516936735345023571718818435998372264, -6804441508924516936735345023571717530534307112688⟩,
   ⟨368611063248632116416029443291967759925022186370, 368611063248632116416029443291986367074043331088⟩,
   ⟨121538138339702979192258419718343542677269055509978, 121538138339702979192258419718343898992496337694387⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨8864062718872016872437362801159486756947653297, 8864062718872016872437362801159487895816742442⟩,
   ⟨2922971984893113919499010731018249082296045666233, 2922971984893113919499010731018249097628740635534⟩,
   ⟨-20635801182202413106903140272200161142480304420, -20635801182202413106903140272200051631992921925⟩,
   ⟨-6804441508924516936735345023571718818435998372264, -6804441508924516936735345023571717530534307112688⟩,
   ⟨368611063248632116416029443291967759925022186370, 368611063248632116416029443291986367074043331088⟩,
   ⟨121538138339702979192258419718343542677269055509978, 121538138339702979192258419718343898992496337694387⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨25576278653290801068564484572534951173178482847, 25576278653290801068564484572534954514779156158⟩,
   ⟨8433914374525331034248733813007775839547330741177, 8433914374525331034248733813007775902095855922917⟩,
   ⟨-59542336060668059595785538615968330763643121054, -59542336060668059595785538615968014653918865998⟩,
   ⟨-19633468041888831655957843959201495907483665007312, -19633468041888831655957843959201492148766014593632⟩,
   ⟨1063586705931219175828353935967259045607470201994, 1063586705931219175828353935967312736799461541812⟩,
   ⟨350684938923132561473077375896348019888618937927828, 350684938923132561473077375896349048758282721275202⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨2216031494405062752508497619575344887591657153, 2216031494405062752508497619575345450333240672⟩,
   ⟨126632178514718030923125166737428383839271906335, 126632178514718030923125166737428385715178394759⟩,
   ⟨309843987121568699484257837874234365890079494, 309843987121568699484257837874235813062452185⟩,
   ⟨17706222987281792287792134564265096069608050215, 17706222987281792287792134564265099670368624518⟩,
   ⟨146109769710439925921990774554117754074375165, 146109769710439925921990774554124544852966631⟩,
   ⟨8349735541304469347322506340359990025433997372, 8349735541304469347322506340360012316988034835⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0016StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0016GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0017GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0017GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0017PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨3165742448647063503620071141085134670978008272, 3165742448647063503620071141085134670978139345⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1455183847209450510423929547351191475581853796619, 1455183847209450510423929547351191477780877052172⟩,
   ⟨-2910367694418901020847859094702382955561754104344, -2910367694418901020847859094702382951163707593238⟩,
   ⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2916685484540353428627614380067474495237786339595, 2916685484540353428627614380067474497436809595148⟩,
   ⟨-2910367694418901020847859094702382955561754104344, -2910367694418901020847859094702382951163707593238⟩,
   ⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1455183847209450510423929547351191477780877052172, -1455183847209450510423929547351191475581853796619⟩,
   ⟨2910367694418901020847859094702382951163707593238, 2910367694418901020847859094702382955561754104344⟩,
   ⟨-5820735388837802041695718189404765911123508208688, -5820735388837802041695718189404765902327415186476⟩,
   ⟨11641470777675604083391436378809531804654830372952, 11641470777675604083391436378809531822247016417376⟩,
   ⟨-23282941555351208166782872757619063644494032834752, -23282941555351208166782872757619063609309660745904⟩,
   ⟨46565883110702416333565745515238127218619321491808, 46565883110702416333565745515238127288988065669504⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨6317790121452407779755285365091541875055490804, 6317790121452407779755285365091544074078746357⟩,
   ⟨2910367694418901020847859094702382951163707593238, 2910367694418901020847859094702382955561754104344⟩,
   ⟨-5820735388837802041695718189404765911123508208688, -5820735388837802041695718189404765902327415186476⟩,
   ⟨11641470777675604083391436378809531804654830372952, 11641470777675604083391436378809531822247016417376⟩,
   ⟨-23282941555351208166782872757619063644494032834752, -23282941555351208166782872757619063609309660745904⟩,
   ⟨46565883110702416333565745515238127218619321491808, 46565883110702416333565745515238127288988065669504⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732333687414200146751666367797233241977277884198, 732333687414200146751666367797233242529417913689⟩,
   ⟨730747390036414353255079013483189758276273844180, 730747390036414353255079013483189760482441997127⟩,
   ⟨-3165722644090125483777940309445342039332241981, -3165722644090125483777940309445329920939629788⟩,
   ⟨-1461474208395127321413702826276473449598156002578, -1461474208395127321413702826276473361580685614669⟩,
   ⟨25325602912670299197971919818208161714705809545, 25325602912670299197971919818208961619232190312⟩,
   ⟨11691546808959017892422700282393992692624128902965, 11691546808959017892422700282394001418557117274483⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨3165737497497375299647902878183464298623225420, 3165737497497375299647902878183465402903284402⟩,
   ⟨1461494780072828706510158026966379516552547688362, 1461494780072828706510158026966379520964883994253⟩,
   ⟨-6331445288180250967555880618890681884414796087, -6331445288180250967555880618890662036128947458⟩,
   ⟨-2922948416790254642827405652552946875064297735735, -2922948416790254642827405652552946747293385498721⟩,
   ⟨50651205825340598395943839636416551441468213567, 50651205825340598395943839636417695226407785898⟩,
   ⟨23383093617918035784845400564787987663279178948066, 23383093617918035784845400564788000559083313407547⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩,
   ⟨93131766221404832667131491030476254437238642983616, 93131766221404832667131491030476254577976131339008⟩,
   ⟨-186263532442809665334262982060952509155952262678016, -186263532442809665334262982060952508874477285967232⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5820762699427813843697902082924574923217751631647, 5820762699427813843697902082924574931994832745770⟩,
   ⟨-11616308859549841660281150811428401738232092602488, -11616308859549841660281150811428401711919861168208⟩,
   ⟨34823764660523762557733166866904075043024614299881, 34823764660523762557733166866904075130681353992572⟩,
   ⟨-116012117086743842064149794709997236878231383135534, -116012117086743842064149794709997236562788796453626⟩,
   ⟨417482585236272951923033433324750819032535864322699, 417482585236272951923033433324750820223937466872632⟩,
   ⟨-1576798574723686975025002242268527026317773736151508, -1576798574723686975025002242268527021692904814307188⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨366959992395992970124126861055638362287000932616, 366959992395992970124126861055638362840336944617⟩,
   ⟨732330251358459415996967983637912425435746279368, 732330251358459415996967983637912429303105497825⟩,
   ⟨727571381553473535223073472828791347508894545099, 727571381553473535223073472828791386120254391772⟩,
   ⟨-1474137009851462471012688786185577941945391040820, -1474137009851462471012688786185577430900419575306⟩,
   ⟨-5820447801566838647013378221378794192984473556311, -5820447801566838647013378221378785739272211600128⟩,
   ⟨11906812383968676669790001359607885927118736094112, 11906812383968676669790001359608053755884645988574⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461494780072828706510158026966379516552547688360, 1461494780072828706510158026966379520964883994254⟩,
   ⟨-6331445288180250967555880618890686277667104258, -6331445288180250967555880618890657642876639283⟩,
   ⟨-2922948416790254642827405652552946938702106168077, -2922948416790254642827405652552946683655577066307⟩,
   ⟨50651205825340598395943839636415490246033617976, 50651205825340598395943839636418756421842385110⟩,
   ⟨23383093617918035784845400564787966832326146466299, 23383093617918035784845400564788021390036345588828⟩,
   ⟨-861062300038635109469204308856441978125717241897, -861062300038635109469204308855340309162801957695⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1009873425488092576137085252579843090075366491834, 1009873425488092576137085252579843092274389747387⟩,
   ⟨-1458335899833405542904036929838099556456815786506, -1458335899833405542904036929838099553153522789625⟩,
   ⟨1461494780072828706510158026966379512159285062592, 1461494780072828706510158026966379525358146620025⟩,
   ⟨-6331445288180250967555880618890703822179377604, -6331445288180250967555880618890640098364365948⟩,
   ⟨-2922948416790254642827405652552947026206259094056, -2922948416790254642827405652552946596151424140362⟩,
   ⟨50651205825340598395943839636415186560138489559, 50651205825340598395943839636419060107737509656⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013039167936739639640705323720928224746344500106, 1013039167936739639640705323720928226945367886732⟩,
   ⟨3165737497497375299647902878183463199116756470, 3165737497497375299647902878183466502409753351⟩,
   ⟨1461494780072828706510158026966379512159285062592, 1461494780072828706510158026966379525358146620025⟩,
   ⟨-6331445288180250967555880618890703822179377604, -6331445288180250967555880618890640098364365948⟩,
   ⟨-2922948416790254642827405652552947026206259094056, -2922948416790254642827405652552946596151424140362⟩,
   ⟨50651205825340598395943839636415186560138489559, 50651205825340598395943839636419060107737509656⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨6331484897294127007240142282170269341956016544, 6331484897294127007240142282170269341956278690⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨6304115107403708153800815813967588634781314355, 6304115107403708153800815813967588644308135022⟩,
   ⟨2897759464204093604540257463074447773875091323195, 2897759464204093604540257463074447778292191475634⟩,
   ⟨-11616254317245989250776233115553661467707891159956, -11616254317245989250776233115553661450077597832867⟩,
   ⟨34873979412167582584943902609916854704810026038687, 34873979412167582584943902609916854757662798737288⟩,
   ⟨-93030900379686373336670677977452773159819630309328, -93030900379686373336670677977452773018929712823278⟩,
   ⟨232627683870075163006907101470143673256478747138365, 232627683870075163006907101470143673608627326288159⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3158885179848238287049399703192386431344052956, 3158885179848238287049399703192386438499409984⟩,
   ⟨1455170172238188959646078245700564742489903387797, 1455170172238188959646078245700564745812260169092⟩,
   ⟨-2922975845672407363214785548343737132033200427890, -2922975845672407363214785548343737105592627428590⟩,
   ⟨25325701934809185157683459154881220409288238253, 25325701934809185157683459154881411618513297234⟩,
   ⟨11691683952147185757426256668688366072888313337640, 11691683952147185757426256668688367792229256793112⟩,
   ⟨-303905888255236543912043822427512746725035830757, -303905888255236543912043822427493395062872512997⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013032310667940814424134652283035476506710544790, 1013032310667940814424134652283035478712889157371⟩,
   ⟨-3165727595216583257958684137534813966912398709, -3165727595216583257958684137534807341262620533⟩,
   ⟨-1461481065599578656704627521377357619873915365298, -1461481065599578656704627521377357580234480808565⟩,
   ⟨18994256646628934190127578535990516587108860649, 18994256646628934190127578535990771520148931286⟩,
   ⟨8768735535356931114598851016135419046682054243584, 8768735535356931114598851016135421196077832652750⟩,
   ⟨-253254682429895945516099982791097560164897341198, -253254682429895945516099982791074334955135003341⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2194322020783202608922500783837593197402534350, 2194322020783202608922500783837593967594416160⟩,
   ⟨1013030986210558559380113357906848181938121234761, 1013030986210558559380113357906848187195532642770⟩,
   ⟨-4388623450371691380801997168610179643736171572, -4388623450371691380801997168610165876426296590⟩,
   ⟨-2026033454020320912807951347800027652150370099736, -2026033454020320912807951347800027559188358554922⟩,
   ⟨35108740509796313435887247342337644600821790462, 35108740509796313435887247342338437488339286029⟩,
   ⟨16207925414029137566421896378130607525075014048345, 16207925414029137566421896378130616498948259801580⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026064621335881628848269304566070953013421089580, 2026064621335881628848269304566070957425778314742⟩,
   ⟨-6331455190433166515917368275069627933824797418, -6331455190433166515917368275069614682525241066⟩,
   ⟨-2922962131199157313409255042754715239747830730596, -2922962131199157313409255042754715160468961617130⟩,
   ⟨37988513293257868380255157071981033174217721298, 37988513293257868380255157071981543040297862572⟩,
   ⟨17537471070713862229197702032270838093364108487168, 17537471070713862229197702032270842392155665305500⟩,
   ⟨-506509364859791891032199965582195120329794682396, -506509364859791891032199965582148669910270006682⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054254150350126212067829750185120397106012273454, 1054254150350126212067829750185120399401963680172⟩,
   ⟨3294545910321898401618734651866361123187195723, 3294545910321898401618734651866368032794537117⟩,
   ⟨1520971564392024089635142162961223408132170523548, 1520971564392024089635142162961223456095564401010⟩,
   ⟨8750876320509022144394454813177021234236487863, 8750876320509022144394454813177347273892182507⟩,
   ⟨4039961493069384065428181694860985108851708761504, 4039961493069384065428181694860988195568001218714⟩,
   ⟨25164090761833153103141640192318286404681229711, 25164090761833153103141640192352131432645557112⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1582874106005253552182668287825732381076995498, 1582874106005253552182668287825732940102058370⟩,
   ⟨730754809752288658229699187849634706300846309520, 730754809752288658229699187849634711696814982736⟩,
   ⟨3685066754346412992038222194108075586151362022, 3685066754346412992038222194108096000046363559⟩,
   ⟨1701260920371461565910516974290858087935477244579, 1701260920371461565910516974290858274976534323807⟩,
   ⟨9982115105392106766080118206580306588497075147, 9982115105392106766080118206581915433780820703⟩,
   ⟨4608383687935088880327605595184424261194064675217, 4608383687935088880327605595184443233875157634233⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2194314594073770098989448753203826882493168599, 2194314594073770098989448753203827652697958922⟩,
   ⟨1013020700358302165342900802888379017413674766490, 1013020700358302165342900802888379022694974828185⟩,
   ⟨-13885727018102653334376845327983519547518402944, -13885727018102653334376845327983491319744855843⟩,
   ⟨-6410366935789137274551494616496881113170328022826, -6410366935789137274551494616496880887258090256258⟩,
   ⟨193392605110009373135007410999183193856299399699, 193392605110009373135007410999185192209017099952⟩,
   ⟨89278495260979482352866611176652950285063717661811, 89278495260979482352866611176652972286439113241257⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013034414831552215148431308477400936130131606571, 1013034414831552215148431308477400941387553496857⟩,
   ⟨-1222915659653970111805147410883544925551079912, -1222915659653970111805147410883521754998130498⟩,
   ⟨-564579817222460802780049252914407789486673253148, -564579817222460802780049252914407590539541363849⟩,
   ⟨-9210871494545973985148732155485848853074065274, -9210871494545973985148732155483413533765779155⟩,
   ⟨-4252014073217248706794369440571406334356954699987, -4252014073217248706794369440571366324632667587684⟩,
   ⟨403504417749724589869109577401842521256436360047, 403504417749724589869109577402645120029010909909⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108503921138832087221542866146931801441332748404, 2108503921138832087221542866146931812383996204308⟩,
   ⟨2545345376081063551791249366023755705473925694, 2545345376081063551791249366023803958489758252⟩,
   ⟨1175108136965699594425487423621253790314575833728, 1175108136965699594425487423621254216828049014557⟩,
   ⟨27682657727924554397272142082346206002035634183, 27682657727924554397272142082351439409957429862⟩,
   ⟨12779695707570134853916346646975525181607285076054, 12779695707570134853916346646975611433985396271938⟩,
   ⟨-448164020610940215259094152617850797759943993649, -448164020610940215259094152616119271862615972087⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3165730921975805690978045145457355712637022203, 3165730921975805690978045145457356840238541423⟩,
   ⟨1461485673111963690177312200597413984363154981126, 1461485673111963690177312200597413999641023065839⟩,
   ⟨-14740029890937347422637524884909354349556046298, -14740029890937347422637524884909245351532449007⟩,
   ⟨-6804715266654565962741707107835144258042081836624, -6804715266654565962741707107835142975092268535879⟩,
   ⟨263300686256359760643399398650784557888083789933, 263300686256359760643399398650803097506523131948⟩,
   ⟨121548566697285950497288297728407845681091744362307, 121548566697285950497288297728408200921112547069025⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨6331473370622869194598116286542490383615030475, 6331473370622869194598116286542491511216680768⟩,
   ⟨2922987310442866608380997033313697004019087524102, 2922987310442866608380997033313697019296955608815⟩,
   ⟨-14740029890937347422637524884909354349556046298, -14740029890937347422637524884909245351532449007⟩,
   ⟨-6804715266654565962741707107835144258042081836624, -6804715266654565962741707107835142975092268535879⟩,
   ⟨263300686256359760643399398650784557888083789933, 263300686256359760643399398650803097506523131948⟩,
   ⟨121548566697285950497288297728407845681091744362307, 121548566697285950497288297728408200921112547069025⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨18268770466636286477546060408953536099085598152, 18268770466636286477546060408953539392312715425⟩,
   ⟨8433958594714585236907999009066037460820925715482, 8433958594714585236907999009066037523211349938141⟩,
   ⟨-42530736052420798547661488428319598329658777625, -42530736052420798547661488428319283735519972093⟩,
   ⟨-19634257939727925154719254135221921657522321070676, -19634257939727925154719254135221917913091055553621⟩,
   ⟨759725188649422140700959169840259974003068517609, 759725188649422140700959169840313469683388740065⟩,
   ⟨350715028802671700510115491769755742342934181601309, 350715028802671700510115491769756768110273170091293⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1582874106005253552182668287825732381076995498, 1582874106005253552182668287825732940102058370⟩,
   ⟨126630850619743249020233341174841845897315017202, 126630850619743249020233341174841847769125195478⟩,
   ⟨221314524607007466789834433436025195760076745, 221314524607007466789834433436026633823627416⟩,
   ⟨17705596808118317863179685074883424752435764010, 17705596808118317863179685074883428338708470004⟩,
   ⟨104362266605305867120722042765871393188335998, 104362266605305867120722042765878145430604468⟩,
   ⟨8349290430043719010106249004370552396340747351, 8349290430043719010106249004370574575818246534⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0017StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0017GraphCenterA

end

-- ===== source module GeneralCK.Certificates.E8TAxisProd0018GraphCenterA =====
section

/-! Staged exact stable/inverse interval graph for first-cell centerA.
Generated by scripts/e8_taxis_emit_staged_graph.py. -/

namespace GeneralCK.Certificates.E8TAxisProd0018GraphCenterA
open DyadicInterval E8TAxisStableInterval E8TAxisProd0018PaddedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def one : DyadicJet5Enclosure precision :=
  ⟨⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem one_checked : DyadicJet5Enclosure.const precision 1 = one := by decide

def two : DyadicJet5Enclosure precision :=
  ⟨⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem two_checked : DyadicJet5Enclosure.const precision 2 = two := by decide

def four : DyadicJet5Enclosure precision :=
  ⟨⟨5846006549323611672814739330865132078623730171904, 5846006549323611672814739330865132078623730171904⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem four_checked : DyadicJet5Enclosure.const precision 4 = four := by decide

def alphaJet : DyadicJet5Enclosure precision :=
  ⟨⟨3165742448647063503620071141085134670978008272, 3165742448647063503620071141085134670978139345⟩,
   ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem alphaJet_checked : DyadicJet5Enclosure.variableJet centerAInput.alpha = alphaJet := by decide

def logtwo : DyadicJet5Enclosure precision :=
  ⟨⟨1013035739299659071135698605846798550487025271590, 1013035739299659071135698605846798552686048527143⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwo_checked : constant centerAInput.logTwo = logtwo := by decide

def zData : DyadicJet5Enclosure precision :=
  ⟨⟨1455183847209450510423929547351191475581853796619, 1455183847209450510423929547351191477780877052172⟩,
   ⟨-2910367694418901020847859094702382955561754104344, -2910367694418901020847859094702382951163707593238⟩,
   ⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩⟩

theorem zData_checked : zBox centerAInput = zData := by decide

def onePlusZ : DyadicJet5Enclosure precision :=
  ⟨⟨2916685484540353428627614380067474495237786339595, 2916685484540353428627614380067474497436809595148⟩,
   ⟨-2910367694418901020847859094702382955561754104344, -2910367694418901020847859094702382951163707593238⟩,
   ⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩⟩

theorem onePlusZ_checked : one.add zData = onePlusZ := by decide

def negativeZ : DyadicJet5Enclosure precision :=
  ⟨⟨-1455183847209450510423929547351191477780877052172, -1455183847209450510423929547351191475581853796619⟩,
   ⟨2910367694418901020847859094702382951163707593238, 2910367694418901020847859094702382955561754104344⟩,
   ⟨-5820735388837802041695718189404765911123508208688, -5820735388837802041695718189404765902327415186476⟩,
   ⟨11641470777675604083391436378809531804654830372952, 11641470777675604083391436378809531822247016417376⟩,
   ⟨-23282941555351208166782872757619063644494032834752, -23282941555351208166782872757619063609309660745904⟩,
   ⟨46565883110702416333565745515238127218619321491808, 46565883110702416333565745515238127288988065669504⟩⟩

theorem negativeZ_checked : negative zData = negativeZ := by decide

def rNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨6317790121452407779755285365091541875055490804, 6317790121452407779755285365091544074078746357⟩,
   ⟨2910367694418901020847859094702382951163707593238, 2910367694418901020847859094702382955561754104344⟩,
   ⟨-5820735388837802041695718189404765911123508208688, -5820735388837802041695718189404765902327415186476⟩,
   ⟨11641470777675604083391436378809531804654830372952, 11641470777675604083391436378809531822247016417376⟩,
   ⟨-23282941555351208166782872757619063644494032834752, -23282941555351208166782872757619063609309660745904⟩,
   ⟨46565883110702416333565745515238127218619321491808, 46565883110702416333565745515238127288988065669504⟩⟩

theorem rNumerator_checked : one.add negativeZ = rNumerator := by decide

def onePlusZInv : DyadicJet5Enclosure precision :=
  ⟨⟨732333687414200146751666367797233241977277884198, 732333687414200146751666367797233242529417913689⟩,
   ⟨730747390036414353255079013483189758276273844180, 730747390036414353255079013483189760482441997127⟩,
   ⟨-3165722644090125483777940309445342039332241981, -3165722644090125483777940309445329920939629788⟩,
   ⟨-1461474208395127321413702826276473449598156002578, -1461474208395127321413702826276473361580685614669⟩,
   ⟨25325602912670299197971919818208161714705809545, 25325602912670299197971919818208961619232190312⟩,
   ⟨11691546808959017892422700282393992692624128902965, 11691546808959017892422700282394001418557117274483⟩⟩

theorem onePlusZInv_checked : onePlusZ.inv = onePlusZInv := by decide

def rData : DyadicJet5Enclosure precision :=
  ⟨⟨3165737497497375299647902878183464298623225420, 3165737497497375299647902878183465402903284402⟩,
   ⟨1461494780072828706510158026966379516552547688362, 1461494780072828706510158026966379520964883994253⟩,
   ⟨-6331445288180250967555880618890681884414796087, -6331445288180250967555880618890662036128947458⟩,
   ⟨-2922948416790254642827405652552946875064297735735, -2922948416790254642827405652552946747293385498721⟩,
   ⟨50651205825340598395943839636416551441468213567, 50651205825340598395943839636417695226407785898⟩,
   ⟨23383093617918035784845400564787987663279178948066, 23383093617918035784845400564788000559083313407547⟩⟩

theorem rData_checked : rNumerator.mul onePlusZInv = rData := by decide

def qNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨5820735388837802041695718189404765902327415186476, 5820735388837802041695718189404765911123508208688⟩,
   ⟨-11641470777675604083391436378809531822247016417376, -11641470777675604083391436378809531804654830372952⟩,
   ⟨23282941555351208166782872757619063609309660745904, 23282941555351208166782872757619063644494032834752⟩,
   ⟨-46565883110702416333565745515238127288988065669504, -46565883110702416333565745515238127218619321491808⟩,
   ⟨93131766221404832667131491030476254437238642983616, 93131766221404832667131491030476254577976131339008⟩,
   ⟨-186263532442809665334262982060952509155952262678016, -186263532442809665334262982060952508874477285967232⟩⟩

theorem qNumerator_checked : four.mul zData = qNumerator := by decide

def qDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨5820762699427813843697902082924574923217751631647, 5820762699427813843697902082924574931994832745770⟩,
   ⟨-11616308859549841660281150811428401738232092602488, -11616308859549841660281150811428401711919861168208⟩,
   ⟨34823764660523762557733166866904075043024614299881, 34823764660523762557733166866904075130681353992572⟩,
   ⟨-116012117086743842064149794709997236878231383135534, -116012117086743842064149794709997236562788796453626⟩,
   ⟨417482585236272951923033433324750819032535864322699, 417482585236272951923033433324750820223937466872632⟩,
   ⟨-1576798574723686975025002242268527026317773736151508, -1576798574723686975025002242268527021692904814307188⟩⟩

theorem qDenominator_checked : onePlusZ.mul onePlusZ = qDenominator := by decide

def qDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨366959992395992970124126861055638362287000932616, 366959992395992970124126861055638362840336944617⟩,
   ⟨732330251358459415996967983637912425435746279368, 732330251358459415996967983637912429303105497825⟩,
   ⟨727571381553473535223073472828791347508894545099, 727571381553473535223073472828791386120254391772⟩,
   ⟨-1474137009851462471012688786185577941945391040820, -1474137009851462471012688786185577430900419575306⟩,
   ⟨-5820447801566838647013378221378794192984473556311, -5820447801566838647013378221378785739272211600128⟩,
   ⟨11906812383968676669790001359607885927118736094112, 11906812383968676669790001359608053755884645988574⟩⟩

theorem qDenominatorInv_checked : qDenominator.inv = qDenominatorInv := by decide

def qData : DyadicJet5Enclosure precision :=
  ⟨⟨1461494780072828706510158026966379516552547688360, 1461494780072828706510158026966379520964883994254⟩,
   ⟨-6331445288180250967555880618890686277667104258, -6331445288180250967555880618890657642876639283⟩,
   ⟨-2922948416790254642827405652552946938702106168077, -2922948416790254642827405652552946683655577066307⟩,
   ⟨50651205825340598395943839636415490246033617976, 50651205825340598395943839636418756421842385110⟩,
   ⟨23383093617918035784845400564787966832326146466299, 23383093617918035784845400564788021390036345588828⟩,
   ⟨-861062300038635109469204308856441978125717241897, -861062300038635109469204308855340309162801957695⟩⟩

theorem qData_checked : qNumerator.mul qDenominatorInv = qData := by decide

def l1Data : DyadicJet5Enclosure precision :=
  ⟨⟨1009873425488092576137085252579843090075366491834, 1009873425488092576137085252579843092274389747387⟩,
   ⟨-1458335899833405542904036929838099556456815786506, -1458335899833405542904036929838099553153522789625⟩,
   ⟨1461494780072828706510158026966379512159285062592, 1461494780072828706510158026966379525358146620025⟩,
   ⟨-6331445288180250967555880618890703822179377604, -6331445288180250967555880618890640098364365948⟩,
   ⟨-2922948416790254642827405652552947026206259094056, -2922948416790254642827405652552946596151424140362⟩,
   ⟨50651205825340598395943839636415186560138489559, 50651205825340598395943839636419060107737509656⟩⟩

theorem l1Data_checked : onePlusZ.log centerAInput.logOnePlusExp = l1Data := by decide

def ellData : DyadicJet5Enclosure precision :=
  ⟨⟨1013039167936739639640705323720928224746344500106, 1013039167936739639640705323720928226945367886732⟩,
   ⟨3165737497497375299647902878183463199116756470, 3165737497497375299647902878183466502409753351⟩,
   ⟨1461494780072828706510158026966379512159285062592, 1461494780072828706510158026966379525358146620025⟩,
   ⟨-6331445288180250967555880618890703822179377604, -6331445288180250967555880618890640098364365948⟩,
   ⟨-2922948416790254642827405652552947026206259094056, -2922948416790254642827405652552946596151424140362⟩,
   ⟨50651205825340598395943839636415186560138489559, 50651205825340598395943839636419060107737509656⟩⟩

theorem ellData_checked : alphaJet.add l1Data = ellData := by decide

def twiceAlpha : DyadicJet5Enclosure precision :=
  ⟨⟨6331484897294127007240142282170269341956016544, 6331484897294127007240142282170269341956278690⟩,
   ⟨2923003274661805836407369665432566039311865085952, 2923003274661805836407369665432566039311865085952⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem twiceAlpha_checked : two.mul alphaJet = twiceAlpha := by decide

def twiceAlphaZ : DyadicJet5Enclosure precision :=
  ⟨⟨6304115107403708153800815813967588634781314355, 6304115107403708153800815813967588644308135022⟩,
   ⟨2897759464204093604540257463074447773875091323195, 2897759464204093604540257463074447778292191475634⟩,
   ⟨-11616254317245989250776233115553661467707891159956, -11616254317245989250776233115553661450077597832867⟩,
   ⟨34873979412167582584943902609916854704810026038687, 34873979412167582584943902609916854757662798737288⟩,
   ⟨-93030900379686373336670677977452773159819630309328, -93030900379686373336670677977452773018929712823278⟩,
   ⟨232627683870075163006907101470143673256478747138365, 232627683870075163006907101470143673608627326288159⟩⟩

theorem twiceAlphaZ_checked : twiceAlpha.mul zData = twiceAlphaZ := by decide

def hCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3158885179848238287049399703192386431344052956, 3158885179848238287049399703192386438499409984⟩,
   ⟨1455170172238188959646078245700564742489903387797, 1455170172238188959646078245700564745812260169092⟩,
   ⟨-2922975845672407363214785548343737132033200427890, -2922975845672407363214785548343737105592627428590⟩,
   ⟨25325701934809185157683459154881220409288238253, 25325701934809185157683459154881411618513297234⟩,
   ⟨11691683952147185757426256668688366072888313337640, 11691683952147185757426256668688367792229256793112⟩,
   ⟨-303905888255236543912043822427512746725035830757, -303905888255236543912043822427493395062872512997⟩⟩

theorem hCorrection_checked : twiceAlphaZ.mul onePlusZInv = hCorrection := by decide

def hData : DyadicJet5Enclosure precision :=
  ⟨⟨1013032310667940814424134652283035476506710544790, 1013032310667940814424134652283035478712889157371⟩,
   ⟨-3165727595216583257958684137534813966912398709, -3165727595216583257958684137534807341262620533⟩,
   ⟨-1461481065599578656704627521377357619873915365298, -1461481065599578656704627521377357580234480808565⟩,
   ⟨18994256646628934190127578535990516587108860649, 18994256646628934190127578535990771520148931286⟩,
   ⟨8768735535356931114598851016135419046682054243584, 8768735535356931114598851016135421196077832652750⟩,
   ⟨-253254682429895945516099982791097560164897341198, -253254682429895945516099982791074334955135003341⟩⟩

theorem hData_checked : l1Data.add hCorrection = hData := by decide

def xNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2194322020783202608922500783837593197402534350, 2194322020783202608922500783837593967594416160⟩,
   ⟨1013030986210558559380113357906848181938121234761, 1013030986210558559380113357906848187195532642770⟩,
   ⟨-4388623450371691380801997168610179643736171572, -4388623450371691380801997168610165876426296590⟩,
   ⟨-2026033454020320912807951347800027652150370099736, -2026033454020320912807951347800027559188358554922⟩,
   ⟨35108740509796313435887247342337644600821790462, 35108740509796313435887247342338437488339286029⟩,
   ⟨16207925414029137566421896378130607525075014048345, 16207925414029137566421896378130616498948259801580⟩⟩

theorem xNumerator_checked : logtwo.mul rData = xNumerator := by decide

def xDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨2026064621335881628848269304566070953013421089580, 2026064621335881628848269304566070957425778314742⟩,
   ⟨-6331455190433166515917368275069627933824797418, -6331455190433166515917368275069614682525241066⟩,
   ⟨-2922962131199157313409255042754715239747830730596, -2922962131199157313409255042754715160468961617130⟩,
   ⟨37988513293257868380255157071981033174217721298, 37988513293257868380255157071981543040297862572⟩,
   ⟨17537471070713862229197702032270838093364108487168, 17537471070713862229197702032270842392155665305500⟩,
   ⟨-506509364859791891032199965582195120329794682396, -506509364859791891032199965582148669910270006682⟩⟩

theorem xDenominator_checked : two.mul hData = xDenominator := by decide

def xDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨1054254150350126212067829750185120397106012273454, 1054254150350126212067829750185120399401963680172⟩,
   ⟨3294545910321898401618734651866361123187195723, 3294545910321898401618734651866368032794537117⟩,
   ⟨1520971564392024089635142162961223408132170523548, 1520971564392024089635142162961223456095564401010⟩,
   ⟨8750876320509022144394454813177021234236487863, 8750876320509022144394454813177347273892182507⟩,
   ⟨4039961493069384065428181694860985108851708761504, 4039961493069384065428181694860988195568001218714⟩,
   ⟨25164090761833153103141640192318286404681229711, 25164090761833153103141640192352131432645557112⟩⟩

theorem xDenominatorInv_checked : xDenominator.inv = xDenominatorInv := by decide

def xJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1582874106005253552182668287825732381076995498, 1582874106005253552182668287825732940102058370⟩,
   ⟨730754809752288658229699187849634706300846309520, 730754809752288658229699187849634711696814982736⟩,
   ⟨3685066754346412992038222194108075586151362022, 3685066754346412992038222194108096000046363559⟩,
   ⟨1701260920371461565910516974290858087935477244579, 1701260920371461565910516974290858274976534323807⟩,
   ⟨9982115105392106766080118206580306588497075147, 9982115105392106766080118206581915433780820703⟩,
   ⟨4608383687935088880327605595184424261194064675217, 4608383687935088880327605595184443233875157634233⟩⟩

theorem xJetBox_checked : xNumerator.mul xDenominatorInv = xJetBox := by decide

def logtwoInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108501164428393954197770173035669512474567507196, 2108501164428393954197770173035669517051546299815⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem logtwoInv_checked : logtwo.inv = logtwoInv := by decide

def yConstant : DyadicJet5Enclosure precision :=
  ⟨⟨4217002328856787908395540346071339024949135014392, 4217002328856787908395540346071339034103092599630⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩,
   ⟨0, 0⟩⟩

theorem yConstant_checked : two.mul logtwoInv = yConstant := by decide

def yNumerator : DyadicJet5Enclosure precision :=
  ⟨⟨2194314594073770098989448753203826882493168599, 2194314594073770098989448753203827652697958922⟩,
   ⟨1013020700358302165342900802888379017413674766490, 1013020700358302165342900802888379022694974828185⟩,
   ⟨-13885727018102653334376845327983519547518402944, -13885727018102653334376845327983491319744855843⟩,
   ⟨-6410366935789137274551494616496881113170328022826, -6410366935789137274551494616496880887258090256258⟩,
   ⟨193392605110009373135007410999183193856299399699, 193392605110009373135007410999185192209017099952⟩,
   ⟨89278495260979482352866611176652950285063717661811, 89278495260979482352866611176652972286439113241257⟩⟩

theorem yNumerator_checked : rData.mul hData = yNumerator := by decide

def yDenominator : DyadicJet5Enclosure precision :=
  ⟨⟨1013034414831552215148431308477400936130131606571, 1013034414831552215148431308477400941387553496857⟩,
   ⟨-1222915659653970111805147410883544925551079912, -1222915659653970111805147410883521754998130498⟩,
   ⟨-564579817222460802780049252914407789486673253148, -564579817222460802780049252914407590539541363849⟩,
   ⟨-9210871494545973985148732155485848853074065274, -9210871494545973985148732155483413533765779155⟩,
   ⟨-4252014073217248706794369440571406334356954699987, -4252014073217248706794369440571366324632667587684⟩,
   ⟨403504417749724589869109577401842521256436360047, 403504417749724589869109577402645120029010909909⟩⟩

theorem yDenominator_checked : qData.mul ellData = yDenominator := by decide

def yDenominatorInv : DyadicJet5Enclosure precision :=
  ⟨⟨2108503921138832087221542866146931801441332748404, 2108503921138832087221542866146931812383996204308⟩,
   ⟨2545345376081063551791249366023755705473925694, 2545345376081063551791249366023803958489758252⟩,
   ⟨1175108136965699594425487423621253790314575833728, 1175108136965699594425487423621254216828049014557⟩,
   ⟨27682657727924554397272142082346206002035634183, 27682657727924554397272142082351439409957429862⟩,
   ⟨12779695707570134853916346646975525181607285076054, 12779695707570134853916346646975611433985396271938⟩,
   ⟨-448164020610940215259094152617850797759943993649, -448164020610940215259094152616119271862615972087⟩⟩

theorem yDenominatorInv_checked : yDenominator.inv = yDenominatorInv := by decide

def yCorrection : DyadicJet5Enclosure precision :=
  ⟨⟨3165730921975805690978045145457355712637022203, 3165730921975805690978045145457356840238541423⟩,
   ⟨1461485673111963690177312200597413984363154981126, 1461485673111963690177312200597413999641023065839⟩,
   ⟨-14740029890937347422637524884909354349556046298, -14740029890937347422637524884909245351532449007⟩,
   ⟨-6804715266654565962741707107835144258042081836624, -6804715266654565962741707107835142975092268535879⟩,
   ⟨263300686256359760643399398650784557888083789933, 263300686256359760643399398650803097506523131948⟩,
   ⟨121548566697285950497288297728407845681091744362307, 121548566697285950497288297728408200921112547069025⟩⟩

theorem yCorrection_checked : yNumerator.mul yDenominatorInv = yCorrection := by decide

def ySum : DyadicJet5Enclosure precision :=
  ⟨⟨6331473370622869194598116286542490383615030475, 6331473370622869194598116286542491511216680768⟩,
   ⟨2922987310442866608380997033313697004019087524102, 2922987310442866608380997033313697019296955608815⟩,
   ⟨-14740029890937347422637524884909354349556046298, -14740029890937347422637524884909245351532449007⟩,
   ⟨-6804715266654565962741707107835144258042081836624, -6804715266654565962741707107835142975092268535879⟩,
   ⟨263300686256359760643399398650784557888083789933, 263300686256359760643399398650803097506523131948⟩,
   ⟨121548566697285950497288297728407845681091744362307, 121548566697285950497288297728408200921112547069025⟩⟩

theorem ySum_checked : alphaJet.add yCorrection = ySum := by decide

def yJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨18268770466636286477546060408953536099085598152, 18268770466636286477546060408953539392312715425⟩,
   ⟨8433958594714585236907999009066037460820925715482, 8433958594714585236907999009066037523211349938141⟩,
   ⟨-42530736052420798547661488428319598329658777625, -42530736052420798547661488428319283735519972093⟩,
   ⟨-19634257939727925154719254135221921657522321070676, -19634257939727925154719254135221917913091055553621⟩,
   ⟨759725188649422140700959169840259974003068517609, 759725188649422140700959169840313469683388740065⟩,
   ⟨350715028802671700510115491769755742342934181601309, 350715028802671700510115491769756768110273170091293⟩⟩

theorem yJetBox_checked : yConstant.mul ySum = yJetBox := by decide

def qJetBox : DyadicJet5Enclosure precision :=
  ⟨⟨1582874106005253552182668287825732381076995498, 1582874106005253552182668287825732940102058370⟩,
   ⟨126630850619743249020233341174841845897315017202, 126630850619743249020233341174841847769125195478⟩,
   ⟨221314524607007466789834433436025195760076745, 221314524607007466789834433436026633823627416⟩,
   ⟨17705596808118317863179685074883424752435764010, 17705596808118317863179685074883428338708470004⟩,
   ⟨104362266605305867120722042765871393188335998, 104362266605305867120722042765878145430604468⟩,
   ⟨8349290430043719010106249004370552396340747351, 8349290430043719010106249004370574575818246534⟩⟩

theorem qJetBox_checked : E8TAxisReparamInterval.eval xJetBox yJetBox = qJetBox := by decide

theorem onePlusZBox_eq : onePlusZBox centerAInput = onePlusZ := by
  simp only [onePlusZBox, one_checked, zData_checked, onePlusZ_checked]

theorem rBox_eq : rBox centerAInput = rData := by
  simp only [rBox, one_checked, zData_checked, onePlusZBox_eq, negativeZ_checked, rNumerator_checked, onePlusZInv_checked, rData_checked]

theorem qBox_eq : qBox centerAInput = qData := by
  simp only [qBox, four_checked, zData_checked, onePlusZBox_eq, qNumerator_checked, qDenominator_checked, qDenominatorInv_checked, qData_checked]

theorem l1Box_eq : l1Box centerAInput = l1Data := by
  simp only [l1Box, onePlusZBox_eq, l1Data_checked]

theorem ellBox_eq : ellBox centerAInput = ellData := by
  simp only [ellBox, alphaJet_checked, l1Box_eq, ellData_checked]

theorem hBox_eq : hBox centerAInput = hData := by
  simp only [hBox, l1Box_eq, two_checked, alphaJet_checked, zData_checked, onePlusZBox_eq, twiceAlpha_checked, twiceAlphaZ_checked, onePlusZInv_checked, hCorrection_checked, hData_checked]

theorem xBox_eq : xBox centerAInput = xJetBox := by
  simp only [xBox, logtwo_checked, rBox_eq, two_checked, hBox_eq, xNumerator_checked, xDenominator_checked, xDenominatorInv_checked, xJetBox_checked]

theorem yBox_eq : yBox centerAInput = yJetBox := by
  simp only [yBox, two_checked, logtwo_checked, alphaJet_checked, rBox_eq, hBox_eq, qBox_eq, ellBox_eq, logtwoInv_checked, yConstant_checked, yNumerator_checked, yDenominator_checked, yDenominatorInv_checked, yCorrection_checked, ySum_checked, yJetBox_checked]

theorem stable_eval_eq :
    E8TAxisReparamInterval.eval (xBox centerAInput) (yBox centerAInput) = qJetBox := by
  rw [xBox_eq, yBox_eq, qJetBox_checked]

theorem denominatorsPositive : DenominatorsPositive centerAInput := by
  simp only [DenominatorsPositive, onePlusZBox_eq, qDenominator_checked,
    two_checked, hBox_eq, xDenominator_checked, qBox_eq, ellBox_eq, yDenominator_checked]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem yPrime_pos : 0 < (yBox centerAInput).d1.lo := by
  rw [yBox_eq]
  decide

theorem qJetBox_contains {a : ℝ} (ha : centerAInput.alpha.Contains a) (hapos : 0 < a) :
    qJetBox.Contains
      (E8InverseJet5Bridge.e8QJet5 E8InverseJet5Bridge.e8ThetaCanonicalJet5)
      (E8TAxisStableScalar.Y a) := by
  rw [← stable_eval_eq]
  exact checked_stable_contains_canonical
    centerA_primitive_checks.1 centerA_primitive_checks.2
    E8TAxisProd0018StableWitnesses.logTwo_checked denominatorsPositive yPrime_pos ha hapos

#print axioms stable_eval_eq
#print axioms qJetBox_contains
end GeneralCK.Certificates.E8TAxisProd0018GraphCenterA

end


