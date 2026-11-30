-- Prove2me | Definitions.hex_7b.hex_00.Def_CK_GeneralCK_Certificates_E8TAxisZero0057EndpointWitnesses_q01_q00
-- name    : CK_GeneralCK_Certificates_E8TAxisZero0057EndpointWitnesses_q01_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T03:58:47.956489+00:00
-- url     : https://prove2.me/theorems/7b00d369-9c88-4f89-8d49-ad867b5e5625
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisZero0057EndpointWitnesses (piece 2 of 4) (piece 1 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisZero0057EndpointWitnesses (piece 2 of 4) (piece 1 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisZero0057EndpointWitnesses (piece 2 of 4) (piece 1 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisZero0057EndpointWitnesses (piece 2 of 4) (piece 1 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisZero0057EndpointWitnesses (piece 2 of 4) (piece 1 of 4).lean)

import Definitions.hex_64.hex_9c.Def_CK_GeneralCK_Certificates_E8TAxisZero0057EndpointWitnesses_q00


namespace GeneralCK.Certificates.E8TAxisZero0057EndpointWitnesses
open Set DyadicInterval E8TAxisStableInterval E8TAxisStableScalar
open E8TAxisFirstCellInverseCoverage E8TAxisZero0057Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
def centerDLowerLog : DyadicInterval precision := ⟨413977501179630865966571380465000388394911660680, 413977501179630865966571380465000388394911761477⟩
def centerDLowerYBox : DyadicInterval precision := ⟨4262332509497078588792465219163972275293360286977, 4262332509497078588792465219163972275293362172839⟩
def centerDLowerInput : Inputs precision :=
  ⟨centerDLowerAlpha, centerDLowerExp, centerDLowerLog, endpointLogTwo⟩
def centerDLowerExpWitness : ExpWitness precision :=
  ⟨478559189448815119699945348173357165094884054232, scale precision, 478559189448815119699945348173357165094884185305, scale precision,
    0, 1024, 0, 1024, ⟨-1631678601101336111988014857656319150646993268265, -1631678601101336111988014857656319150646993266208⟩, ⟨-1631678601101336111988014857656319150646992867971, -1631678601101336111988014857656319150646992865914⟩⟩

theorem centerDLower_primitive_checks :
    expBoxCheck ((ofInt precision (-2)).mul centerDLowerAlpha) centerDLowerExp centerDLowerExpWitness = true ∧
    logBoxCheck ((ofInt precision 1).add centerDLowerExp) centerDLowerLog fastLogWitness = true := by decide +kernel

theorem centerDLower_denominators : DenominatorsPositive centerDLowerInput := by
  unfold DenominatorsPositive
  decide +kernel

theorem centerDLower_yBox_eq : (yBox centerDLowerInput).d0 = centerDLowerYBox := by decide +kernel

theorem centerDLower_contains :
    centerDLowerYBox.Contains (Y (lower E8TAxisZero0057PaddedInputs.centerDInput.alpha)) := by
  have e : lower E8TAxisZero0057PaddedInputs.centerDInput.alpha = ((815839300550668055994007428828159575323496533072 : ℤ) : ℝ) / (scale precision : ℝ) := rfl
  have ha : centerDLowerInput.alpha.Contains (lower E8TAxisZero0057PaddedInputs.centerDInput.alpha) := by
    rw [e]; exact point_contains precision 815839300550668055994007428828159575323496533072
  have h := checked_yBox_d0_contains (i := centerDLowerInput) (we := centerDLowerExpWitness)
    (wl := fastLogWitness) (wL := fastLogWitness)
    centerDLower_primitive_checks.1 centerDLower_primitive_checks.2 endpointLogTwo_checked
    centerDLower_denominators ha
  rw [centerDLower_yBox_eq] at h
  exact h

def centerDUpperAlpha : DyadicInterval precision := ⟨815839300550668055994007428828159575323530087505, 815839300550668055994007428828159575323530087505⟩
def centerDUpperExp : DyadicInterval precision := ⟨478559189448815119699945348173357165094862079871, 478559189448815119699945348173357165094862210944⟩
def centerDUpperLog : DyadicInterval precision := ⟨413977501179630865966571380465000388394895106786, 413977501179630865966571380465000388394895207581⟩
def centerDUpperYBox : DyadicInterval precision := ⟨4262332509497078588792465219163972275293506856296, 4262332509497078588792465219163972275293508742152⟩
def centerDUpperInput : Inputs precision :=
  ⟨centerDUpperAlpha, centerDUpperExp, centerDUpperLog, endpointLogTwo⟩
def centerDUpperExpWitness : ExpWitness precision :=
  ⟨478559189448815119699945348173357165094862079871, scale precision, 478559189448815119699945348173357165094862210944, scale precision,
    0, 1024, 0, 1024, ⟨-1631678601101336111988014857656319150647060377129, -1631678601101336111988014857656319150647060375070⟩, ⟨-1631678601101336111988014857656319150647059976843, -1631678601101336111988014857656319150647059974780⟩⟩

theorem centerDUpper_primitive_checks :
    expBoxCheck ((ofInt precision (-2)).mul centerDUpperAlpha) centerDUpperExp centerDUpperExpWitness = true ∧
    logBoxCheck ((ofInt precision 1).add centerDUpperExp) centerDUpperLog fastLogWitness = true := by decide +kernel

end GeneralCK.Certificates.E8TAxisZero0057EndpointWitnesses


