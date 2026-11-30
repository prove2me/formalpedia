-- Prove2me | Definitions.hex_7d.hex_89.Def_CK_GeneralCK_Certificates_E8TAxisZero0053EndpointWitnesses_q01_q00
-- name    : CK_GeneralCK_Certificates_E8TAxisZero0053EndpointWitnesses_q01_q00
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-30T20:25:26.629075+00:00
-- url     : https://prove2.me/theorems/7d895a6a-22b3-475e-9ac4-f4ed65ed8fe6
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisZero0053EndpointWitnesses (piece 2 of 4) (piece 1 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisZero0053EndpointWitnesses (piece 2 of 4) (piece 1 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisZero0053EndpointWitnesses (piece 2 of 4) (piece 1 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisZero0053EndpointWitnesses (piece 2 of 4) (piece 1 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisZero0053EndpointWitnesses (piece 2 of 4) (piece 1 of 4).lean)

import Definitions.hex_a7.hex_99.Def_CK_GeneralCK_Certificates_E8TAxisZero0053EndpointWitnesses_q00


namespace GeneralCK.Certificates.E8TAxisZero0053EndpointWitnesses
open Set DyadicInterval E8TAxisStableInterval E8TAxisStableScalar
open E8TAxisFirstCellInverseCoverage E8TAxisZero0053Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
def centerDLowerLog : DyadicInterval precision := ⟨390547930354595539952804600044570645259834631480, 390547930354595539952804600044570645259834733867⟩
def centerDLowerYBox : DyadicInterval precision := ⟨4472423369863395883284244913866937959368902323694, 4472423369863395883284244913866937959368904354866⟩
def centerDLowerInput : Inputs precision :=
  ⟨centerDLowerAlpha, centerDLowerExp, centerDLowerLog, endpointLogTwo⟩
def centerDLowerExpWitness : ExpWitness precision :=
  ⟨447705727508954974656542730347776285725748382097, scale precision, 447705727508954974656542730347776285725748513170, scale precision,
    0, 1024, 0, 1024, ⟨-1729078540322210327480336593388740308068025357807, -1729078540322210327480336593388740308068025355746⟩, ⟨-1729078540322210327480336593388740308068024929925, -1729078540322210327480336593388740308068024927868⟩⟩

theorem centerDLower_primitive_checks :
    expBoxCheck ((ofInt precision (-2)).mul centerDLowerAlpha) centerDLowerExp centerDLowerExpWitness = true ∧
    logBoxCheck ((ofInt precision 1).add centerDLowerExp) centerDLowerLog fastLogWitness = true := by decide +kernel

theorem centerDLower_denominators : DenominatorsPositive centerDLowerInput := by
  unfold DenominatorsPositive
  decide +kernel

theorem centerDLower_yBox_eq : (yBox centerDLowerInput).d0 = centerDLowerYBox := by decide +kernel

theorem centerDLower_contains :
    centerDLowerYBox.Contains (Y (lower E8TAxisZero0053PaddedInputs.centerDInput.alpha)) := by
  have e : lower E8TAxisZero0053PaddedInputs.centerDInput.alpha = ((864539270161105163740168296694370154034012570949 : ℤ) : ℝ) / (scale precision : ℝ) := rfl
  have ha : centerDLowerInput.alpha.Contains (lower E8TAxisZero0053PaddedInputs.centerDInput.alpha) := by
    rw [e]; exact point_contains precision 864539270161105163740168296694370154034012570949
  have h := checked_yBox_d0_contains (i := centerDLowerInput) (we := centerDLowerExpWitness)
    (wl := fastLogWitness) (wL := fastLogWitness)
    centerDLower_primitive_checks.1 centerDLower_primitive_checks.2 endpointLogTwo_checked
    centerDLower_denominators ha
  rw [centerDLower_yBox_eq] at h
  exact h

def centerDUpperAlpha : DyadicInterval precision := ⟨864539270161105163740168296694370154034046125382, 864539270161105163740168296694370154034046125382⟩
def centerDUpperExp : DyadicInterval precision := ⟨447705727508954974656542730347776285725727824457, 447705727508954974656542730347776285725727955530⟩
def centerDUpperLog : DyadicInterval precision := ⟨390547930354595539952804600044570645259818894566, 390547930354595539952804600044570645259818996961⟩
def centerDUpperYBox : DyadicInterval precision := ⟨4472423369863395883284244913866937959369045280210, 4472423369863395883284244913866937959369047311414⟩
def centerDUpperInput : Inputs precision :=
  ⟨centerDUpperAlpha, centerDUpperExp, centerDUpperLog, endpointLogTwo⟩
def centerDUpperExpWitness : ExpWitness precision :=
  ⟨447705727508954974656542730347776285725727824457, scale precision, 447705727508954974656542730347776285725727955530, scale precision,
    0, 1024, 0, 1024, ⟨-1729078540322210327480336593388740308068092466673, -1729078540322210327480336593388740308068092464616⟩, ⟨-1729078540322210327480336593388740308068092038797, -1729078540322210327480336593388740308068092036732⟩⟩

theorem centerDUpper_primitive_checks :
    expBoxCheck ((ofInt precision (-2)).mul centerDUpperAlpha) centerDUpperExp centerDUpperExpWitness = true ∧
    logBoxCheck ((ofInt precision 1).add centerDUpperExp) centerDUpperLog fastLogWitness = true := by decide +kernel

end GeneralCK.Certificates.E8TAxisZero0053EndpointWitnesses


