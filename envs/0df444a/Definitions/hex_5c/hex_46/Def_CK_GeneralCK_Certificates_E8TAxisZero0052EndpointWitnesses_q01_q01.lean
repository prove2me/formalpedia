-- Prove2me | Definitions.hex_5c.hex_46.Def_CK_GeneralCK_Certificates_E8TAxisZero0052EndpointWitnesses_q01_q01
-- name    : CK_GeneralCK_Certificates_E8TAxisZero0052EndpointWitnesses_q01_q01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-30T22:56:57.109363+00:00
-- url     : https://prove2.me/theorems/5c465a0f-b752-4216-b16a-89cf9e2b5ae3
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisZero0052EndpointWitnesses (piece 2 of 4) (piece 2 of 4)` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisZero0052EndpointWitnesses (piece 2 of 4) (piece 2 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisZero0052EndpointWitnesses (piece 2 of 4) (piece 2 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisZero0052EndpointWitnesses (piece 2 of 4) (piece 2 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisZero0052EndpointWitnesses (piece 2 of 4) (piece 2 of 4).lean)

import Definitions.hex_73.hex_91.Def_CK_GeneralCK_Certificates_E8TAxisZero0052EndpointWitnesses_q01_q00

namespace GeneralCK.Certificates.E8TAxisZero0052EndpointWitnesses
open Set DyadicInterval E8TAxisStableInterval E8TAxisStableScalar
open E8TAxisFirstCellInverseCoverage E8TAxisZero0052Geometry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem centerDUpper_denominators : DenominatorsPositive centerDUpperInput := by
  unfold DenominatorsPositive
  decide +kernel

theorem centerDUpper_yBox_eq : (yBox centerDUpperInput).d0 = centerDUpperYBox := by decide +kernel

theorem centerDUpper_contains :
    centerDUpperYBox.Contains (Y (upper E8TAxisZero0052PaddedInputs.centerDInput.alpha)) := by
  have e : upper E8TAxisZero0052PaddedInputs.centerDInput.alpha = ((876906193579724784222253173988686333103972841929 : ℤ) : ℝ) / (scale precision : ℝ) := rfl
  have ha : centerDUpperInput.alpha.Contains (upper E8TAxisZero0052PaddedInputs.centerDInput.alpha) := by
    rw [e]; exact point_contains precision 876906193579724784222253173988686333103972841929
  have h := checked_yBox_d0_contains (i := centerDUpperInput) (we := centerDUpperExpWitness)
    (wl := fastLogWitness) (wL := fastLogWitness)
    centerDUpper_primitive_checks.1 centerDUpper_primitive_checks.2 endpointLogTwo_checked
    centerDUpper_denominators ha
  rw [centerDUpper_yBox_eq] at h
  exact h

def wholeBLowerAlpha : DyadicInterval precision := ⟨2215929949949202375694063104874887815254848160424, 2215929949949202375694063104874887815254848160424⟩
def wholeBLowerExp : DyadicInterval precision := ⟨70444002772177930070674313482323917891336643048, 70444002772177930070674313482323917891336774121⟩
def wholeBLowerLog : DyadicInterval precision := ⟨68798964620298951320326275511361483815539510972, 68798964620298951320326275511361483815539638073⟩
def wholeBLowerYBox : DyadicInterval precision := ⟨8997369454818371090191434751409617339756780787336, 8997369454818371090191434751409617339756791710721⟩
def wholeBLowerInput : Inputs precision :=
  ⟨wholeBLowerAlpha, wholeBLowerExp, wholeBLowerLog, endpointLogTwo⟩
def wholeBLowerExpWitness : ExpWitness precision :=
  ⟨70444002772177930070674313482323917891336643048, scale precision, 70444002772177930070674313482323917891336774121, scale precision,
    0, 1024, 0, 1024, ⟨-4431859899898404751388126209749775630509697682117, -4431859899898404751388126209749775630509697679958⟩, ⟨-4431859899898404751388126209749775630509694962747, -4431859899898404751388126209749775630509694960592⟩⟩

theorem wholeBLower_primitive_checks :
    expBoxCheck ((ofInt precision (-2)).mul wholeBLowerAlpha) wholeBLowerExp wholeBLowerExpWitness = true ∧
    logBoxCheck ((ofInt precision 1).add wholeBLowerExp) wholeBLowerLog fastLogWitness = true := by decide +kernel

theorem wholeBLower_denominators : DenominatorsPositive wholeBLowerInput := by
  unfold DenominatorsPositive
  decide +kernel

theorem wholeBLower_yBox_eq : (yBox wholeBLowerInput).d0 = wholeBLowerYBox := by decide +kernel

theorem wholeBLower_contains :
    wholeBLowerYBox.Contains (Y (lower E8TAxisZero0052PaddedInputs.wholeBInput.alpha)) := by
  have e : lower E8TAxisZero0052PaddedInputs.wholeBInput.alpha = ((2215929949949202375694063104874887815254848160424 : ℤ) : ℝ) / (scale precision : ℝ) := rfl
  have ha : wholeBLowerInput.alpha.Contains (lower E8TAxisZero0052PaddedInputs.wholeBInput.alpha) := by
    rw [e]; exact point_contains precision 2215929949949202375694063104874887815254848160424
  have h := checked_yBox_d0_contains (i := wholeBLowerInput) (we := wholeBLowerExpWitness)
    (wl := fastLogWitness) (wL := fastLogWitness)
    wholeBLower_primitive_checks.1 wholeBLower_primitive_checks.2 endpointLogTwo_checked
    wholeBLower_denominators ha
  rw [wholeBLower_yBox_eq] at h
  exact h

def wholeBUpperAlpha : DyadicInterval precision := ⟨2252979123662759141363780668401055367421000105189, 2252979123662759141363780668401055367421000105189⟩
def wholeBUpperExp : DyadicInterval precision := ⟨66961508920173399729056217016390023978043092440, 66961508920173399729056217016390023978043223513⟩
end GeneralCK.Certificates.E8TAxisZero0052EndpointWitnesses


