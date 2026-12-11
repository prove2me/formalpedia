-- Prove2me | Definitions.hex_d3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinkowskiWeylOrthantConeIntegralConstraints
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinkowskiWeylOrthantConeIntegralConstraints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:04:06.415709+00:00
-- url     : https://prove2.me/theorems/d35e4f8c-5c0e-5cca-9d7c-dc04113c353f
-- title:
--   Minkowski Weyl Orthant Cone Integral Constraints
-- statement:
--   Definitions and structural lemmas for Minkowski Weyl Orthant Cone Integral Constraints, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinkowskiWeylOrthantConeIntegralConstraints.lean

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_f4.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GordanIntegerMultiple_ExistsIntMultiple
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
set_option autoImplicit false
namespace GlobalTheory.MinkWeylReal
open Finset GordanGenProof
noncomputable def dotR {n : ℕ} (a : Fin n → ℚ) (x : Fin n → ℝ) : ℝ := ∑ i, (a i : ℝ) * x i
noncomputable def castR {n : ℕ} (w : Fin n → ℚ) : Fin n → ℝ := fun i => (w i : ℝ)
def rcone {n : ℕ} (T : Finset (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {x | ∃ c : (Fin n → ℚ) → ℝ, (∀ y ∈ T, 0 ≤ c y) ∧ x = ∑ y ∈ T, c y • castR y}
noncomputable def sysX {n : ℕ} (A G : Finset (Fin n → ℤ)) : Finset (Fin n → ℚ) :=
  ((Finset.univ.image fun i : Fin n => (Pi.single i 1 : Fin n → ℚ)) ∪
    (A.image fun a => -GordanCones.toQ a)) ∪ (G.image GordanCones.toQ) ∪
    (G.image fun g => -GordanCones.toQ g)
end GlobalTheory.MinkWeylReal


