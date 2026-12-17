-- Prove2me | Definitions.hex_1c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteHomogeneousGeneratorsGradedSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteHomogeneousGeneratorsGradedSubgroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:22:45.522688+00:00
-- url     : https://prove2.me/theorems/1c113f58-d393-5817-8f30-28cb162b986b
-- title:
--   Exists Finite Homogeneous Generators Graded Subgroup
-- statement:
--   Definitions and structural lemmas for Exists Finite Homogeneous Generators Graded Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteHomogeneousGeneratorsGradedSubgroup.lean

import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_74.hex_c0.Thm_GlobalTheory_Published_KawamataViehweg_twist
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HSAmpGen
variable {K : Type} [CommRing K] {D : ℕ}
def twist (x : Fin (D + 1) → K) : MvPolynomial (Fin (D + 1)) ℤ →+* Polynomial K :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial K)) (fun l => Polynomial.C (x l) * Polynomial.X)
def Good (c : ℕ) (A : ℕ → AddSubgroup K) (p : Polynomial K) : Prop :=
  (∀ b < c, p.coeff b = 0) ∧ ∀ q, p.coeff (q + c) ∈ A q
end GlobalTheory.HSAmpGen


