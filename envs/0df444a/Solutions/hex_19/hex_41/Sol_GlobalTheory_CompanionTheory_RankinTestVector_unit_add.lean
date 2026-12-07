-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinTestVector.unit_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:33:36.371002+00:00
-- url     : https://prove2.me/submissions/b829ee90-98bf-4522-b98f-15ba1d0d2ab9

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fe.hex_c2.Thm_GroundTheory_LocalField_ord_add_eq
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinTestVector
theorem _root_.solution {y t : F} {n : ℕ} (hn : 1 ≤ n) (hy : y ≠ 0) (h0 : ord y = 0)
    (ht : t ∈ valBall F n) : y + t ≠ 0 ∧ ord (y + t) = 0 := by
  have h1 : t ∈ valBall F (ord y + 1) := by
    rw [h0]
    exact valBall_antitone (by omega) ht
  obtain ⟨h2, h3⟩ := ord_add_eq hy h1
  exact ⟨h2, h3.trans h0⟩
end GlobalTheory.CompanionTheory.RankinTestVector
