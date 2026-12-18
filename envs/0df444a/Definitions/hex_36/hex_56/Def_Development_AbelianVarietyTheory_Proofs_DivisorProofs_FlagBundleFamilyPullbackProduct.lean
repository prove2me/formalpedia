-- Prove2me | Definitions.hex_36.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleFamilyPullbackProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleFamilyPullbackProduct
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T03:01:59.5568+00:00
-- url     : https://prove2.me/theorems/36561c2b-269f-5e2c-92e6-49e31b0fcec8
-- title:
--   Flag Bundle Family Pullback Product
-- statement:
--   Definitions and structural lemmas for Flag Bundle Family Pullback Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleFamilyPullbackProduct.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootIdx
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPermApplyZero
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdIoiSubEqAntisymmMonomial
import Theorems.hex_23.hex_78.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_blockInv
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_30.hex_46.Thm_GlobalTheory_FlagChain_IsCov_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR
open GlobalTheory.BcEigen
open GlobalTheory.BlockPoint
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BcEigen.FlagTele
section Algebra
variable {ι : Type} (r : ι → ℕ)
def blockInv (a : ι) : Subalgebra ℝ (MvPolynomial (Σ a, Fin (r a)) ℝ) :=
  ⨅ (i : Fin (r a)) (i' : Fin (r a)) (_ : (i' : ℕ) = i + 1),
    AlgHom.equalizer (mid (⟨a, i⟩ : Σ a, Fin (r a)) ⟨a, i'⟩) (AlgHom.id ℝ _) ⊓
      AlgHom.equalizer (rename (Equiv.swap (⟨a, i⟩ : Σ a, Fin (r a)) ⟨a, i'⟩)) (AlgHom.id ℝ _)
variable [Fintype ι]
end Algebra
end GlobalTheory.BcEigen.FlagTele
end


