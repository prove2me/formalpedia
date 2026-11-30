-- Prove2me | Definitions.hex_28.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormMulLeOfIrreducible
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormMulLeOfIrreducible
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:06:10.297056+00:00
-- url     : https://prove2.me/theorems/282b5116-1159-5950-90fe-682945e930ec
-- title:
--   Norm Mul Le Of Irreducible
-- statement:
--   Definitions and structural lemmas for Norm Mul Le Of Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormMulLeOfIrreducible.lean

import Mathlib
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
namespace GlobalTheory.ZH.TestSpan
section Abstract
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]
end Abstract
section System
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {p : ℕ} [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p)
def bdd (H : AddSubgroup S.Gam) (δ : ℝ) (hδ : 0 ≤ δ) : Submodule (OO p) (S.J → PadicAlgCl p) where
  carrier := {e | ∀ a ∈ H, ‖e ⬝ᵥ (fun i => y₀ ⟨S.ev a i, S.ev_mem a i⟩)‖ ≤ δ}
  add_mem' := fun {e e'} he he' a ha => by
    rw [add_dotProduct]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (he a ha) (he' a ha))
  zero_mem' := fun a _ => by simpa using hδ
  smul_mem' := fun c e he a ha => by
    change ‖((c : PadicAlgCl p) • e) ⬝ᵥ _‖ ≤ δ
    rw [smul_dotProduct, smul_eq_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right ((mem_OO_iff _).1 c.2) (norm_nonneg _)).trans (by simpa using he a ha)
variable {y₀} (τ : S.Test p y₀)
end System
end GlobalTheory.ZH.TestSpan


