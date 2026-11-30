-- Prove2me | Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T06:59:46.727192+00:00
-- url     : https://prove2.me/theorems/ec4d44ef-df21-5af0-8172-364ebb37cb07
-- title:
--   Tensor Lattice Vacua Exist Unique
-- statement:
--   Definitions and structural lemmas for Tensor Lattice Vacua Exist Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/TensorLatticeVacuaExistUnique.lean

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExOfPow
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndexStatement
import Theorems.hex_5e.hex_a5.Thm_GlobalTheory_SW_crd_add
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.SW.TensVac
section Product
variable {κ ι : Type} [Fintype κ] [Fintype ι] {φ φ' ψ : Matrix κ ι ℚ → ℂ}
end Product
section Groups
variable {G α : Type} [AddCommGroup G]
end Groups
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
noncomputable def crdHom (hs : IsSympl X bas) :
    Matrix (Fin n) (Fin r) E →+ Matrix (Fin n) (Fin g) ℚ × Matrix (Fin n) (Fin g) ℚ :=
  AddMonoidHom.mk' (fun y => (Matrix.of fun k i => crd X bas (y k) (Sum.inl i),
    Matrix.of fun k i => crd X bas (y k) (Sum.inr i))) fun y y' => by
      refine Prod.ext ?_ ?_ <;> ext k i <;> exact congrFun (crd_add hs (y k) (y' k)) _
variable (X) in

def Good (w : E) (A : AddSubgroup (Matrix (Fin n) (Fin r) E)) : Prop :=
  A.FG ∧ (∀ y, y ∈ A ↔ ∀ y' ∈ A, ∃ k : ℤ, ∑ i, EF X (y i) (y' i) = k) ∧
    ∀ y ∈ A, epsW X w y ^ 2 = 1 ∧ ∀ y' ∈ A, epsW X w (y + y') =
      epsW X w y * epsW X w y' * cexp (-(π * I * ((∑ k, EF X (y k) (y' k) : ℚ) : ℂ)))
variable {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}
variable (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (hn : Even n)
include idx hs hn
end Main
end GlobalTheory.SW.TensVac


