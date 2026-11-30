-- Prove2me | solution 1 for GlobalTheory.SW.Supp.ip_heis_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:25:50.119431+00:00
-- url     : https://prove2.me/submissions/f2483e1f-6f69-4ba5-a710-64db1d78f46c

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionOverlapEqZeroOutsideLevel
import Theorems.hex_67.hex_5b.Thm_GlobalTheory_SW_Supp_ip_heis_vac
import Theorems.hex_4e.hex_e5.Thm_GlobalTheory_SW_TensVac_ip_smul_left
import Theorems.hex_74.hex_8f.Thm_GlobalTheory_SW_TensVac_ip_smul_right
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul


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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Supp
open Lev TensVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
variable {D : Level X}
variable {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}
  (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (hn : Even n)
include idx hs hn
namespace GlobalTheory.SW.Supp
theorem _root_.solution (hA : Good X w A) (hA' : Good X w A') {v v' : TF n g}
    (hv : IsVac X bas w A v) (hv' : IsVac X bas w A' v') {y z}
    (ht : ∀ a ∈ A, a + (-y + z) ∉ A') : SW.ip (heisG X bas z v') (heisG X bas y v) = 0 := by
  rw [← (laws idx hs hn (-y) (laws idx hs hn z hv'.1).1).2.2.2 _ (laws idx hs hn y hv.1).1,
    (laws idx hs hn (-y) hv'.1).2.2.1, (laws idx hs hn (-y) hv.1).2.2.1, neg_add_cancel,
    (laws idx hs hn 0 hv.1).2.1, ip_smul_left _ (laws idx hs hn _ hv'.1).1 (sb_smul _ hv.1),
    ip_smul_right _ (laws idx hs hn _ hv'.1).1 hv.1, ip_heis_vac idx hs hn hA hA' hv hv' ht,
    mul_zero, mul_zero]
end GlobalTheory.SW.Supp
