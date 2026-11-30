-- Prove2me | solution 1 for GlobalTheory.SW.Supp.ip_heis_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:00:10.172555+00:00
-- url     : https://prove2.me/submissions/5a07e1f2-c660-43d6-bdf9-094cb36abe6b

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaTestFunctionOverlapEqZeroOutsideLevel
import Theorems.hex_f8.hex_53.Thm_GlobalTheory_SW_TensVac_Good_ip_eq_zero
import Theorems.hex_4e.hex_e5.Thm_GlobalTheory_SW_TensVac_ip_smul_left
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws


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
theorem _root_.solution (hA : Good X w A) {v : TF n g} (hv : IsVac X bas w A v) {y}
    (hy : y ∉ A) : SW.ip (heisG X bas y v) v = 0 := by
  have h := hA.ip_eq_zero idx hs hn hv hy
  rw [ip_smul_left _ (laws idx hs hn y hv.1).1 hv.1] at h
  exact (mul_eq_zero.1 h).resolve_left (Complex.exp_ne_zero _)
end GlobalTheory.SW.Supp
