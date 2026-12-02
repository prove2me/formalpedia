-- Prove2me | Definitions.hex_3c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleDoubledHermitianThetaFamily
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleDoubledHermitianThetaFamily
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T12:25:35.825222+00:00
-- url     : https://prove2.me/theorems/3c53d633-50d5-5a7b-b48f-9e5140e798cc
-- title:
--   Admissible Doubled Hermitian Theta Family
-- statement:
--   Definitions and structural lemmas for Admissible Doubled Hermitian Theta Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AdmissibleDoubledHermitianThetaFamily.lean

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacterStatement
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_62.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariantStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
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
namespace GlobalTheory.SW.DblAdm
variable {E : Type} [Field E] [NumberField E] {n r : ℕ}
variable [IsCMField E]
variable {g : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
def Rep (D : Level X) (hn : r ≤ n) (k : D.J) (y : Matrix (Fin n) (Fin r) E) : Prop :=
  D.Red (fun i => y (Fin.castLE hn i)) k ∧ ∀ j : Fin n, r ≤ (j : ℕ) → Cong X D.𝔪 (y j) 0
end GlobalTheory.SW.DblAdm


