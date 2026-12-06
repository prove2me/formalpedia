-- Prove2me | Definitions.hex_81.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_OnePlace
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_OnePlace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:23:13.065496+00:00
-- url     : https://prove2.me/theorems/81e417dd-c4c1-5786-834a-3a47b9926fc1
-- title:
--   One Place
-- statement:
--   Definitions and structural lemmas for One Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/OnePlace.lean

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
open scoped InnerProductSpace
noncomputable section
namespace UpperTheory.V.Z.GSp4Splitting.OnePlaceCyclotomic
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E1 E2 : Fin n → Fin n → Module.End ℂ V}
variable (E1 E2) in

def cyc (x : V) : Submodule ℂ V where
  carrier := {y | ∃ a ∈ alg E1 E2, a x = y}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, rfl⟩
  zero_mem' := ⟨0, zero_mem _, rfl⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    exact ⟨c • a, Subalgebra.smul_mem _ ha c, rfl⟩
section Res
variable {X : Submodule ℂ V}
end Res
end UpperTheory.V.Z.GSp4Splitting.OnePlaceCyclotomic


