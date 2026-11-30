-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.stab_smul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:23:08.143545+00:00
-- url     : https://prove2.me/submissions/e71cca7d-a3ce-475f-bd05-9e37cd78ca72

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {v : Pl F} {d a : Kv v} (ha : a ∈ v.adicCompletionIntegers F) {x : Lsq (Kv v) d}
    (h : IsIntegral (Ov v) x) : IsIntegral (Ov v) (a • x) := by
  have e : a • x = algebraMap (Ov v) (Lsq (Kv v) d) ⟨a, ha⟩ * x := by
    rw [IsScalarTower.algebraMap_apply (Ov v) (Kv v) (Lsq (Kv v) d), Algebra.smul_def]
    rfl
  rw [e]
  exact isIntegral_algebraMap.mul h
end UpperTheory.V.Z.Sym.Glob
