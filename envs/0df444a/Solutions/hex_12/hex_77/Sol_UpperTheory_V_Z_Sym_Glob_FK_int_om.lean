-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.int_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:25:31.489813+00:00
-- url     : https://prove2.me/submissions/a2c13614-afaa-4f86-af2c-760cd9c08505

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
import Theorems.hex_60.hex_68.Thm_UpperTheory_V_Z_Sym_Glob_FK_int_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Glob.FK
open Matrix Loc
variable {K K' : Type} [Field K] [Field K'] {Δ : K}
variable (O : Type) [CommRing O] [Algebra O K]
namespace UpperTheory.V.Z.Sym.Glob.FK
theorem _root_.solution {c : ℕ} (hc : IsIntegral O ((c : K) * Δ)) : IsIntegral O (⟨0, c⟩ : Lsq K Δ) := by
  refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
  have e : (⟨0, c⟩ : Lsq K Δ) ^ 2 = algebraMap K (Lsq K Δ) (c * ((c : K) * Δ)) := by
    refine QuadraticAlgebra.ext ?_ ?_ <;> simp [pow_two] <;> ring
  rw [e, int_alg O]
  exact (isIntegral_natCast c).mul hc
end UpperTheory.V.Z.Sym.Glob.FK
