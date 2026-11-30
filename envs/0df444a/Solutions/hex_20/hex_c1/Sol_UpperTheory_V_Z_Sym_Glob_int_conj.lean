-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.int_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:24:21.255413+00:00
-- url     : https://prove2.me/submissions/763488a3-adac-47e3-8a32-0ab1013bb15e

import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Definitions.hex_b4.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSStab
import Theorems.hex_20.hex_d1.Thm_UpperTheory_V_Z_Sym_Glob_mem_KD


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
variable {F : Type} [Field F] [NumberField F]
variable {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution (y k : DA Δ) (hk : ∀ v, k.1 v ∈ KD (cv v Δ) (Ov v)) {n n' : ℕ}
    (h : ∀ v i j, IsIntegral (Ov v) ((n : Lsq (Kv v) (cv v Δ)) * mt (y.1 v) i j))
    (h' : ∀ v i j, IsIntegral (Ov v) ((n' : Lsq (Kv v) (cv v Δ)) * mt (y⁻¹.1 v) i j)) (v : Pl F) (i j : Fin 2) :
    IsIntegral (Ov v) (((n * n' : ℕ) : Lsq (Kv v) (cv v Δ)) * mt ((y * k * y⁻¹).1 v) i j) := by
  have e : mt ((y * k * y⁻¹).1 v) = mt (y.1 v) * mt (k.1 v) * mt (y⁻¹.1 v) := rfl
  have hk' := (mem_KD.1 (hk v)).1
  have := (((h v i 0).mul (hk' 0 0)).add ((h v i 1).mul (hk' 1 0))).mul (h' v 0 j) |>.add
    ((((h v i 0).mul (hk' 0 1)).add ((h v i 1).mul (hk' 1 1))).mul (h' v 1 j))
  convert this using 1
  rw [e]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_mul]
  ring
end UpperTheory.V.Z.Sym.Glob
