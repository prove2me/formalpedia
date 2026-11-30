-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.den_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:32:43.510161+00:00
-- url     : https://prove2.me/submissions/cb0ae772-2402-436f-9f6a-728d62ec2a5f

import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_40.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKGlob
import Theorems.hex_52.hex_ef.Thm_UpperTheory_V_Z_Sym_Glob_FK_den_glob
import Theorems.hex_73.hex_b5.Thm_UpperTheory_V_Z_Sym_Glob_FK_den_loc
import Theorems.hex_70.hex_cd.Thm_UpperTheory_V_Z_Sym_Glob_FK_int_cD
import Theorems.hex_24.hex_2a.Thm_UpperTheory_V_Z_Sym_Glob_FK_mem_RR
import Theorems.hex_91.hex_5e.Thm_UpperTheory_V_Z_Sym_Glob_FK_den_mat
import Theorems.hex_86.hex_af.Thm_UpperTheory_V_Z_Sym_Glob_FK_mem_KD
import Theorems.hex_2f.hex_21.Thm_UpperTheory_V_Z_Sym_Glob_FK_shape_mt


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
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F]
variable {Δ : F}
variable (Δ)
variable {Δ}
namespace UpperTheory.V.Z.Sym.Glob.FK
theorem _root_.solution (g : DA Δ) : ∃ n : ℕ, n ≠ 0 ∧ (n : MM Δ) * rho Δ g ∈ RR Δ := by
  obtain ⟨c, hc0, hc⟩ := den_glob Δ
  have hT : {v : Pl F | g.1 v ∉ KD (cv v Δ) (Ov v)}.Finite := Filter.eventually_cofinite.1 g.2
  choose n hn0 hn using fun v : Pl F => den_mat (Ov v) (c := c)
    (by rw [← map_natCast (cv v)]; exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hc0)) (int_cD hc v) (den_loc v) (shape_mt (g.1 v))
  refine ⟨∏ v ∈ hT.toFinset, n v, Finset.prod_ne_zero_iff.2 fun v _ => hn0 v, mem_RR.2 fun v => ?_⟩
  rw [← nsmul_eq_mul, Pi.smul_apply]
  by_cases hv : g.1 v ∈ KD (cv v Δ) (Ov v)
  · exact nsmul_mem ((mem_KD _ _).1 hv).1 _
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (hT.mem_toFinset.2 hv)
    rw [hk, mul_nsmul, nsmul_eq_mul (n v)]
    exact nsmul_mem (hn v) k
end UpperTheory.V.Z.Sym.Glob.FK
