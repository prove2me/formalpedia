-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.intE_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:29:46.263757+00:00
-- url     : https://prove2.me/submissions/01cc2c26-b61d-4cb3-b2f8-789ed19dca9d

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Theorems.hex_f4.hex_f9.Thm_UpperTheory_V_Z_Sym_Loc_int_denom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution (h : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) :
    (Subalgebra.toSubmodule (integralClosure O (Etau K τ))).FG := by
  classical
  obtain ⟨c, hc, hcx⟩ := int_denom h hτ
  haveI := h.frac
  have hQc : algebraMap O K c ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc)
  refine Submodule.FG.of_le (Submodule.fg_span (R := O) (Set.toFinite
    ({(algebraMap O K c)⁻¹ • (1 : Etau K τ), (algebraMap O K c)⁻¹ • (QuadraticAlgebra.omega : Etau K τ)} :
      Set (Etau K τ)))) ?_
  intro x hx
  have hx' : IsIntegral O x := hx
  obtain ⟨a, b, ha, hb⟩ := hcx x hx'
  have hxeq : x = a • ((algebraMap O K c)⁻¹ • (1 : Etau K τ)) +
      b • ((algebraMap O K c)⁻¹ • (QuadraticAlgebra.omega : Etau K τ)) := by
    rw [← algebraMap_smul K a, ← algebraMap_smul K b, smul_smul, smul_smul, ← ha, ← hb]
    ext
    · simp
      field_simp
    · simp
      field_simp
  rw [hxeq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
end UpperTheory.V.Z.Sym.Loc
