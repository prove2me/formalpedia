-- Prove2me | Definitions.hex_80.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_DtExistsScaleFin
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_DtExistsScaleFin
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T02:32:30.50957+00:00
-- url     : https://prove2.me/theorems/80d11255-6d9e-547e-a486-2dc28d7c5ce2
-- title:
--   Dt Exists Scale Fin
-- statement:
--   Definitions and structural lemmas for Dt Exists Scale Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/LatticeIndices/DtExistsScaleFin.lean

import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
import Definitions.hex_ae.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_MatIdxB
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_4d.hex_8c.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_mem_Lat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GroundTheory.Automorphic ValuativeRel
namespace PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
def LatO (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Submodule 𝒪[k] (Matrix (Fin n) (Fin n) k) where
  carrier := Lat Z 0
  add_mem' := (Lat Z 0).add_mem
  zero_mem' := (Lat Z 0).zero_mem
  smul_mem' c x hx := by
    obtain ⟨hB, hv⟩ := (mem_Lat).1 hx
    refine (mem_Lat).2 ⟨fun a ha => ?_, fun i j => ?_⟩
    · have e : c • x = (c : k) • x := rfl
      rw [e, Matrix.mul_smul, Matrix.smul_mul, hB a ha]
    · have e : (c • x) i j = (c : k) * x i j := rfl
      rw [e, map_mul]
      have h1 : valuation k (c : k) ≤ 1 := (Valuation.mem_integer_iff _ _).mp c.2
      calc valuation k (c : k) * valuation k (x i j) ≤ 1 * valuation k (pi k) ^ 0 :=
            mul_le_mul' h1 (hv i j)
        _ = valuation k (pi k) ^ 0 := one_mul _
instance (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Module.Finite 𝒪[k] (LatO Z) := by
  let L : Matrix (Fin n) (Fin n) 𝒪[k] →ₗ[𝒪[k]] Matrix (Fin n) (Fin n) k :=
    (Algebra.linearMap 𝒪[k] k).mapMatrix
  have hle : LatO Z ≤ LinearMap.range L := by
    intro x hx
    refine ⟨Matrix.of fun i j => ⟨x i j, ?_⟩, ?_⟩
    · have h := (mem_Lat.1 hx).2 i j
      rw [pow_zero] at h
      exact (Valuation.mem_integer_iff _ _).mpr h
    · ext i j; rfl
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
instance (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Module.IsTorsionFree 𝒪[k] (LatO Z) :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    have h' : (r : k) • (m : Matrix (Fin n) (Fin n) k) = 0 := congrArg Subtype.val h
    rcases smul_eq_zero.1 h' with h1 | h1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext h1)
example (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Module.Free 𝒪[k] (LatO Z) := inferInstance
theorem LatO_le (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) {x : Matrix (Fin n) (Fin n) k} (hx : x ∈ LatO Z) :
    x ∈ Subalgebra.centralizer k (Z : Set (Matrix (Fin n) (Fin n) k)) :=
  (Subalgebra.mem_centralizer_iff k).2 fun a ha => hx.1 a ha
end PositivityTheory.RgUd.T.Desc.SLT.Bi


