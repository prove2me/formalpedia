-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.OrbitSumPf.orthogonal_lattice_map_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:46:24.0766+00:00
-- url     : https://prove2.me/submissions/9f0f2863-926d-4134-a19d-0ab18dd12833

import Mathlib
import Definitions.hex_7b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeSameGenus
import Definitions.hex_04.hex_a9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteRepSetOfOrtho
import Definitions.hex_f2.hex_1a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AutSubApplyMem
import Definitions.hex_a1.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSmulMem
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_ed.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeMapExtension
import Theorems.hex_c9.hex_e0.Thm_Formalism_HermitianLattices_Ext_L3_SplitBAux_gmap_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.OrbitSumPf
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {V1 : Type} [AddCommGroup V1] [Module K V1] [FiniteDimensional K V1] [Module (𝓞 K) V1]
  [IsScalarTower (𝓞 K) K V1]
variable {h1 : V1 →ₗ⋆[K] V1 →ₗ[K] K} {z : V1}
variable (hz0 : h1 z z ≠ 0)
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.OrbitSumPf
theorem _root_.solution {σ : V1 ≃ₗ[K] V1} (hσ : σ ∈ hz h1 z) (M : Submodule (𝓞 K) V1) :
    Formalism.HermitianLatticesTheory.gmap (resZ hz0 hσ) (l0 h1 z M) = l0 h1 z (Formalism.HermitianLatticesTheory.gmap σ M) :=
  SplitBAux.gmap_res _ σ hσ.1 hσ.2 rfl
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.OrbitSumPf
