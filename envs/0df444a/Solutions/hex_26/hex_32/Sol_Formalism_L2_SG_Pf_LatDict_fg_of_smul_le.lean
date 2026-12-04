-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.fg_of_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:01:29.681975+00:00
-- url     : https://prove2.me/submissions/703080b6-7210-4bbe-b5f5-3eec1fdaa8d6

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
open Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.Pf.LatDict
theorem _root_.solution {K W : Type} [Field K] [NumberField K] [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] {P L : Submodule (𝓞 K) W} (hL : L.FG) (c : 𝓞 K) (hc : c ≠ 0)
    (h : ∀ y ∈ P, c • y ∈ L) : P.FG := by
  let f : W →ₗ[𝓞 K] W := c • LinearMap.id
  have hf : Function.Injective f := by
    intro a b hab
    have e : ((c : K)) • (a - b) = 0 := by
      rw [IsScalarTower.algebraMap_smul (R := 𝓞 K) K c, smul_sub]
      exact sub_eq_zero.2 hab
    rcases smul_eq_zero.1 e with h0 | h0
    · exact absurd (by exact_mod_cast h0) hc
    · exact sub_eq_zero.1 h0
  have hle : P.map f ≤ L := by
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  have : IsNoetherian (𝓞 K) L := isNoetherian_of_fg_of_noetherian L hL
  have h1 : ((P.map f).comap L.subtype).FG := IsNoetherian.noetherian _
  have h2 : ((P.map f).comap L.subtype).map L.subtype = P.map f := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.2 hle
  exact Submodule.fg_of_fg_map_injective f hf (h2 ▸ h1.map _)
end Formalism.L2.SG.Pf.LatDict
