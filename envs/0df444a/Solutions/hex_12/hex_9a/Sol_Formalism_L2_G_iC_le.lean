-- Prove2me | solution 1 for Formalism.L2.G.iC_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:48:02.183446+00:00
-- url     : https://prove2.me/submissions/bcdd894b-06f0-4fc6-9860-5d0409efa95d

import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Theorems.hex_45.hex_6c.Thm_Formalism_L2_G_iC_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_90.hex_12.Thm_Formalism_L2_G_mem_Oc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C]
  (f : K0 p →+* C)
variable (hf : ∀ x : WW p, ‖f (algebraMap (WW p) (K0 p) x)‖ ≤ 1)
include hf
namespace Formalism.L2.G
theorem _root_.solution {x : Kc p} (hx : x ∈ Oc p) : ‖iC f x‖ ≤ 1 := by
  let v : Valuation C NNReal := NormedField.valuation
  let φ : WW p →+* v.integer := (f.comp (algebraMap (WW p) (K0 p))).codRestrict v.integer (fun x => by
    show ‖f (algebraMap (WW p) (K0 p) x)‖₊ ≤ 1
    exact_mod_cast hf x)
  have h1 : IsIntegral v.integer (iC f x) :=
    ((mem_Oc p x).1 hx).map_of_comp_eq φ (iC f) (by
      ext z
      show f (algebraMap (WW p) (K0 p) z) = iC f (algebraMap (WW p) (Kc p) z)
      rw [IsScalarTower.algebraMap_apply (WW p) (K0 p) (Kc p), iC_alg])
  have h2 : v (iC f x) ≤ 1 := (Valuation.integer.integers v).isIntegral_iff_v_le_one.1 h1
  exact_mod_cast h2
end Formalism.L2.G
