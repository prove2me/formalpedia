-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.VGe.torsion_combination_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:40.127625+00:00
-- url     : https://prove2.me/submissions/873a1cf9-4abd-4397-b6e9-05b8ff9489b3

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_87.hex_0e.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_mul
import Theorems.hex_a3.hex_5a.Thm_Formalism_MainNotions_OrbitPlaces_mem_intW
import Theorems.hex_cb.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_locW_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {w : D.what₂.places.Pl} {V : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
  {Λ : Submodule (𝓞 D.what₂.LL) V}
namespace Formalism.MainNotions.OrbitPlaces
namespace VGe
theorem _root_.solution {s : ℝ} {a1 a2 : D.what₂.LL} {z1 z2 : V} (h1 : z1 ∈ locW D.what₂.places w Λ)
    (h2 : z2 ∈ locW D.what₂.places w Λ) (n1 : a1 ≠ 0) (n2 : a2 ≠ 0) (v1 : ur D w s ≤ (vAdd (D.plEq w) a1 : ℝ))
    (hle : vAdd (D.plEq w) a1 ≤ vAdd (D.plEq w) a2) : VGe D w Λ (a1 • z1 + a2 • z2) s := by
  have hc : a1⁻¹ * a2 ≠ 0 := mul_ne_zero (inv_ne_zero n1) n2
  have hv : vAdd (D.plEq w) a2 = vAdd (D.plEq w) a1 + vAdd (D.plEq w) (a1⁻¹ * a2) := by
    rw [← vAdd_mul w n1 hc, mul_inv_cancel_left₀ n1]
  refine ⟨a1, z1 + (a1⁻¹ * a2) • z2, Submodule.add_mem _ h1 (locW_smul h2 (mem_intW w hc (by omega))), ?_, Or.inr v1⟩
  rw [smul_add, smul_smul, mul_inv_cancel_left₀ n1]
end VGe
end Formalism.MainNotions.OrbitPlaces
