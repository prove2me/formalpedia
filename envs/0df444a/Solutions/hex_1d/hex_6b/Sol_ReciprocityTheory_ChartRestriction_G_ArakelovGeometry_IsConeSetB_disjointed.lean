-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.IsConeSetB.disjointed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:43:25.58151+00:00
-- url     : https://prove2.me/submissions/d49a5eff-93c2-4b5e-99d1-d3b7aa8e387f

import Definitions.hex_01.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AParamSt
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_a1.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStBA
import Theorems.hex_9c.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsConeSetB_inter
import Theorems.hex_b6.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsConeSetB_compl
import Theorems.hex_46.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsConeSetB_iInter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Topology
open scoped ComplexOrder
variable {κ : Type} [Fintype κ] {D : ℕ}
variable {P : Ideal (MRing (GlobalTheory κ))} {Ψ : (((k : Unit) → GlobalTheory κ k) → ℂ) →ₗ[ℂ] (Fin (D + 1) → ℂ)}
  {U : Set (Fin D → ℂ)} {γ : (Fin D → ℂ) → Ix κ → ℂ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
namespace IsConeSetB
theorem _root_.solution {s : ℕ → Set (Ix κ → ℂ)} (hs : ∀ i, IsConeSetB (s i)) (n : ℕ) :
    IsConeSetB (disjointed s n) := by
  rw [disjointed_eq_inter_compl]
  exact (hs n).inter (IsConeSetB.iInter fun i => IsConeSetB.iInter fun _ => (hs i).compl)
end IsConeSetB
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
