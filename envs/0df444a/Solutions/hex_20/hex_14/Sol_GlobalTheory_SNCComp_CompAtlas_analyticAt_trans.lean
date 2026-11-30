-- Prove2me | solution 1 for GlobalTheory.SNCComp.CompAtlas.analyticAt_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:49.894807+00:00
-- url     : https://prove2.me/submissions/8fd940e4-9403-4fae-bf44-ff05bcccbf86

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_97.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentHolomorphicAtlas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
open GlobalTheory GlobalTheory.SNCComp GlobalTheory.SNCComp.CompAtlas
open Set Topology Filter
noncomputable section
open scoped Classical
namespace GlobalTheory.SNCComp.CompAtlas
theorem _root_.solution {m : ℕ} {Y : Type} [TopologicalSpace Y] (B : FinHolAtlas m Y)
    {χ χ' : OpenPartialHomeomorph Y (Fin m → ℂ)} (h : IsCompatChart B χ) (h' : IsCompatChart B χ')
    {p : Fin m → ℂ} (hp : p ∈ χ.target) (hp' : χ.symm p ∈ χ'.source) :
    AnalyticAt ℂ (χ' ∘ χ.symm) p := by
  obtain ⟨j, hj⟩ := B.cover (χ.symm p)
  have h1 : AnalyticAt ℂ (B.chart j ∘ χ.symm) p := (h j).2 p ⟨hp, hj⟩
  have h2 : AnalyticAt ℂ (χ' ∘ (B.chart j).symm) (B.chart j (χ.symm p)) :=
    (h' j).1 _ ⟨(B.chart j).map_source hj, by
      show (B.chart j).symm (B.chart j (χ.symm p)) ∈ χ'.source
      rw [(B.chart j).left_inv hj]; exact hp'⟩
  refine (h2.comp_of_eq h1 rfl).congr ?_
  filter_upwards [(χ.continuousAt_symm hp).preimage_mem_nhds
    ((B.chart j).open_source.mem_nhds hj)] with p' hp'
  simp only [Function.comp_apply]
  rw [(B.chart j).left_inv hp']
end GlobalTheory.SNCComp.CompAtlas
