-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:20.211744+00:00
-- url     : https://prove2.me/submissions/4bf0f26f-561d-4547-8b5f-e13cc116fb9b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n k : ℕ} {C D : ℝ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hC : 1 ≤ C) (hD : 1 ≤ D) (hCD : C ≤ D) :
    InductPositiveTerms n k C hk hkn hC →
      InductPositiveTerms n k D hk hkn hD := by
  intro h γ hγ i
  refine (h γ hγ i).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right hCD
  exact Real.rpow_nonneg (by positivity) _
end Auto
