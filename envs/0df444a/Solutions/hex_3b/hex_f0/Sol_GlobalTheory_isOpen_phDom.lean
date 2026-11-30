-- Prove2me | solution 1 for GlobalTheory.isOpen_phDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T18:11:07.64109+00:00
-- url     : https://prove2.me/submissions/ce3dacbf-b684-43a0-8b6e-ba1b89cbc9bc

import Mathlib
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_69.hex_88.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsEventuallyNormRiemannThetaTermLe
import Definitions.hex_ad.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SndFDerivAddSndFDerivIEqZeroOfHarmonicAtLine
import Theorems.hex_ca.hex_9a.Thm_GlobalTheory_isSymm_phSym
import Theorems.hex_49.hex_de.Thm_GlobalTheory_IsSiegel_eventually_isSiegel
import Theorems.hex_a3.hex_26.Thm_GlobalTheory_isSiegel_iff_mem_siegelH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex Matrix
open GlobalTheory
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key
variable {g : ℕ}
open Complex Matrix
variable {g : ℕ}
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution (g : ℕ) : IsOpen (_root_.ReciprocityTheory.ChartRestriction.G.Key.phDom g) := by
  have hc : Continuous (fun x : Fin g → Fin g → ℂ => _root_.ReciprocityTheory.ChartRestriction.G.Key.phSym (Matrix.of x)) := by
    unfold _root_.ReciprocityTheory.ChartRestriction.G.Key.phSym; fun_prop
  rw [isOpen_iff_mem_nhds]
  intro x hx
  unfold _root_.ReciprocityTheory.ChartRestriction.G.Key.phDom at hx ⊢
  have hx' : _root_.GlobalTheory.IsSiegel (_root_.ReciprocityTheory.ChartRestriction.G.Key.phSym (Matrix.of x)) := _root_.GlobalTheory.isSiegel_iff_mem_siegelH.2 hx
  have h := hc.continuousAt.eventually hx'.eventually_isSiegel
  filter_upwards [h] with y hy
  exact _root_.GlobalTheory.isSiegel_iff_mem_siegelH.1 (hy (_root_.GlobalTheory.isSymm_phSym _))
end _root_.GlobalTheory
end GlobalTheory
