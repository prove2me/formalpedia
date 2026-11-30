-- Prove2me | solution 1 for CrystallineSemistableComparison.CyclicComplexMaps.tw_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:33:42.108142+00:00
-- url     : https://prove2.me/submissions/e7aaeb82-fff3-4a18-bba7-84894d007478

import Mathlib
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Definitions.hex_7f.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ReductionLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.CyclicComplexMaps
open GlobalTheory.EtC
namespace CrystallineSemistableComparison.CyclicComplexMaps
theorem _root_.solution {Q : ℕ} {i : ℤ} {G : Shv (ZMod Q)} (f g : tw Q i ⟶ G)
    (h : ∀ (U : Scheme.{0}) (ζ : Prim Q Γ(U, ⊤)), Sec.map f (twGen i ζ) = Sec.map g (twGen i ζ)) : f = g := by
  apply Sheaf.hom_ext
  refine sheafify_hom_ext _ _ _ G.property ?_
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext'
  intro ζ
  apply LinearMap.ext_ring
  exact h U.unop ζ
end CrystallineSemistableComparison.CyclicComplexMaps
