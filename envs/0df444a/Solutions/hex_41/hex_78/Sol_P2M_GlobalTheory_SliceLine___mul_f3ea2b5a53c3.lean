-- Prove2me | solution 1 for P2M_GlobalTheory_SliceLine___mul_f3ea2b5a53c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:03:43.746728+00:00
-- url     : https://prove2.me/submissions/61b54dcb-7bec-4e19-874c-6b1641e78eb1

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionProductsSlicesOrthogonalDecompositi
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdFnMemSB
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalModelRestrictedToLineSlice
import Theorems.hex_04.hex_84.Thm_P2M_GlobalTheory_LocMod_Witness_e___89d131067e11


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SliceLine
open GlobalTheory.MixModel.OrthDec GlobalTheory.LocFlat.CFac
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
namespace GlobalTheory.SliceLine
theorem _root_.solution (x : k) (b : AE D) : p.ι x * b = p.ι (x * p.π b) := by
  have h : p.ι (x * p.π b) = p.e * (p.ι x * b) := by
    calc p.ι (x * p.π b) = p.ι (p.π (p.ι x) * p.π b) := by rw [p.π_ι]
      _ = p.ι (p.π (p.ι x * b)) := by rw [p.π.map_mul]
      _ = p.e * (p.ι x * b) := p.ι_π _
  rw [h, ← mul_assoc, GlobalTheory.LocMod.Witness.e_ι]
end GlobalTheory.SliceLine
