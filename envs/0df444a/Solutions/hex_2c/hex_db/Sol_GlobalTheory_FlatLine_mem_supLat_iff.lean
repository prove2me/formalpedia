-- Prove2me | solution 1 for GlobalTheory.FlatLine.mem_supLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:13:36.234816+00:00
-- url     : https://prove2.me/submissions/49a64cab-0948-44d0-91ee-fea58ee1b777

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_c6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BeSumStatementIffDefectSumBound
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FlatLine_valOn_subset
import Theorems.hex_5e.hex_39.Thm_GlobalTheory_FlatLine_mem_valOn_or

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
  Formalism.L2.Pj.CompSplitPfB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable {c : Coeff l}
variable {Xo : Moduli Dw l}
namespace GlobalTheory.FlatLine
theorem _root_.solution {Z : Comp Xo c} {C : Submodule c.F (Rul Xo c)} {f : C} (hf : (f : Rul Xo c) ∈ suppOn Z) :
    f ∈ supLat C ↔ ∀ la, ∀ v ∈ valOn Z la, 0 ≤ v (f : Rul Xo c) :=
  ⟨fun h la v hv => h la v (valOn_subset Z la hv), fun h la v hv =>
    (mem_valOn_or (Z := Z) hv).elim (h la v) fun h' => (h' _ hf).symm ▸ le_top⟩
end GlobalTheory.FlatLine
