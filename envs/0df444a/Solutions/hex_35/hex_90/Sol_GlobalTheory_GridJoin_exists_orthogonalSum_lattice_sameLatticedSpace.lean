-- Prove2me | solution 1 for GlobalTheory.GridJoin.exists_orthogonalSum_lattice_sameLatticedSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:09:30.436271+00:00
-- url     : https://prove2.me/submissions/d056dd3d-69c4-4f97-99d4-40e7181a66da

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
import Theorems.hex_72.hex_54.Thm_Formalism_L2_DIV_FirstCols_isom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
open GlobalTheory.ChiGrid GlobalTheory.VolRatioCompare
variable {D : D7}
namespace GlobalTheory.GridJoin
theorem _root_.solution {X Y X' Y' : LSp D} (hX : SameL X X') (hY : SameL Y Y') {c : ℕ} {ε : D.host.E}
    (d : HermitianOrthogonalExtensionData X.sp Y.sp c ε) (𝔟 : Fin c → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) (h : Y.lat = d.lat X.lat 𝔟) :
    ∃ d' : HermitianOrthogonalExtensionData X'.sp Y'.sp c ε, Y'.lat = d'.lat X'.lat 𝔟 := by
  obtain ⟨L, h1, h2, rfl⟩ := hX
  obtain ⟨L', h1', h2', rfl⟩ := hY
  exact ⟨⟨d.ι, d.isom, d.a, d.gram, d.perp, d.rank⟩, h⟩
end GlobalTheory.GridJoin
