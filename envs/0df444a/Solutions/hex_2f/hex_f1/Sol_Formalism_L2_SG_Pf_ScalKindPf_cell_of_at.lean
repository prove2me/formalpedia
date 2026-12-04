-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalKindPf.cell_of_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:24:59.37643+00:00
-- url     : https://prove2.me/submissions/627eafbd-d8ba-4ab8-a44a-6dbbb186e412

import Mathlib
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Definitions.hex_18.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBAt
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
import Theorems.hex_07.hex_b0.Thm_Formalism_L2_SG_Closed_TermEqIff_holds
import Theorems.hex_df.hex_e4.Thm_Formalism_L2_SG_Closed_TermFun_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalKindPf
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
open Formalism.L2.SG.LsDatumB
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.ScalKindPf
theorem _root_.solution {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
    {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (hrows : IsRowReps D F0 what₂)
    {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hΛ : Λ ∈ what₂) (x : Carrier (PD D Λ (lf D F0) u'))
    {w : Point D.host.E (D.R.rS + 1)} (hat : AtPt Λ (lf D F0) (PD D Λ (lf D F0) u') (mk Λ (lf D F0) _ x) w) :
    IsInCell (ZhatOM (ZhatL (lf D F0) x.1)) w := by
  obtain ⟨F', ⟨h, hmk⟩, -, hcell⟩ := hat
  have hTF := Formalism.L2.SG.Closed.TermFun_holds D u u' F0 Λ (hrows.1 Λ hΛ)
  have hEq := Formalism.L2.SG.Closed.TermEqIff_holds D u u' F0 Λ (hrows.1 Λ hΛ)
  have hrel := (hEq ⟨F', h⟩ x).1 hmk
  exact (hTF.2.1 ⟨F', h⟩ x hrel w).1 hcell
end Formalism.L2.SG.Pf.ScalKindPf
