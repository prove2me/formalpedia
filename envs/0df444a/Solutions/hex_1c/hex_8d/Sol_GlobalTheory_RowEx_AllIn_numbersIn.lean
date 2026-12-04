-- Prove2me | solution 1 for GlobalTheory.RowEx.AllIn.numbersIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:39:54.720898+00:00
-- url     : https://prove2.me/submissions/a0c337f8-2d83-461c-a679-fd6b3bd86380

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.Mem GlobalTheory.Mem.Top
open GlobalTheory GlobalTheory.RowEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData L sc} {W : G.Weil} {K : Type} [Field K]
  (σ : K →+* ℂ) (S : GridChoice W Set.univ)
variable {σ S}
namespace GlobalTheory.RowEx
namespace AllIn
theorem _root_.solution {μ₀ : T} (h : AllIn σ S μ₀) : NumbersIn σ S μ₀ :=
  ⟨h.chars, h.root.1, h.root.2.1, h.phase, h.root.2.2, h.jet, h.ratios, fun i j _ => h.bot i j⟩
end AllIn
end GlobalTheory.RowEx
