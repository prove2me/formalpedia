-- Prove2me | solution 1 for GlobalTheory.LocM.IsGrLB.cls_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:02:16.893496+00:00
-- url     : https://prove2.me/submissions/256a2a8f-6647-4e8e-ae83-d3a4fc402bd0

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_d7.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentVec
import Theorems.hex_48.hex_d5.Thm_GlobalTheory_LocM_IsGrLB_lbIso
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_CanonLB_lbIso
import Theorems.hex_77.hex_26.Thm_GlobalTheory_UnitTheta_lbIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory.LieMet GlobalTheory.Points
open GlobalTheory.GradedPieces
open GlobalTheory.CechPic (cls)
open GlobalTheory GlobalTheory.LocM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
variable {Z : Mdl Y i₀}
variable (hZ : HasDR Z) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ)
variable {e}
namespace GlobalTheory.LocM
namespace IsGrLB
theorem _root_.solution {L : LB Z.X} (h : IsGrLB Z e L) : cls L h.1 = grCls hZ e :=
  (CechPic.cls_eq_iff _ _).2 (h.lbIso hZ)
end IsGrLB
end GlobalTheory.LocM
