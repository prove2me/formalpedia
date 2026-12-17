-- Prove2me | Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:18:04.952046+00:00
-- url     : https://prove2.me/theorems/e4d5c1c5-f66b-5876-9738-563aae4209d8
-- title:
--   Chg Eq Chg With
-- statement:
--   Definitions and structural lemmas for Chg Eq Chg With, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChgEqChgWith.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
noncomputable section
namespace GlobalTheory.ArDegIndep
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad
def chgWith {D : D7} (O : Setup D) (hm : ∀ k, Mets (O.Φ.C k) (cxSt D.what₂.LL)) (c : O.s.Comp)
    (R : Option ℝ) (u : D.what₂.Tau → Fin O.N → ℝ) (σ : D.what₂.LL →+* ℂ) (z : Pts (O.var c) σ) : ℝ :=
  ∑ x : DV.Rt D.what₂.Tau O.N, u x.1 x.2 * lnRatio (hm c R σ (O.ex x)) (O.met.h0 c σ (O.ex x)) z
def psiOf {D : D7} {O : Setup D} {A : SlopeTestRemainingChoices O.Y} {T : Real0 O.Y} {H : Ht O.Y} (h : O.Reads A T H)
    (x' : GlobalTheory.ShFam.ToroidalCompactificationData O.s) (R : ℝ) (u : Wt O.Y) (c : O.Y.Comp) : (T.M c).Fun :=
  fun a z => chgWith O (metsOf x' O.Φ) c (some R) u ((h.man c).ε a) ((h.man c).pt a z)
end GlobalTheory.ArDegIndep


