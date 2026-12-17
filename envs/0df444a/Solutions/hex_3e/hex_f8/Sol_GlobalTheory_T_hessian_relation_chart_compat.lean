-- Prove2me | solution 1 for GlobalTheory.T.hessian_relation_chart_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:20:54.134747+00:00
-- url     : https://prove2.me/submissions/aaa1387e-335f-457b-9719-76487524bed2

import Mathlib
import Definitions.hex_a6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationChartCompat
import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_18.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationChartCompatStatement
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_0a.hex_e3.Thm_GlobalTheory_Mean4O_CoverInt_chernDens_eq_potDens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue GlobalTheory.Mean4O.CoverInt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (e : ℕ) (M : Man e) (I : ManIs M Y) (ε : (𝓞 F →+* ℂ) → Fin (M.n + 1)) (π : ∀ σ, CxPts V.p σ → M.X (ε σ)) (L : HermLB V.p) (P : M.Pot), HessRel ε π L P → ∀ σ, Continuous (π σ) → ∀ (c : AlgChart Y.str (I.ε (ε σ)) e) (c' : AlgChart V.p σ e), (∀ w ∈ c'.e.source, I.pt _ (π σ w) ∈ c.e.source → c'.e w = c.e (I.pt _ (π σ w))) → ∀ w ∈ c'.e.source, I.pt _ (π σ w) ∈ c.e.source → c'.chernDens (L.φ σ) w = potDens I (P (ε σ)) c (π σ w) := by
  first | exact @GlobalTheory.Mean4O.CoverInt.chernDens_eq_potDens | exact GlobalTheory.Mean4O.CoverInt.chernDens_eq_potDens | (intros; apply GlobalTheory.Mean4O.CoverInt.chernDens_eq_potDens <;> assumption)
end _root_.GlobalTheory.T
