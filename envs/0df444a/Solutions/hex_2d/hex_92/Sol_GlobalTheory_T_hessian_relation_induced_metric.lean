-- Prove2me | solution 1 for GlobalTheory.T.hessian_relation_induced_metric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:20:58.512356+00:00
-- url     : https://prove2.me/submissions/3423c387-f076-48d7-b879-d189e7e6086b

import Mathlib
import Definitions.hex_95.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationInducedMetric
import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_0c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationInducedMetricStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_6d.hex_6e.Thm_GlobalTheory_Mean4O_HessInd_hessRel_of_induces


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (V : Cover Y) (e : ℕ) (M : Man e) (I : ManIs M Y) (ε : (𝓞 F →+* ℂ) → Fin (M.n + 1)) (π : ∀ σ, CxPts V.p σ → M.X (ε σ)), V.IsDown I ε π → ∀ (A : Adl C Y) (L : HermLB V.p) (k : ℕ) (Q : M.Pot), V.Induces A L k → (∀ a, IsPot (I.pt a) (A.m (I.ε a)) (Q a) ∧ ReciprocityTheory.AnForm.M.IsPotential (M.A a) (Q a)) → HessRel ε π L fun a => (Q a).rsmul k := by
  first | exact @GlobalTheory.Mean4O.HessInd.hessRel_of_induces | exact GlobalTheory.Mean4O.HessInd.hessRel_of_induces | (intros; apply GlobalTheory.Mean4O.HessInd.hessRel_of_induces <;> assumption)
end _root_.GlobalTheory.T
