-- Prove2me | solution 1 for GlobalTheory.T.exists_boundary_potential_snc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:43:51.111354+00:00
-- url     : https://prove2.me/submissions/c48b94ff-b542-44d4-8f9b-5459ee12ffef

import Mathlib
import Definitions.hex_62.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundaryPotentialSnc
import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_be.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundaryPotentialSncStatement
import Theorems.hex_9c.hex_cd.Thm_GlobalTheory_DivSec_bdSec_of_divNorm
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (a : Fin (M.n + 1)) (m : ℕ) (C : Fin m → Closeds Y.X) (n : Fin m → Pts Y (I.ε a) → ℝ), Y.dim = e → (∀ y : Y.X, LSncAt Y.X C y) → (∀ i, IsDivNorm (Y.an (I.ε a)) (C i) (n i)) → (∀ z, z ∈ M.Z a ↔ ∃ i, under (I.pt a z) ∈ C i) → (∀ z, z ∉ M.Z a → M.r a z = Real.exp 1 - Real.log ((∏ i, n i (I.pt a z)) ^ 2)) → ∃ (L : LocPot (M.X a)) (t : M.X a → M.X a → ℂ), IsBdSec (M.A a) (M.Z a) (M.r a) L t ∧ IsSNC (M.A a) L t (fun _ : Fin m => 1) fun i => {z | under (I.pt a z) ∈ C i} := by
  first | exact @GlobalTheory.DivSec.bdSec_of_divNorm | exact GlobalTheory.DivSec.bdSec_of_divNorm | (intros; apply GlobalTheory.DivSec.bdSec_of_divNorm <;> assumption)
end _root_.GlobalTheory.T
