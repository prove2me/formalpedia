-- Prove2me | solution 1 for GlobalTheory.T.exists_cover_regularising_functions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:30:56.580769+00:00
-- url     : https://prove2.me/submissions/6f6616f0-142a-444e-bbba-2c96232c039f

import Mathlib
import Definitions.hex_e1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverRegularisingFunctions
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_03.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverRegularisingFunctionsStatement
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_d2.hex_93.Thm_GlobalTheory_LatChain_exists_cover_gen_of_lc
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (p : ℕ), p.Prime → ∀ (κ σ : Type) [Fintype κ] [Fintype σ] (f : V.X → κ → σ → V.X.functionField), (∀ x, Ov p x → (∀ i s, RegAt x (f x i s)) ∧ (∀ i, ∃ (s : σ) (a : ℕ), f x i s ≠ 0 ∧ RegAt x ((p : V.X.functionField) ^ a / f x i s)) ∧ ∀ᶠ z in 𝓝 x, Ov p z → ∀ i s, Lc (loc z) (f x i) (f z i s) ∧ Lc (loc z) (f z i) (f x i s)) → ∃ (V' : Cover Y) (π : V'.X ⟶ V.X) (hπ : π (genericPoint V'.X) ⤳ genericPoint V.X), π ≫ V.p = V'.p ∧ Lies V' V π ∧ ∀ x, Ov p x → ∀ i, ∃ η, Gen (loc x) (fun s => SmallSec.fnMap π hπ (f (π x) i s)) η := by
  first | exact @GlobalTheory.LatChain.exists_cover_gen_of_lc | exact GlobalTheory.LatChain.exists_cover_gen_of_lc | (intros; apply GlobalTheory.LatChain.exists_cover_gen_of_lc <;> assumption)
end _root_.GlobalTheory.T
