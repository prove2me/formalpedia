-- Prove2me | Definitions.hex_14.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobLinSig
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobLinSig
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:07:09.036385+00:00
-- url     : https://prove2.me/theorems/1491f645-2491-524d-93f0-bd0d4a3f97da
-- title:
--   Is Frob Lin Sig
-- statement:
--   Definitions and structural lemmas for Is Frob Lin Sig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobLinSig.lean

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
namespace GlobalTheory.ChainPts.FrobSec
section Alg
variable {A T M N : Type} [CommRing A] [CommRing T] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module T N]
end Alg
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] {B : GlobalTheory.Vert.Model O}
  (hp : (p : Γ((fibI p B).subscheme, ⊤)) = 0)
abbrev frι : (fibI p B).subscheme ⟶ B.X := GlobalTheory.SS.FrobField.absFrob _ p 1 Fact.out hp ≫ (fibI p B).subschemeι
theorem le_frι (V : B.X.Opens) : (fibI p B).subschemeι ⁻¹ᵁ V ≤ frι p hp ⁻¹ᵁ V := le_rfl
def sig (F : B.X.Modules) (V : B.X.Opens) : Γ(F, V) →+ Γ((frobFun p hp).obj F, V) :=
  letI := appLEModule (frι p hp) ((Scheme.Modules.pullback (frι p hp)).obj F) (le_frι p hp V)
  (pullbackSections (frι p hp) F (le_frι p hp V)).toAddMonoidHom
end GlobalTheory.ChainPts.FrobSec
end


