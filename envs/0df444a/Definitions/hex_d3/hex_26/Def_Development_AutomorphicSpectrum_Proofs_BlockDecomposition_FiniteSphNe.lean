-- Prove2me | Definitions.hex_d3.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSphNe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSphNe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:46:11.257668+00:00
-- url     : https://prove2.me/theorems/d3269936-8b0c-5a46-b95c-aad2d1d25f07
-- title:
--   Finite Sph Ne
-- statement:
--   Definitions and structural lemmas for Finite Sph Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSphNe.lean

import Mathlib
import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter Function
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
namespace GlobalTheory.CompanionTheory.UnitaryWord
open PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.U
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev unitFn (n : ℕ) (w : Pl E) : UL n w → ℂ := (KL n w : Set (UL n w)).indicator 1
section Fam
variable {S : Set (Pl E)} {lam : InfinitePlace E → DomWeight n} {K' : ∀ w : Pl E, Subgroup (UL n w)}
  (F : UFam S lam K') {B : Finset (Pl E)}
end Fam
end GlobalTheory.CompanionTheory.UnitaryWord
end


