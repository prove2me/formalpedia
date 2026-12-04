-- Prove2me | Definitions.hex_ec.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationInequalityAbelian
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationInequalityAbelian
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:50:56.7453+00:00
-- url     : https://prove2.me/theorems/ec87e421-aa2d-583f-93a0-3518d5de4cc5
-- title:
--   Relation Inequality Abelian
-- statement:
--   Definitions and structural lemmas for Relation Inequality Abelian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationInequalityAbelian.lean

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open scoped commutatorElement
namespace GlobalTheory.CompanionTheory.RelIneAbProof
section
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable (h) in

def degSub (f : ℕ) : Subgroup ↥(Weil h) :=
  ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod f))).comp (degHom h)).ker
end
end GlobalTheory.CompanionTheory.RelIneAbProof


