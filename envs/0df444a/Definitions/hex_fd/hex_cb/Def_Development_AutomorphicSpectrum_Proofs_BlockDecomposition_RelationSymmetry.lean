-- Prove2me | Definitions.hex_fd.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetry
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetry
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:19:43.502482+00:00
-- url     : https://prove2.me/theorems/fdcb2bcd-c267-5a4a-940f-ceb8f6d26e35
-- title:
--   Relation Symmetry
-- statement:
--   Definitions and structural lemmas for Relation Symmetry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
namespace GlobalTheory.CompanionTheory.RelSym
section Grp
variable {G : Type*} [Group G]
end Grp
end GlobalTheory.CompanionTheory.RelSym
namespace GlobalTheory.CompanionTheory.RelSym
section Core
open scoped commutatorElement
variable {G : Type*} [Group G]
end Core
end GlobalTheory.CompanionTheory.RelSym
namespace GlobalTheory.CompanionTheory.RelSym
section Core3
open scoped commutatorElement
variable {G : Type*} [Group G]
end Core3
end GlobalTheory.CompanionTheory.RelSym
namespace GlobalTheory.CompanionTheory.RelSym
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.WeilDeligne LocalGlobalAboveLAlt
open scoped commutatorElement
section Conc
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
end Conc
end GlobalTheory.CompanionTheory.RelSym
namespace GlobalTheory.CompanionTheory.RelSym
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.WeilDeligne LocalGlobalAboveLAlt
open scoped commutatorElement
section Conc2
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
noncomputable def emb (U : Subgroup ↥(Weil h)) : ↥U →* G E Ω := (Weil h).subtype.comp U.subtype
end Conc2
end GlobalTheory.CompanionTheory.RelSym
namespace GlobalTheory.CompanionTheory.RelSym
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.WeilDeligne LocalGlobalAboveLAlt
open scoped commutatorElement
section Conc3
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
end Conc3
end GlobalTheory.CompanionTheory.RelSym


