-- Prove2me | Definitions.hex_a7.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_MapInfChar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_MapInfChar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:07:21.624824+00:00
-- url     : https://prove2.me/theorems/a7042d1c-60b3-5e67-adf5-9aa1533ebe8f
-- title:
--   Map Inf Char
-- statement:
--   Definitions and structural lemmas for Map Inf Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/ConjugateCuspidalReps/MapInfChar.lean

import Definitions.hex_cd.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
import Definitions.hex_63.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_ExistsTens
import Definitions.hex_78.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_CxGrpComp
import Definitions.hex_53.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_AlgIrr
import Definitions.hex_f1.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_DualIff
import Definitions.hex_91.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_MsetSep
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.WeylC UpperTheory.V.Af UpperTheory.V.Lit.Bor
namespace UpperTheory.V.Cj.R
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
def dF (f : GL (Fin a) (Cinf E) → ℂ) : Lie E a →L[ℝ] ℂ := fderiv ℝ (extGL f) (oneL E a)
def eF (f : GL (Fin a) (Cinf E) → ℂ) (τ : E →+* ℂ) (i j : Fin a) : ℂ :=
  (1 / 2 : ℂ) * (dF f (toL (Matrix.single i j (atEmb τ 1))) - Complex.I * dF f (toL (Matrix.single i j (atEmb τ Complex.I))))
variable [IsTotallyComplex E]
omit [NumberField E] [IsTotallyComplex E] in
def tw (σ : ℂ ≃+* ℂ) : ((E →+* ℂ) → ℂ) →+* ((E →+* ℂ) → ℂ) :=
  Pi.ringHom fun τ => σ.symm.toRingHom.comp (Pi.evalRingHom (fun _ : E →+* ℂ => ℂ) (σ.toRingHom.comp τ))
def tE (σ : ℂ ≃+* ℂ) : Cinf E →+* ((E →+* ℂ) → ℂ) := (tw σ).comp (emb E)
end UpperTheory.V.Cj.R


