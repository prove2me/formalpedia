-- Prove2me | Definitions.hex_4a.hex_ba.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ChIndep
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_ChIndep
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T20:18:57.12643+00:00
-- url     : https://prove2.me/theorems/4abae91e-1c05-53bf-94fc-db4f4b36bf6a
-- title:
--   Ch Indep
-- statement:
--   Definitions and structural lemmas for Ch Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/AlgebraicCharacters/ChIndep.lean

import Definitions.hex_34.hex_3b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_AlgebraicCharacters_EmbOrbit
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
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
open UpperTheory.Lit.CharWD GlobalTheory.Published
noncomputable section SlopeTestRemainingChoices
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
def stMap {P Q : LocPrime l} (e : P.R.B →ₐ[ℚ_[l]] Q.R.B) (z : ℚ_[l]) : Bst P →ₐ[ℚ_[l]] Bst Q :=
  eval₂AlgHom (CAlgHom.comp e) (z • X) fun _ => Commute.all _ _
variable (ι : Om l ≃+* ℂ) {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (B : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : GlobalTheory.Pst.Induces B)
end SlopeTestRemainingChoices


