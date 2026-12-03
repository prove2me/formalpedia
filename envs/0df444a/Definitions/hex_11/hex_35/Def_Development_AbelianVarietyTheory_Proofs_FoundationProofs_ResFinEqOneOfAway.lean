-- Prove2me | Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T07:47:01.121666+00:00
-- url     : https://prove2.me/theorems/1135da98-b4f9-5eef-af31-6e1afc1dca95
-- title:
--   Res Fin Eq One Of Away
-- statement:
--   Definitions and structural lemmas for Res Fin Eq One Of Away, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResFinEqOneOfAway.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions GlobalTheory.HeckeGal
open GlobalTheory.AntiRamConj GlobalTheory.Mem.Chr
namespace GlobalTheory.ToricDistribution
section Galois
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
def liftOpen {B : Type} [CommGroup B] (r : Formalism.ConjugateSelfDual.G E Ω →* B) (hr : IsOpen (r.ker : Set (Formalism.ConjugateSelfDual.G E Ω))) : Gab E Ω →* B :=
  QuotientGroup.lift _ r fun _ hσ =>
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker r) (r.ker.isClosed_of_isOpen hr) hσ
def Corr (art : Ideles E →* Gab E Ω) (r : Formalism.ConjugateSelfDual.G E Ω →* ℂˣ) (χ : HChar E) : Prop :=
  ∀ (x : Ideles E) (σ : Formalism.ConjugateSelfDual.G E Ω), art x = toAb E Ω σ → χ.1 x = r σ
variable {art : Ideles E →* Gab E Ω} {r : Formalism.ConjugateSelfDual.G E Ω →* ℂˣ} {χ : HChar E}
end Galois
section FiniteOrder
variable {E : Type} [Field E] [NumberField E] {χ : HChar E} {m : ℕ}
end FiniteOrder
section Norms
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Norms
section Anti
variable {F E Ω : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field Ω] [Algebra E Ω]
  [IsAlgClosure E Ω] (c : E ≃ₐ[F] E) (h2 : Module.finrank F E = 2) (hne : c ≠ 1)
  (hu : ∀ P : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 F) P.asIdeal)
include h2 hne hu
variable {cc : Ω ≃+* Ω} (hcc : ∀ x : E, cc (algebraMap E Ω x) = algebraMap E Ω (c x)) (hinv : ∀ x, cc (cc x) = x)
include hcc hinv
end Anti
end GlobalTheory.ToricDistribution


