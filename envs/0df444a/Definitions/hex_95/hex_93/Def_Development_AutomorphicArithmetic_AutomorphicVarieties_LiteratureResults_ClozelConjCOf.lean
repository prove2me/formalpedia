-- Prove2me | Definitions.hex_95.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ClozelConjCOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ClozelConjCOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T12:04:20.789642+00:00
-- url     : https://prove2.me/theorems/95934f01-1e15-5b4e-b99d-df03bddbac42
-- title:
--   Clozel Conj COf
-- statement:
--   Definitions and structural lemmas for Clozel Conj COf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/ClozelConjCOf.lean

import Mathlib
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af
namespace UpperTheory.V.Lit
def ConjC : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a →
    ∀ (π : CuspSub E a), (CG.mk π).IsRegAlg → ∀ τ : SmIrr (GL (Fin a) (Af E)), IsFinComp π τ → ∀ σ : ℂ ≃+* ℂ,
      ∃ π' : CuspSub E a, (∀ τ', IsFinComp π' τ' → IsConjBy σ τ τ') ∧
        ∀ (t : E →+* ℂ) (m : Multiset ℂ), π.HasInfChar (σ.symm.toRingHom.comp t) m → π'.HasInfChar t m
def ConjR : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ), 1 ≤ a →
    ∀ (π : TR.CuspSub F a), π.IsRegAlg → ∀ τ : SmIrr (GL (Fin a) (Af F)), π.IsFinComp τ → ∀ σ : ℂ ≃+* ℂ,
      ∃ π' : TR.CuspSub F a, (∀ τ', π'.IsFinComp τ' → IsConjBy σ τ τ') ∧
        ∀ (t : F →+* ℂ) (m : Multiset ℂ), π.HasInfChar (InfinitePlace.mk (σ.symm.toRingHom.comp t)) m →
          π'.HasInfChar (InfinitePlace.mk t) m
def FinExC : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a), ∃ τ, IsFinComp π τ
def FinExR : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ) (π : TR.CuspSub F a), ∃ τ, π.IsFinComp τ
end UpperTheory.V.Lit


