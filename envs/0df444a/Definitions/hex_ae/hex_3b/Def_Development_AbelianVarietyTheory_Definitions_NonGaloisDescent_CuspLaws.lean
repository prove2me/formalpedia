-- Prove2me | Definitions.hex_ae.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLaws
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLaws
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:59:23.677591+00:00
-- url     : https://prove2.me/theorems/ae3b2b55-bd6d-522b-9802-c4d4e24b3180
-- title:
--   Cusp Laws
-- statement:
--   Definitions and structural lemmas for Cusp Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/CuspLaws.lean

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_02.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSelfDualFor
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_53.hex_2b.Thm_PI_CharIdemW_central

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.LocLanglands
section Dual
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def DualCl (x y : IrrGL k) : Prop :=
  ∃ (n : ℕ) (π π' : IrrRep (GL (Fin n) k)), x = cls π ∧ y = cls π' ∧ Nonempty (π'.ρ.Equiv (contra π.ρ))
def SegDual (Δ Δ' : Segment k) : Prop :=
  Δ'.len = Δ.len ∧ DualCl (Δ.first.nu ((Δ.len : ℂ) - 1)) Δ'.first
end Dual
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
structure CuspLaws (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a)
    (e : AddChar (w.adicCompletion E) Circle → WD h → ℂˣ) (r : IrrGL (w.adicCompletion E) → WD h) : Prop where

  bij : Set.BijOn r {x | x.IsCusp} {y | IsIrrWD y}

  dim : ∀ x, x.IsCusp → (r x).lpDim = x.1

  twist : ∀ x, x.IsCusp → ∀ χ hχ, r (x.tw χ hχ) = (r x).lpTwist (χ.comp a) (ha.smooth hχ)

  central : ∀ x : IrrGL (w.adicCompletion E), x.IsCusp → ∀ ω, HasCentralChar x.rep ω →
    ∀ σ, ((r x).eig σ).prod = (ω (a σ) : ℂ)

  dual : ∀ x y, x.IsCusp → y.IsCusp → DualCl x y → r y = (r x).lpDual

  eps : ∀ ψ : AddChar (w.adicCompletion E) Circle, Continuous ψ → ψ ≠ 1 →
    ∀ x y : IrrGL (w.adicCompletion E), x.IsCusp → y.IsCusp → y.1 < x.1 →
      HasPairGamma ψ x.rep y.rep (e ψ ((r x).lpChar (r y)))
def IsLExt (r rc : IrrGL (w.adicCompletion E) → WD h) : Prop :=
  ∀ (l : List (Segment (w.adicCompletion E))) (x : IrrGL (w.adicCompletion E)),
    IsL (l : Multiset (Segment (w.adicCompletion E))) x.rep → rc x = segSum r l
end GlobalTheory.LocLanglands
end


