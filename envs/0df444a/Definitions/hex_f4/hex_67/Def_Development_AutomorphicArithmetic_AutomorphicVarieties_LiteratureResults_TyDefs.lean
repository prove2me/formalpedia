-- Prove2me | Definitions.hex_f4.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_TyDefs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_TyDefs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:08:53.775086+00:00
-- url     : https://prove2.me/theorems/f4676f7a-ecaf-5fdc-b8b8-002078a915b9
-- title:
--   Ty Defs
-- statement:
--   Definitions and structural lemmas for Ty Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/TyDefs.lean

import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Lit.Ty
def Dom (P Q : Multiset ℕ) : Prop :=
  P.sum = Q.sum ∧ ∀ j : ℕ, ((Q.sort (· ≥ ·)).take j).sum ≤ ((P.sort (· ≥ ·)).take j).sum
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
def SameI (x y : WD h) : Prop :=
  ∃ (n : ℕ) (a b : WDRep h (Fin n → ℂ)) (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)), WD.mk a = x ∧ WD.mk b = y ∧
    ∀ (s : ↥(Ine (F := E) A)) v, e (a.ρ (ineIncl h s) v) = b.ρ (ineIncl h s) (e v)
variable (h) in

structure Shape : Type 1 where
  r : ℕ
  ρ : Fin r → WD h
  irr : ∀ i, IsIrrWD (ρ i)
  k : Fin r → ℕ
  pos : ∀ i, 1 ≤ k i
namespace Shape
def wd (S : Shape h) : WD h := sumList (List.ofFn fun i => (S.ρ i).lpChar (WD.lpSp h (S.k i)))
open Classical in

def part (S : Shape h) (ρ₀ : WD h) : Multiset ℕ := (Finset.univ.filter fun i => SameI (S.ρ i) ρ₀).val.map S.k
def Below (S' S : Shape h) : Prop := ∀ ρ₀, IsIrrWD ρ₀ → Dom (S.part ρ₀) (S'.part ρ₀)
def Same (S' S : Shape h) : Prop := ∀ ρ₀, IsIrrWD ρ₀ → S'.part ρ₀ = S.part ρ₀
end Shape
def IsIota {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {H V V' : Type} [Group H] [AddCommGroup V] [Module (Qbar l) V]
    [AddCommGroup V'] [Module ℂ V'] (π : Representation (Qbar l) H V) (π' : Representation ℂ H V') : Prop :=
  ∃ f : V ≃+ V', (∀ (z : Qbar l) v, f (z • v) = ι z • f v) ∧ ∀ g v, f (π g v) = π' g (f v)
def ShottonTypes : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (l : ℕ) [Fact l.Prime], ((l : ℕ) : 𝓞 E) ∉ w.asIdeal →
    ∀ (ι : Qbar l ≃+* ℂ) (rc : IrrGL (w.adicCompletion E) → WD h), IsRec h rc →
    ∀ (n : ℕ), 1 ≤ n → ∀ S : Shape h, S.wd.lpDim = n →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (Qbar l) W) (σ : Representation (Qbar l) ↥(GlobalTheory.LFun.KGL w n) W),
        σ.IsIrreducible ∧ GlobalTheory.PRep.IsSmooth σ ∧
        ∀ (V : Type) [AddCommGroup V] [Module (Qbar l) V] (π : Representation (Qbar l) (GL (Fin n) (w.adicCompletion E)) V),
          π.IsIrreducible → GlobalTheory.PRep.IsSmooth π → GlobalTheory.PRep.IsAdmissible π →
          ∀ π' : SmIrr (GL (Fin n) (w.adicCompletion E)), IsIota ι π π'.ρ → ∀ S' : Shape h, S'.wd = rc (algNorm π') →
            ((∃ f : W →ₗ[Qbar l] V, Function.Injective f ∧ ∀ k v, f (σ k v) = π k (f v)) → S'.Below S) ∧
            (S'.Same S → Module.finrank (Qbar l) (σ.IntertwiningMap (π.comp (GlobalTheory.LFun.KGL w n).subtype)) = 1)
end UpperTheory.V.Lit.Ty


