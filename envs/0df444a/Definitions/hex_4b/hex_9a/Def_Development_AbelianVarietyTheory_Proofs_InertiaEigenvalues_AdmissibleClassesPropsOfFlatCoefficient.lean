-- Prove2me | Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:46:47.792354+00:00
-- url     : https://prove2.me/theorems/4b9a9d0a-e57a-4d6b-9691-785677026d8d
-- title:
--   Admissible Classes Props Of Flat Coefficient
-- statement:
--   Definitions and structural lemmas for Admissible Classes Props Of Flat Coefficient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
section General
variable {O G : Type} [CommRing O] [Group G]
structure ClosedClass (Ad : ∀ (M : Type) [AddCommGroup M] [Module O M], Representation O G M → Prop) : Prop where
  sub : ∀ {M M' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
    {π : Representation O G M} {π' : Representation O G M'} (f : M →ₗ[O] M'), (∀ σ x, f (π σ x) = π' σ (f x)) →
    Function.Injective f → Ad M' π' → Ad M π
  quot : ∀ {M M' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
    {π : Representation O G M} {π' : Representation O G M'} (f : M →ₗ[O] M'), (∀ σ x, f (π σ x) = π' σ (f x)) →
    Function.Surjective f → Ad M π → Ad M' π'
  prod : ∀ {M M' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
    {π : Representation O G M} {π' : Representation O G M'}, Ad M π → Ad M' π' → Ad (M × M') (π.prod π')
variable {Ad : ∀ (M : Type) [AddCommGroup M] [Module O M], Representation O G M → Prop}
variable [TopologicalSpace G]
variable {M M' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  {π : Representation O G M} {π' : Representation O G M'}
def lower {c c' : O} (h : c ∣ c') : (O ⧸ Ideal.span {c'}) →ₗ[O] (O ⧸ Ideal.span {c}) :=
  Submodule.factor (Ideal.span_singleton_le_span_singleton.mpr h)
def pairZ (z : ↥(Z1 π ⊤)) (z' : ↥(Z1 π' ⊤)) : ↥(Z1 (π.prod π') ⊤) :=
  ⟨fun g => ((z : G → M) g, (z' : G → M') g), ⟨z.2.1.1.prodMk z'.2.1.1, fun _ => Submodule.mem_top⟩, by
    funext x
    exact Prod.ext (congrFun z.2.2 x) (congrFun z'.2.2 x)⟩
end General
section Ring
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Ring
section Classes
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O} {t : ℕ} {Ut : ZMod n → Multiset ℤ}
    {M : Type} [AddCommGroup M] [Module O M] {W : Representation O G M}
end Classes
open GlobalTheory.PhiGam GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
end GlobalTheory.AdmClasses


