-- Prove2me | Definitions.hex_81.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsQuotOfAdmissible
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsQuotOfAdmissible
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T09:06:27.657177+00:00
-- url     : https://prove2.me/theorems/81f35f05-2e02-435e-91a7-084e397dfa65
-- title:
--   Exists Quot Of Admissible
-- statement:
--   Definitions and structural lemmas for Exists Quot Of Admissible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsQuotOfAdmissible.lean

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open scoped LaurentSeries PowerSeries Pointwise
namespace GlobalTheory.BasePairs
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O} {k : Type} [Field k] [Algebra O k]
end Gen
section Sit
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O} {k : Type} [Field k] [Algebra O k] {l : ℕ} {R : RingPG k l} {F : DFun R n G}
    {r₀ : ℕ} {D : TopData n r₀}
    {RN : ∀ (T : LocLat G Qp LL O) (A : Ob k G), (↥T.L.T →ₗ[O] (Fin A.m → k)) → Lats k n A.m → Prop}
variable (Γ RN) in

def Red (T : LocLat G Qp LL O) (A : Ob k G) (q : ↥T.L.T →ₗ[O] (Fin A.m → k)) (N : Lats k n A.m) : Prop :=
  Onto T A q ∧ KerIs Γ.lam q ∧ RN T A q N
abbrev tw (hθ : IsCrysChar PD emb Γ.χ₁⁻¹ fun i => -D.w i) (T : LocLat G Qp LL O) : LocLat G Qp LL O :=
  twLat T Γ.χ₁⁻¹ hθ.1
variable (RN) in

def Base (hθ : IsCrysChar PD emb Γ.χ₁⁻¹ fun i => -D.w i) (A : Ob k G) (N : Lats k n A.m) : Prop :=
  ∃ (μ : ℕ) (T : LocLat G Qp LL O) (q : ↥(tw hθ T).L.T →ₗ[O] (Fin A.m → k)),
    SumFull PD emb Γ D.t D.Ut μ T ∧ Red Γ RN (tw hθ T) A q N
variable [IsTopologicalRing LL] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
  (hθ : IsCrysChar PD emb Γ.χ₁⁻¹ fun i => -D.w i)
  (hk : Function.Surjective (algebraMap O k) ∧ ∀ x, algebraMap O k x = 0 ↔ Γ.lam ∣ x) (hlam : Irreducible Γ.lam)
  (hsum : StdAdm.SumRule PD emb O) (htw : StdAdm.TwistRule PD emb O)
  (hobj : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q, Onto T A q → F.Obj A)
  (hex : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q (U : ZMod n → Multiset ℤ), Onto T A q → KerIs Γ.lam q → CrysWith PD emb T.ρ U →
    ∃ N : Lats k n A.m, RN T A q N ∧ ∀ i, IsLat (N i))
  (habc : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q (U : ZMod n → Multiset ℤ), Onto T A q → KerIs Γ.lam q → CrysWith PD emb T.ρ U →
    ∀ N : Lats k n A.m, RN T A q N → ∀ w w' : ZMod n → ℕ, (∀ i, ∀ u ∈ U i, -(w i : ℤ) ≤ u ∧ u ≤ w' i) →
    ABC (F.D A) (fun i => w i) (fun i => w' i) N)
  (hsen : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q (U : ZMod n → Multiset ℤ), Onto T A q → KerIs Γ.lam q → CrysWith PD emb T.ρ U →
    ∀ N : Lats k n A.m, RN T A q N → ∀ i x, sen ((F.D A).γ i) (N i) x = resCount (U i) 0 x)
  (hpoly : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q (U : ZMod n → Multiset ℤ), Onto T A q → KerIs Γ.lam q → CrysWith PD emb T.ρ U →
    ∀ N : Lats k n A.m, RN T A q N → ∀ (i : ZMod n) (s : ℕ),
    (∀ u ∈ U i, ∀ a : ℕ, a < s → (l : ℤ) ∣ (a : ℤ) - u → (a : ℤ) = u) → EPoly ((F.D A).γ i) (N i) s)
  (hrk : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q (U : ZMod n → Multiset ℤ), Onto T A q → KerIs Γ.lam q → CrysWith PD emb T.ρ U →
    ∀ N : Lats k n A.m, RN T A q N → ∀ a : ZMod n → ℤ, A.m = 1 → (∀ i, U i = {a i}) →
    ∀ i, pull ((F.D A).φ i) (N (i - 1)) = sh (a i) (N i))
  (hadd : ∀ (T : LocLat G Qp LL O) (A : Ob k G) q (U : ZMod n → Multiset ℤ), Onto T A q → KerIs Γ.lam q → CrysWith PD emb T.ρ U →
    ∀ (T' : LocLat G Qp LL O) (A' : Ob k G) q' (U' : ZMod n → Multiset ℤ),
    Onto T' A' q' → KerIs Γ.lam q' → CrysWith PD emb T'.ρ U' →
    ∀ (Z : LocLat G Qp LL O) (C : Ob k G) r (V : ZMod n → Multiset ℤ),
    Onto Z C r → KerIs Γ.lam r → CrysWith PD emb Z.ρ V →
    ∀ (f : LatHom T.L Z.L) (g : LatHom T'.L Z.L) (a : (Fin A.m → k) →ₗ[k] (Fin C.m → k))
    (b : (Fin A'.m → k) →ₗ[k] (Fin C.m → k)), Function.Bijective (f.f.coprod g.f) →
    (∀ z ∈ Z.L.T, ∃ x ∈ T.L.T, ∃ y ∈ T'.L.T, z = f.f x + g.f y) → IsHom A C a → IsHom A' C b →
    (∀ (x : ↥T.L.T) (x' : ↥Z.L.T), (x' : Z.V) = f.f x → r x' = a (q x)) →
    (∀ (x : ↥T'.L.T) (x' : ↥Z.L.T), (x' : Z.V) = g.f x → r x' = b (q' x)) →
    ∀ (N : Lats k n A.m) (N' : Lats k n A'.m) (L : Lats k n C.m), RN T A q N → RN T' A' q' N' → RN Z C r L →
    ∀ i, L i = F.push A C a N i ⊔ F.push A' C b N' i)
set_option linter.unusedSectionVars false
include hθ hk hlam hsum htw hobj hex habc hsen hpoly hrk hadd
end Sit
end GlobalTheory.BasePairs


