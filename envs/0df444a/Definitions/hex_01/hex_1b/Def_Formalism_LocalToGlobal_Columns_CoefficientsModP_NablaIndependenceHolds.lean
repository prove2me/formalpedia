-- Prove2me | Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
-- name    : Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:49:06.866655+00:00
-- url     : https://prove2.me/theorems/011b1958-c50c-4d17-824c-4ef5faca27fd
-- title:
--   Nabla Independence Holds
-- statement:
--   Definitions and structural lemmas for Nabla Independence Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section Gen
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
def nbGen (S : ι → Set (MvPolynomial (Fin n × Fin n) K)) : Set (Pol K ι n) :=
  {P | ∃ f : ι → MvPolynomial (Fin n × Fin n) K, (∀ τ, f τ ∈ S τ) ∧ P = ten f}
def bideterminantsOfShape (K : Type) [Field K] {n : ℕ} (ν : Fin n → ℕ) : Set (MvPolynomial (Fin n × Fin n) K) :=
  {f | ∃ (N : ℕ) (sz : Fin N → ℕ) (hsz : ∀ k, sz k ≤ n) (I : ∀ k, Fin (sz k) → Fin n),
    Formalism.GradedWeylDivisibility.shapeDeg sz = ν ∧ f = Formalism.GradedWeylDivisibility.bideterminant K sz hsz I}
def nbWord (K : Type) [Field K] {n : ℕ} (ν : Fin n → ℕ) : Set (MvPolynomial (Fin n × Fin n) K) :=
  Set.range fun w : List (Fin n × Fin n × ℕ) => Formalism.GradedWeylDivisibility.applyWord K w (Formalism.GradedWeylDivisibility.hw K le_rfl ν)
end Gen
section Loc
variable {K : Type} [Field K] [NumberField K]
local notation "Ow" => Formalism.L2.Col.Ow
variable {ι : Type} [Fintype ι] {n : ℕ}
def nbNabW (w : HeightOneSpectrum (𝓞 K)) (lam : ι → DomWeight n) : Submodule (Ow w) (Pol K ι n) :=
  Formalism.GradedWeylDivisibility.tensorLat (Ow w) K fun τ =>
    (nablaSq (Ow w) n (lam τ)).map (mapAlgHom (σ := Fin n × Fin n) (Algebra.ofId (Ow w) K)).toLinearMap
def nbDelW (w : HeightOneSpectrum (𝓞 K)) (lam : ι → DomWeight n) : Submodule (Ow w) (Pol K ι n) :=
  Formalism.GradedWeylDivisibility.tensorLat (Ow w) K fun τ =>
    (delSq (Ow w) n (lam τ)).map (mapAlgHom (σ := Fin n × Fin n) (Algebra.ofId (Ow w) K)).toLinearMap
end Loc
section Stab
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
end Stab
section Scale
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
end Scale
section Main
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
def NbStab (lam : ι → DomWeight n) (T : Submodule (𝓞 K) (Pol K ι n)) : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 K)) (u : ι → GL (Fin n) (Ow w)) (g : ι → GL (Fin n) K),
    (∀ τ, (u τ : Matrix (Fin n) (Fin n) (Ow w)).map (algebraMap (Ow w) K) = (g τ : Matrix (Fin n) (Fin n) K)) →
    ∀ x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T, actP lam g x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T
end Main
section Sandwich
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
def nbN (lam : ι → DomWeight n) : ℕ := (∑ τ, ∑ t, (lam τ).natW t) + ∑ τ, n * (lam τ).detShift.natAbs
end Sandwich
section Lattice
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
def NbComm (lam : ι → DomWeight n) (T : Submodule (𝓞 K) (Pol K ι n)) : Prop :=
  ∃ c : 𝓞 K, c ≠ 0 ∧ (∀ x ∈ nabStd K lam, c • x ∈ T) ∧ T ≤ nabStd K lam
def nbAt (lam : ι → DomWeight n) (T : Submodule (𝓞 K) (Pol K ι n)) (M : ι → Submodule (𝓞 K) (Fin n → K))
    (w : HeightOneSpectrum (𝓞 K)) : Submodule (𝓞 K) (Pol K ι n) :=
  ⨅ (B : ι → GL (Fin n) K) (_ : ∀ τ, IsBasisAt w (M τ) (B τ)),
    (Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T).comap ((actP lam B⁻¹).restrictScalars (𝓞 K))
end Lattice
end Formalism.L2.DIV


