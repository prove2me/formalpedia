-- Prove2me | Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
-- name    : Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:48:02.788452+00:00
-- url     : https://prove2.me/theorems/12d6c63e-ed0b-54a9-8b3e-9979c8c84424
-- title:
--   Slice Integral Delta Ne Bot
-- statement:
--   Definitions and structural lemmas for Slice Integral Delta Ne Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SliceIntegralDeltaNeBot.lean

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
namespace T2
abbrev piL {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (β : Type) (L : Submodule R V) :
    Submodule R (β → V) := Submodule.pi Set.univ fun _ => L
def kronMap (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] {α β : Type} [Fintype β] (t : Matrix β α ℤ) :
    (β → M) →ₗ[R] (α → M) :=
  LinearMap.pi fun a => ∑ b, t b a • LinearMap.proj b
def piKron {ι : Type} [Fintype ι] {α : ι → Type} {R : Type} [CommRing R] (M : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R :=
  Matrix.of fun a b => ∏ i, M i (a i) (b i)
def piKronOn {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, DecidableEq (α i)] {R : Type} [CommRing R]
    (M : ∀ i, Matrix (α i) (α i) R) (s : Finset ι) : Matrix (∀ i, α i) (∀ i, α i) R :=
  Matrix.of fun a b => (∏ i ∈ s, M i (a i) (b i)) * if ∀ i, i ∉ s → a i = b i then 1 else 0
section
variable {ι : Type} [Fintype ι] (G : ι → Type) [∀ i, CommGroup (G i)] [∀ i, DecidableEq (G i)]
abbrev SzIdx : Type := ∀ i, {g : G i // g ≠ 1}
def szVec : Matrix (SzIdx G) (∀ i, G i) ℤ :=
  Matrix.of fun b a => ∏ i, ((if a i = (b i : G i) then 1 else 0) - (if a i = 1 then 1 else 0))
def szGram1 (i : ι) : Matrix {g : G i // g ≠ 1} {g : G i // g ≠ 1} ℤ :=
  Matrix.of fun b c => (if b = c then 1 else 0) + 1
def szGram : Matrix (SzIdx G) (SzIdx G) ℤ := piKron (szGram1 G)
def SzIdx.pt {G : ι → Type} [∀ i, CommGroup (G i)] (b : SzIdx G) : ∀ i, G i := fun i => (b i : G i)
end
end T2
namespace GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
  {A : Type} [Group A] [MulAction A S.D] [SMulCommClass A S.G S.D]
@[reducible] def Slice.WH (σ : S.Slice A) (h : S.Ok) : HLat K :=
  (S.restr σ.T).toH (S.restr_ok h σ.T) (S.restr σ.T).intDel
def Slice.kron (σ : S.Slice A) {β : Type} [Fintype β] (t : Matrix β A ℤ) :
    (β → (S.restr σ.T).EqFun) →ₗ[K] S.EqFun :=
  σ.split.symm.toLinearMap ∘ₗ T2.kronMap K _ t
end GSD
namespace T2
section Index
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
variable {β : Type} [Fintype β]
end Index
section Slope
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
end Slope
section PiKron
variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  {R : Type} [CommRing R]
end PiKron
section KronMap
variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] {α β : Type} [Fintype β]
variable {R M}
end KronMap
section Model
variable {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]
end Model
section Ram
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type)
  [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] {M : Type} [AddCommGroup M] [Module K M]
end Ram
end T2
namespace T2
end T2
namespace GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
variable {S}
theorem Rat.restr (R : S.Rat) (T : SubMulAction S.G S.D) : (S.restr T).Rat where
  pair_rat := R.pair_rat
  act_rat := R.act_rat
  pos := R.pos
variable {A : Type} [Group A] [MulAction A S.D] [SMulCommClass A S.G S.D]
end GSD
namespace GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
  {A : Type} [Group A] [MulAction A S.D] [SMulCommClass A S.G S.D]
end GSD
namespace T2
variable {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]
end T2
namespace GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
  {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)] [MulAction (∀ i, G i) S.D] [SMulCommClass (∀ i, G i) S.G S.D]
end GSD
section Cols
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (hX : X.Ok)
end Cols
end Formalism.L2.Col


