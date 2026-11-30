-- Prove2me | Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
-- name    : Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T18:56:38.72279+00:00
-- url     : https://prove2.me/theorems/53e49793-1cfa-5c48-ba86-e9f6f5e48ab7
-- title:
--   Chain From Primitive Data
-- statement:
--   Definitions and structural lemmas for Chain From Primitive Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/ChainFromPrimitiveData.lean

import Definitions.hex_b9.hex_f1.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_LocalToDisplayFree
import Definitions.hex_71.hex_fe.Def_Formalism_CharacterColumnKernels_StatementBC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
def bcT {O : Type} (O' : Type) [CommRing O] [CommRing O'] [Algebra O O'] {X : Type}
    (T : Subalgebra O (X → O)) : Subalgebra O' (X → O') :=
  Algebra.adjoin O' ((fun f : X → O => algebraMap O O' ∘ f) '' (T : Set (X → O)))
def bcM {O : Type} (O' : Type) [CommRing O] [CommRing O'] [Algebra O O'] {X d : Type}
    (a : X → Matrix d d O) : X → Matrix d d O' := fun x => (a x).map (algebraMap O O')
def bcR {O : Type} (O' : Type) [CommRing O] [CommRing O'] [Algebra O O'] {X d G : Type} [Fintype d]
    [DecidableEq d] [Group G] (r : G →* (X → Matrix d d O)) : G →* (X → Matrix d d O') where
  toFun g := bcM O' (r g)
  map_one' := by
    funext x
    simp [bcM]
  map_mul' g h := by
    funext x
    simp [bcM, Matrix.map_mul]
def bcChar {O : Type} (O' : Type) [CommRing O] [CommRing O'] [Algebra O O'] {G : Type} [Group G]
    (χ : G →* Oˣ) : G →* O'ˣ := (Units.map (algebraMap O O').toMonoidHom).comp χ
def StatBcSpan : Prop :=
  ∀ (O O' : Type) [CommRing O] [CommRing O'] [Algebra O O'] (X : Type) (T : Subalgebra O (X → O)),
    (bcT O' T : Set (X → O')) =
      Submodule.span O' ((fun f : X → O => algebraMap O O' ∘ f) '' (T : Set (X → O)))
def StatBcLocal : Prop :=
  ∀ (O O' : Type) [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O'] [Algebra O O']
    [IsLocalHom (algebraMap O O')] (X : Type) [Finite X] [Nonempty X] (T : Subalgebra O (X → O)),
    IsLocalRing T → IsLocalRing (bcT O' T)
def StatAbsIrrExt : Prop :=
  ∀ (k k' : Type) [Field k] [Field k'] (f : k →+* k') (n : Type) [Fintype n] [DecidableEq n] (G : Type)
    [Monoid G] (ρ : G →* Matrix n n k), AbsIrr ρ → AbsIrr (fun g => (ρ g).map f)
def StatBcRank : Prop :=
  ∀ (O : Type) [CommRing O] [IsLocalRing O] (F F' : Type) [Field F] [Field F'] (f : O →+* F)
    (f' : O →+* F') (d : Type) [Fintype d] [DecidableEq d] (e : Matrix d d O), e * e = e →
    (e.map f').rank = (e.map f).rank
def StatBcSplit : Prop :=
  ∀ (K : Type) [Field K] (d : Type) [Fintype d] [DecidableEq d] (e a : Matrix d d K) (t : ℕ),
    e * e = e → e * a = a → a * e = a → e.rank = t →
    (blockPoly e a).Monic ∧ (blockPoly e a).natDegree = t ∧
    ((blockPoly e a).Separable → (blockPoly e a).Splits →
      ∃ α : Fin t → K, Function.Injective α ∧
        blockPoly e a = ∏ i, (Polynomial.X - Polynomial.C (α i)))
def StatBridge : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] (X : Type) (T : Subalgebra O (X → O)) (d : Type) [Fintype d]
    [DecidableEq d] (G : Type) [Group G] (r : G →* (X → Matrix d d O)) (π : X)
    (eB : X → Matrix d d O), eB ∈ tSpan T r → eB * eB = eB →
    ∀ (m : ℕ) (jj : Fin m → X → O) (a : Fin m → X → Matrix d d O),
      (∀ i, jj i ∈ T ∧ jj i π = 0 ∧ a i ∈ tSpan T r) → ∀ c : O,
      let s : X → Matrix d d O := fun x => c • ∑ i, jj i x • (eB x * a i x * eB x)
      s ∈ tSpan T r ∧ eB * s = s ∧ s * eB = s ∧ s π = 0
def StatStageC : Prop :=
  ∀ (O O' : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Free O O']
    [Module.Finite O O'] (e : ℕ),
    (∀ y : O, IsDiscreteValuationRing.addVal O' (algebraMap O O' y) =
      e * IsDiscreteValuationRing.addVal O y) →
    ∀ (X : Type) [Fintype X] (T : Subalgebra O (X → O)) (d : Type) [Fintype d] [DecidableEq d]
      (G : Type) [Group G] (r : G →* (X → Matrix d d O)) (π : X) (t : ℕ) (bl : d → Fin (t + 1))
      (χ₁ ε : G →* Oˣ),
    PrimHyp O T r π bl χ₁ ε →
    AbsIrr (fun g => ((r g π).toSquareBlock bl 0).map (IsLocalRing.residue O)) →
    ∀ eB e₁ : X → Matrix d d O, IdemHyp O T r π bl eB e₁ →
    ∀ (g₀ : G) (s : X → Matrix d d O), s ∈ tSpan T r → eB * s = s → s * eB = s → s π = 0 →
    (∀ x, (blockPoly ((eB x).map (algebraMap O (FractionRing O)))
      ((eB x * r g₀ x * eB x + s x).map (algebraMap O (FractionRing O)))).Separable) →
    (∀ x, ((blockPoly (eB x) (eB x * r g₀ x * eB x + s x)).map
      ((algebraMap O' (FractionRing O')).comp (algebraMap O O'))).Splits) →
    PrimHyp O' (bcT O' T) (bcR O' r) π bl (bcChar O' χ₁) (bcChar O' ε) ∧
    AbsIrr (fun g => ((bcR O' r g π).toSquareBlock bl 0).map (IsLocalRing.residue O')) ∧
    IdemHyp O' (bcT O' T) (bcR O' r) π bl (bcM O' eB) (bcM O' e₁) ∧
    DistinctEigenvalueCornerPerturbation O' (bcT O' T) (bcR O' r) π t g₀ (bcM O' eB) (bcM O' s) ∧
    ∀ Z : Set X, vcc (bcT O' T) Z π = e * vcc T Z π
def StatDeltaBc : Prop :=
  ∀ (O O' : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (e : ℕ),
    (∀ y : O, IsDiscreteValuationRing.addVal O' (algebraMap O O' y) =
      e * IsDiscreteValuationRing.addVal O y) →
    (∀ (X d G : Type) [Fintype d] [DecidableEq d] [Group G] (t : ℕ) (bl : d → Fin (t + 1))
      (T : Subalgebra O (X → O)) (r : G →* (X → Matrix d d O)) (π : X) (χ₁ ε : G →* Oˣ) (g₀ : G)
      (eB e₁ s : X → Matrix d d O) (D' : RingData O' X d G t bl),
      RingDef O' (bcT O' T) (bcR O' r) π (bcChar O' χ₁) (bcChar O' ε) g₀ (bcM O' eB) (bcM O' e₁)
        (bcM O' s) D' →
      D'.δO = algebraMap O O'
        (∏ i ∈ Finset.Ioo 0 t, ((χ₁ g₀ : O) - (χ₁ g₀ : O) * (((ε g₀)⁻¹ ^ i : Oˣ) : O))) ∧
      IsDiscreteValuationRing.addVal O' D'.δO = e * IsDiscreteValuationRing.addVal O
        (∏ i ∈ Finset.Ioo 0 t, ((χ₁ g₀ : O) - (χ₁ g₀ : O) * (((ε g₀)⁻¹ ^ i : Oˣ) : O)))) ∧
    ∀ ℓ : ℕ, Module.length O' (O' ⧸ Ideal.span {(ℓ : O')}) =
      e * Module.length O (O ⧸ Ideal.span {(ℓ : O)})
def ChainOver (O O' : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (e : ℕ) {X d G : Type}
    [Fintype d] [DecidableEq d] [Group G] (T : Subalgebra O (X → O)) (r : G →* (X → Matrix d d O))
    (π : X) (t : ℕ) (ht : 1 ≤ t) (bl : d → Fin (t + 1)) (χ₁ ε : G →* Oˣ) (g₀ : G)
    (eB e₁ s : X → Matrix d d O) : Prop :=
  ∃ D : RingData O' X d G t bl,
    RingDef O' (bcT O' T) (bcR O' r) π (bcChar O' χ₁) (bcChar O' ε) g₀ (bcM O' eB) (bcM O' e₁)
      (bcM O' s) D ∧
    (∃ (_ : IsNoetherian D.R' D.R') (_ : ∀ x', IsScalarTower D.T' D.R' (EvalSp O' d D.R' x'))
      (_ : ∀ k, SMulCommClass D.R' O' (blockRestrictedRepresentationType bl D.ρk k))
      (_ : ∀ k, IsScalarTower D.T' D.R' (blockRestrictedRepresentationType bl D.ρk k))
      (_ : ∀ k, IsScalarTower O' D.R' (blockRestrictedRepresentationType bl D.ρk k)),
      D.Top (bcT O' T) ht ∧
      ∀ Z : Set X, LocalToDisplayFree O' X D.X' (bcT O' T) Z D.p d D.R' D.T' G D.r D.χ D.E D.e₁ D.δ D.π'
        t ht bl D.ρk D.δO) ∧
    ∀ Z : Set X, vcc (bcT O' T) Z (D.p D.π') = e * vcc T Z π
def ChainHyp (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X : Type}
    (T : Subalgebra O (X → O)) {d : Type} [Fintype d] [DecidableEq d] {G : Type} [Group G]
    (r : G →* (X → Matrix d d O)) (π : X) {t : ℕ} (bl : d → Fin (t + 1)) (χ₁ ε : G →* Oˣ) (g₀ : G) :
    Prop :=
  PrimHyp O T r π bl χ₁ ε ∧
  AbsIrr (fun g => ((r g π).toSquareBlock bl 0).map (IsLocalRing.residue O)) ∧
  2 ≤ Fintype.card {a // bl a = 0} ∧
  (∀ x, ∃ (m : ℕ) (c : d → Fin m) (P : Matrix d d (FractionRing O)),
    BlockDiagonalIrreducibleAt (fun g => (r g x).map (algebraMap O (FractionRing O))) m c P) ∧
  (∀ i j : ℕ, i < t → j < t → (ε g₀) ^ i = (ε g₀) ^ j → i = j)
def ChainAB (O : Type) [CommRing O] [IsDomain O] {X : Type} (T : Subalgebra O (X → O)) {d : Type}
    [Fintype d] [DecidableEq d] {G : Type} [Group G] (r : G →* (X → Matrix d d O)) (π : X) {t : ℕ}
    (bl : d → Fin (t + 1)) (g₀ : G) (c : O) (eB e₁ s : X → Matrix d d O) : Prop :=
  IdemHyp O T r π bl eB e₁ ∧
  (∃ (m : ℕ) (jj : Fin m → X → O) (a : Fin m → X → Matrix d d O),
    (∀ i, jj i ∈ T ∧ jj i π = 0 ∧ a i ∈ tSpan T r) ∧
    s = fun x => c • ∑ i, jj i x • (eB x * a i x * eB x)) ∧
  (∀ x, (blockPoly ((eB x).map (algebraMap O (FractionRing O)))
    ((eB x * r g₀ x * eB x + s x).map (algebraMap O (FractionRing O)))).Separable)
def ChainFromPrimitiveData : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (X : Type) [Fintype X] (T : Subalgebra O (X → O))
    (d : Type) [Fintype d] [DecidableEq d] (G : Type) [Group G] (r : G →* (X → Matrix d d O)) (π : X)
    (t : ℕ) (ht : 1 ≤ t) (bl : d → Fin (t + 1)) (χ₁ ε : G →* Oˣ) (g₀ : G),
    ChainHyp O T r π bl χ₁ ε g₀ → ∀ (L : ℕ) (ϖ : O), ϖ ≠ 0 →
    ∃ eB e₁ s : X → Matrix d d O, ChainAB O T r π bl g₀ (ϖ ^ L) eB e₁ s ∧
      ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
        [Module.Free O O'] [Module.Finite O O'] (e : ℕ),
        (∀ y : O, IsDiscreteValuationRing.addVal O' (algebraMap O O' y) =
          e * IsDiscreteValuationRing.addVal O y) →
        (∀ x, ((blockPoly (eB x) (eB x * r g₀ x * eB x + s x)).map
          ((algebraMap O' (FractionRing O')).comp (algebraMap O O'))).Splits) →
        ChainOver O O' e T r π t ht bl χ₁ ε g₀ eB e₁ s
def StatSplitExt : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (X : Type) [Fintype X] (P : X → Polynomial O),
    (∀ x, (P x).Monic) → (∀ x, ((P x).map (algebraMap O (FractionRing O))).Separable) →
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
      (_ : Algebra O O') (_ : Module.Free O O') (_ : Module.Finite O O') (e : ℕ),
      (∀ y : O, IsDiscreteValuationRing.addVal O' (algebraMap O O' y) =
        e * IsDiscreteValuationRing.addVal O y) ∧
      ∀ x, ((P x).map ((algebraMap O' (FractionRing O')).comp (algebraMap O O'))).Splits
def ChainWithExtension : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (X : Type) [Fintype X] (T : Subalgebra O (X → O))
    (d : Type) [Fintype d] [DecidableEq d] (G : Type) [Group G] (r : G →* (X → Matrix d d O)) (π : X)
    (t : ℕ) (ht : 1 ≤ t) (bl : d → Fin (t + 1)) (χ₁ ε : G →* Oˣ) (g₀ : G),
    ChainHyp O T r π bl χ₁ ε g₀ → ∀ (L : ℕ) (ϖ : O), ϖ ≠ 0 →
    ∃ eB e₁ s : X → Matrix d d O, ChainAB O T r π bl g₀ (ϖ ^ L) eB e₁ s ∧
      ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
        (_ : Algebra O O') (_ : Module.Free O O') (_ : Module.Finite O O') (e : ℕ),
        (∀ y : O, IsDiscreteValuationRing.addVal O' (algebraMap O O' y) =
          e * IsDiscreteValuationRing.addVal O y) ∧
        ChainOver O O' e T r π t ht bl χ₁ ε g₀ eB e₁ s
end Formalism.RepresentationBoundsCohomology.ringDataObjects


