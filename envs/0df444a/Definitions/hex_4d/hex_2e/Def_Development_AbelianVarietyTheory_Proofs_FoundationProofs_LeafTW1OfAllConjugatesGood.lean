-- Prove2me | Definitions.hex_4d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafTW1OfAllConjugatesGood
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafTW1OfAllConjugatesGood
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T13:34:19.63242+00:00
-- url     : https://prove2.me/theorems/4d2eff52-a4ca-5085-b98b-0d9a5c768da2
-- title:
--   Leaf TW1 Of All Conjugates Good
-- statement:
--   Definitions and structural lemmas for Leaf TW1 Of All Conjugates Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeafTW1OfAllConjugatesGood.lean

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_ae.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PlaceBelowAllPowers
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwistIndex
open NumberField IsDedekindDomain
open scoped TensorProduct
section Local
open Formalism.L2.Col Formalism.EigenvalueLevelCeiling
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {emb : K →+* FractionRing O'}
def Induces (emb : K →+* FractionRing O') (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ x : K, v.valuation K x ≤ 1 ↔ emb x ∈ (algebraMap O' (FractionRing O')).range
def Induces.hom (h : Induces emb v) : Ow v →+* O' :=
  ((RingEquiv.ofBijective (algebraMap O' (FractionRing O')).rangeRestrict
    ⟨fun _ _ e => IsFractionRing.injective O' (FractionRing O') (congrArg Subtype.val e),
      RingHom.rangeRestrict_surjective _⟩).symm : _ →+* O').comp
    ((emb.comp (algebraMap (Ow v) K)).codRestrict _ fun r => (h _).1 ((mem_range_ow_iff v _).1 ⟨r, rfl⟩))
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {W : Type} [AddCommGroup W] [Module (FractionRing O') W] [Module O' W] [IsScalarTower O' (FractionRing O') W]
variable [StarRing K]
end Local
section Export
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.IntegralHeckeForms GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke.ToricLatticeDenominators (FmExt eExt incl)
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (E : ExpDat Y) (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ) (Q : Finset (PlE D.host))
  (φ : G D.host.E N.Om →* (X.Ok i k)ˣ)
  (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra (X.O i) O'] [Algebra (X.Ok i k) O']
  [IsScalarTower (X.O i) (X.Ok i k) O']
  {K : Type} [Field K] [NumberField K] {emb : K →+* FractionRing O'}
  {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
def Reads (e : V →ₗ[K] V) (Θ Θψ : Submodule (𝓞 K) V) (rd : V →ₛₗ[emb] FmExt Y i j b O') : Prop :=
  (∃ (n : ℕ) (β : Module.Basis (Fin n) K V), LinearIndependent (FractionRing O') fun a => rd (β a)) ∧
  (∀ x, rd (e x) = eExt Y i j b O' (rd x)) ∧
  Submodule.span O' (rd '' Θ) =
    Submodule.span O' ((fun a => (1 : FractionRing O') ⊗ₜ[X.O i] Y.th i j b a) '' SgJ Y E i j b) ∧
  Submodule.span O' (rd '' Θψ) =
    Submodule.span O' (incl Y i j b O' k '' ⋃ a ∈ SgJ Y E i j b, Y.thPsi i j b k Q φ a)
variable {Y E i j b k Q φ O'}
end Export
section Chain
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df}
  {P : Type} [Group P] [Finite P] {oc : OnConst}
def GoodPartLattice (O : OnObj S P oc) : Prop := ∀ j, IsLatIn (O.Zg j) (cut (O.Zg j) (O.Ms j))
def ThetaFullRank (O : OnObj S P oc) : Prop := AtPair S fun v => ∀ j, IsLatIn (O.Zg j) (O.eJ v j)
end Chain
section Record
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.OnTies GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers
open GlobalTheory.IndefiniteRowSideFullHecke.ToricLatticeDenominators (FmExt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def chosenChar (c : NChoice D) (w : D.what₂.places.Pl) : G D.host.E D.nd.Om →* (D.ntw.Ok (c.twI w) (c.k' w))ˣ :=
  (c.psi' w).comp (D.ntw.art (c.twI w) (c.Q w))
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T0 : Type} (A : FamIn D.what₂.LL Γ Pl0 T0 D.R.m)
def ExportTie (c : NChoice D) (E : IntegralHeckeForms.XD D) {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
    (R : RealDat D A Ks) (ι : Fin D.R.m) (U : Subgroup Γ) (ψ : U →* D.what₂.LLˣ) (ph : ℂ)
    (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (p : ℕ) : Prop :=
  ∃ rd : (Fin (R.nW ι) → D.what₂.LL) →ₛₗ[c.embW (D.plEq.symm v)]
      FmExt D.nexp (c.twI (D.plEq.symm v)) ((ι : ℕ) + 1) (c.sd (D.plEq.symm v)) (c.Oe (D.plEq.symm v)),
    Reads D.nexp E (c.twI (D.plEq.symm v)) ((ι : ℕ) + 1) (c.sd (D.plEq.symm v)) (c.k' (D.plEq.symm v)) (c.Q (D.plEq.symm v))
      (chosenChar c (D.plEq.symm v)) (c.Oe (D.plEq.symm v)) ((R.FW ι).eOp fun g => (idemOf A.X).coeff g)
      (thetaBase R ι U ψ ph v p) (thetaTuple R ι U ψ ph (R.mu v)) rd
variable {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
def TiedAt (c : NChoice D) (E : IntegralHeckeForms.XD D) (O : OnObj S P oc) (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (i : Bs.J)
    (ι : Fin D.R.m) : Prop :=
  ∃ (T : Full D) (_ : Algebra T.J.Q.c.F D.what₂.LL) (R : RealDat D A T.J.Q.c.F)
    (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
    (h : LawsP T.toTop) (fw : FWTie T.J R κ v₀) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p : ℕ)
    (wL wF : WeightFamilies.Wt D ((ι : ℕ) + 1)) (nT : ℕ)
    (z : (Fin (O.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
      D.what₂.LL ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι))
    (act : P → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι) → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι))
    (inc : P →* Γ)
    (ℓ : Γ → (LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l))
    (U : Subgroup Γ) (ψ : U →* D.what₂.LLˣ) (ph : ℂ)
    (y : (Fin (O.nX v i) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (srcDim A ι (R.mu v) U ψ) → D.what₂.LL)),
    OnTie h fw hinj EX p ι wL wF nT O v i z act inc ℓ U ψ ph y ∧ ExportTie A c E R ι U ψ ph v p
variable {A}
def ExportInputs (bkP : BlochKatoReduction.BK D) (I : TwIn D) : Prop :=
  ∀ i, D.ntw.NonzeroIndexPlace i → BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.pin bkP) i ∧ I.Ok i
abbrev Twist (i : D.ntw.Tw) : Type := Σ (Q : Finset (PlE D.host)) (k : ℕ), D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ
def ChosenFrom (c : NChoice D) (w : D.what₂.places.Pl) (i : D.ntw.Tw) (b : Bool) (t : Twist i) : Prop :=
  D.ntw.NonzeroIndexPlace i ∧ D.ntw.NonzeroIndexPlace (c.twI w) ∧ SamePlace i b (c.twI w) (c.sd w) ∧ Disjoint (c.Q w) (D.ntw.S0 (c.twI w)) ∧
    ∃ ψ' : D.ntw.RCG i (c.Q w) →* (D.ntw.Ok i (c.k' w))ˣ, (⟨c.Q w, c.k' w, ψ'⟩ : Twist i) = t ∧
      IsReading i (c.twI w) (c.k' w) (ψ'.comp (D.ntw.art i (c.Q w))) (chosenChar c w)
def IsErrorFamily (E : IntegralHeckeForms.XD D) (i : D.ntw.Tw) (t : Twist i) (ε : ℕ → Bool → ℝ) : Prop :=
  (∀ j b, 0 ≤ ε j b) ∧ ∑ j ∈ Finset.Icc 1 D.R.m, ∑ b : Bool, ε j b ≤ twEps D i ∧
    ∀ (b : Bool) (i' : D.ntw.Tw) (b' : Bool), SamePlace i b i' b' → Disjoint t.1 (D.ntw.S0 i') →
      ∀ φ : G D.host.E D.nd.Om →* (D.ntw.Ok i' t.2.1)ˣ, IsReading i i' t.2.1 (t.2.2.comp (D.ntw.art i t.1)) φ →
        ∀ j ∈ Finset.Icc 1 D.R.m,
          IntegralHeckeForms.IsLatIn (IntegralHeckeForms.eTh D.nexp i' j b' (IntegralHeckeForms.SgJ D.nexp E i' j b')) ((IntegralHeckeForms.V0 D.nexp i' j b').restrictScalars (D.ntw.O i')) →
          PartBAt D.nexp E i' j b' t.2.1 t.1 φ (ε j b)
end Record
end GlobalTheory.TwistIndex


