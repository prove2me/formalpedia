-- Prove2me | Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:13:27.955581+00:00
-- url     : https://prove2.me/theorems/d24d1d8e-9917-5a75-b334-341e147dbcfa
-- title:
--   Leaf Data Of On Tie Of Integral
-- statement:
--   Definitions and structural lemmas for Leaf Data Of On Tie Of Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeafDataOfOnTieOfIntegral.lean

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_29.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistTrivialOnRational
import Definitions.hex_25.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDetOfMemSt
import Definitions.hex_3a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightOnDatum
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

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
namespace GlobalTheory.TraceLattice
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Trace
variable {K Z P : Type} [Field K] [NumberField K] [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z]
  [IsScalarTower (𝓞 K) K Z] [Group P] (ρ : Representation K P Z) (U : Subgroup P) [Fintype U] (ψ : P → 𝓞 K)
def trace : Z →ₗ[K] Z := ∑ u : U, ((ψ (u : P) : 𝓞 K) : K) • ρ (u : P)⁻¹
variable {ρ U ψ}
end Trace
variable {D : D7}
def ShortSpanFG {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P6 j) (w : WeightFamilies.Wt D j) : Prop :=
  (X.shortTh w).FG
section Coord
variable {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}
end Coord
section Forms
variable {T : Full D} {h : LawsP T.toTop} {j : ℕ} {w : WeightFamilies.Wt D j} {K : Type} [Field K] [NumberField K]
  [Algebra (recB h.toLawsCore).KO K] {n : ℕ}
  {z : (Fin n → K) ≃ₗ[K] K ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp j w} {P : Type} [Group P]
  {ρ : Representation K P (Fin n → K)} {U : Subgroup P} [Fintype U] {ψ : P → 𝓞 K}
  {ℓ : P → (LaMod (T.Q.Dw j) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw j) T.Q.l)}
  {act : P → (recB h.toLawsCore).Cusp j w → (recB h.toLawsCore).Cusp j w}
end Forms
section Main
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
def DetOneOn {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} (U : Subgroup G)
    (ℓ : G → (LaMod Dw l ≃ₗ[𝓞 E] LaMod Dw l)) : Prop :=
  ∀ u ∈ U, DetOne (ℓ u)
variable (A) in

def TiedAt (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (O : OnObj S P oc) (inc : P →* G) (U : Subgroup G)
    (ψ : U →* D.what₂.LLˣ)
    (Q : ∀ (B : WeightFamilies.Prov D) (P6 : ModuliIntegralCharts.Prov D) (j : ℕ), WeightAlgebra.PJ D B P6 j → ℕ → (ka wL wF : WeightFamilies.Wt D j) → ℕ → Prop)
    (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (i : Bs.J) : Prop :=
  ∃ (T : Full D) (_ : Algebra T.J.Q.c.F D.what₂.LL) (R : RealDat D A T.J.Q.c.F)
    (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
    (h : LawsP T.toTop) (fw : FWTie T.J R κ v₀) (p : ℕ) (ι : Fin D.R.m) (wL wF : WeightFamilies.Wt D ((ι : ℕ) + 1)) (nT : ℕ),
    ∃ z act ℓ ph y, OnTie h fw hinj EX p ι wL wF nT O v i z act inc ℓ U ψ ph y ∧ LawsFull T ∧
      TwistTrivialOnRational T ((ι : ℕ) + 1) ∧ (κ ι).n = D.R.nV ∧ (κ ι).LastPos ∧ DetOneOn U ℓ ∧
      Q _ _ _ (recPJ h ((ι : ℕ) + 1) (inR_succ ι)) p (κ ι) wL wF nT
variable {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {O : OnObj S P oc} {inc : P →* G} {U : Subgroup G}
  {ψ : U →* D.what₂.LLˣ}
end Main
section Pins
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section One
variable {T : Full D} [Algebra T.J.Q.c.F D.what₂.LL]
def HalfPin (R : RealDat D A T.J.Q.c.F) : Prop := T.Q.l.Mb = ∏ PP ∈ R.Pg, PP.asIdeal
def UnipPin (R : RealDat D A T.J.Q.c.F) (U : Subgroup G) : Prop :=
  ∀ g, g ∈ U ↔ ∀ PP : R.Pg, R.eG g PP ∈ unip (kP PP.1) D.R.r
variable {R : RealDat D A T.J.Q.c.F} {ι : Fin D.R.m}
end One
variable {L : SizeData₂ D} {Pm : ParameterChoice' D L}
variable {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
variable (A) in

def PinnedAt (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D)
    (O : OnObj S P oc) (inc : P →* G) (U : Subgroup G) (ψ : U →* D.what₂.LLˣ)
    (Q : ∀ (B : WeightFamilies.Prov D) (P6 : ModuliIntegralCharts.Prov D) (j : ℕ), WeightAlgebra.PJ D B P6 j → ℕ → (ka wL wF : WeightFamilies.Wt D j) → ℕ → Prop)
    (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (i : Bs.J) : Prop :=
  ∃ (T : Full D) (_ : Algebra T.J.Q.c.F D.what₂.LL) (R : RealDat D A T.J.Q.c.F)
    (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
    (h : LawsP T.toTop) (fw : FWTie T.J R κ v₀) (p : ℕ) (ι : Fin D.R.m) (wL wF : WeightFamilies.Wt D ((ι : ℕ) + 1)) (nT : ℕ),
    ∃ z act ℓ ph y, OnTie h fw hinj EX p ι wL wF nT O v i z act inc ℓ U ψ ph y ∧ LawsFull T ∧
      κ ι = kaR Tp hK ((ι : ℕ) + 1) ∧ RunPin R ι (κ ι).n v p ∧ LevelPin R ι ℓ ∧ HalfPin R ∧ UnipPin R U ∧
      Q _ _ _ (recPJ h ((ι : ℕ) + 1) (inR_succ ι)) p (κ ι) wL wF nT
variable {Tp : ParamsT D L Pm} {hK : DV.KapDef D} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {O : OnObj S P oc}
  {inc : P →* G} {U : Subgroup G} {ψ : U →* D.what₂.LLˣ}
end Pins
end GlobalTheory.TraceLattice


