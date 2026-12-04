-- Prove2me | Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T13:36:41.820047+00:00
-- url     : https://prove2.me/theorems/3bc25edc-148c-5249-993a-8884b1feb346
-- title:
--   Not Onto Of Char Alone
-- statement:
--   Definitions and structural lemmas for Not Onto Of Char Alone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotOntoOfCharAlone.lean

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField IsDedekindDomain Module
namespace GlobalTheory.RealIndexBound
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.OntoChain GlobalTheory.RealIndexBoundProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section Any
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
variable {P : Type} [Group P] [Finite P] {c : OnConst}
end Any
section Block
open scoped Matrix
variable {K : Type} [Field K] [NumberField K] [StarRing K] {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms}
  {v0 : InfinitePlace K} {s : ℕ}
end Block
section ClassSum
open GlobalTheory.OnTies Formalism.IndefR.Mult Formalism.IndefR.FWT
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
variable (R) in

def PhasedLift (ph : Fin D.R.m → ℂ) : Prop :=
  ∀ i t x, (R.HW i (sg0 D A)).e (R.thG i t x) = ph i • postOn _ (R.eWf i (sg0 D A)) (R.thF i t x)
def srcF (F : Face D A) (i : Fin D.R.m) (t : T0) : (Fin (OntoChain.srcDim F i t) → D.what₂.LL) →ₗ[D.what₂.LL] A.fam.amb.FL i t :=
  srcForm A i t F.P0 F.ψ0⁻¹
end ClassSum
section Chart
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
  {P : Type} [Group P] [Finite P] {c : OnConst}
abbrev withCoord (O : OnObj ((R.toCx F).data F.cr false) P c)
    (w : ∀ j, (Fin (O.nZ j) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (R.nW j) → D.what₂.LL)) :
    OnObj ((R.toCx F).data F.cr false) P c :=
  { O with φ := fun j => (w j).symm.toLinearMap ∘ₗ coordMap R F j }
variable {O : OnObj ((R.toCx F).data F.cr false) P c}
  {w : ∀ j, (Fin (O.nZ j) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (R.nW j) → D.what₂.LL)} {inc : P →* G}
end Chart
section Tied
open Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta GlobalTheory.OnTies GlobalTheory.FormTies
open scoped TensorProduct
structure RunData (J : CoreJ D) : Type 1 where
  G : In66 J.Q
  nab : ∀ j, NabV (J.Q.Xo j) J.Q.c
  dδ : ∀ j n, DeltaDat (J.Q.Xo j) J.Q.c n
  xi : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ →* ℂˣ
  half₂ : Ideal (𝓞 D.host.E)
def RunData.full {J : CoreJ D} (r : RunData J) : Full D :=
  { toCore := J.toCore, G := r.G, nab := r.nab, dδ := r.dδ, cE := J.cE, chiW := J.chiW, x₀ := J.x₀, iota := J.iota,
    xi := r.xi, half₂ := r.half₂ }
def RunData.of (T : Full D) : RunData T.J := ⟨T.G, T.nab, T.dδ, T.xi, T.half₂⟩
section One
variable {T : Full D} [inst : Algebra T.J.Q.c.F D.what₂.LL] {R : RealDat D A T.J.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
  {h : LawsP T.toTop} {fw : FWTie T.J R κ v₀} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {p : ℕ}
  {ι : Fin D.R.m} {wL wF : WeightFamilies.Wt D ((ι : ℕ) + 1)} {nT : ℕ}
  {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
  {O : OnObj S P oc} {v : HeightOneSpectrum (𝓞 D.what₂.LL)} {i : Bs.J}
  {z : (Fin (O.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
    D.what₂.LL ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι)}
  {act : P → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι) → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι)}
  {inc : P →* G}
  {ℓ : G → (LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l)}
  {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : ℂ}
  {y : (Fin (O.nX v i) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (OnTies.srcDim A ι (R.mu v) U ψ) → D.what₂.LL)}
end One
variable {J : CoreJ D} [inst : Algebra J.Q.c.F D.what₂.LL] {R : RealDat D A J.Q.c.F} {F : Face D A}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
local instance runAlg (r : RunData J) : Algebra r.full.J.Q.c.F D.what₂.LL := inst
def OnObjLevelCompatibility (F : Face D A) (fw : FWTie J R κ v₀) (hc : LawsCore J.toCore) (run : HeightOneSpectrum (𝓞 D.what₂.LL) → RunData J)
    (h : ∀ v, LawsP (run v).full.toTop) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D)
    (p : HeightOneSpectrum (𝓞 D.what₂.LL) → ℕ)
    (wL wF : HeightOneSpectrum (𝓞 D.what₂.LL) → ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (nT : ℕ)
    (ℓ : ∀ i : Fin D.R.m, G → (LaMod (J.Q.Dw ((i : ℕ) + 1)) J.Q.l ≃ₗ[𝓞 D.host.E] LaMod (J.Q.Dw ((i : ℕ) + 1)) J.Q.l))
    (ph : Fin D.R.m → ℂ) {P : Type} [Group P] [Finite P] (inc : P →* G) {c : OnConst}
    (O : OnObj ((R.toCx F).data F.cr false) P c) : Prop :=
  ∃ (z : ∀ i : Fin D.R.m, (Fin (O.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
      D.what₂.LL ⊗[(recB hc).KO] (recB hc).Cusp ((i : ℕ) + 1) (κ i))
    (act : ∀ i : Fin D.R.m, P → (recB hc).Cusp ((i : ℕ) + 1) (κ i) → (recB hc).Cusp ((i : ℕ) + 1) (κ i))
    (y : ∀ v (i : Fin D.R.m), (Fin (O.nX v i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
      (Fin (OnTies.srcDim A i (R.mu v) F.P0 F.ψ0⁻¹) → D.what₂.LL)),
    ∀ v (i : Fin D.R.m), OnTie (T := (run v).full) (R := R) (h v) fw hinj EX (p v) i (wL v i) (wF v i) nT O v i
        (z i) (act i) inc (ℓ i) F.P0 F.ψ0⁻¹ (ph i) (y v i) ∧
      ActionPin (T := (run v).full) (R := R) (h v) fw i (ℓ i)
variable (R F) in

def TwistedRational (ph : Fin D.R.m → ℂ) : Prop :=
  ∀ w ∈ R.twPl, ∀ i, ClassSumRational R i (R.mu w) F.P0 F.ψ0⁻¹ (ph i)
variable {fw : FWTie J R κ v₀} {hc : LawsCore J.toCore} {run : HeightOneSpectrum (𝓞 D.what₂.LL) → RunData J}
  {h : ∀ v, LawsP (run v).full.toTop} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D}
  {p : HeightOneSpectrum (𝓞 D.what₂.LL) → ℕ}
  {wL wF : HeightOneSpectrum (𝓞 D.what₂.LL) → ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {nT : ℕ}
  {ℓ : ∀ i : Fin D.R.m, G → (LaMod (J.Q.Dw ((i : ℕ) + 1)) J.Q.l ≃ₗ[𝓞 D.host.E] LaMod (J.Q.Dw ((i : ℕ) + 1)) J.Q.l)}
  {ph : Fin D.R.m → ℂ} {c : OnConst} {s : ℕ}
def scaledSpan {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P6 j) (hinj : Function.Injective D.what₂.OtoLL)
    (EX : ErrX D) (p : ℕ) (ka wL wF : WeightFamilies.Wt D j) (nT : ℕ) {K : Type} [Field K] [NumberField K] [Algebra B.KO K] {n : ℕ}
    (z : (Fin n → K) ≃ₗ[K] K ⊗[B.KO] B.Cusp j ka) : Submodule (𝓞 K) (Fin n → K) :=
  spanK z {f | X.inc ka f ∈ X.Theta (scalOfP B hinj EX p ka wL wF nT) ka wL wF nT}
def shortSpan {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P6 j) (ka : WeightFamilies.Wt D j)
    {K : Type} [Field K] [NumberField K] [Algebra B.KO K] {n : ℕ}
    (z : (Fin n → K) ≃ₗ[K] K ⊗[B.KO] B.Cusp j ka) : Submodule (𝓞 K) (Fin n → K) :=
  spanK z (X.shortTh ka : Set _)
def runScalar (B : WeightFamilies.Prov D) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) {j : ℕ} (ka wL wF : WeightFamilies.Wt D j)
    (nT : ℕ) (K : Type) [Field K] [Algebra B.KO K] : K :=
  algebraMap B.KO K (sigRec B hinj EX ka wL wF nT : 𝓞 B.KO)
end Tied
end GlobalTheory.RealIndexBound


