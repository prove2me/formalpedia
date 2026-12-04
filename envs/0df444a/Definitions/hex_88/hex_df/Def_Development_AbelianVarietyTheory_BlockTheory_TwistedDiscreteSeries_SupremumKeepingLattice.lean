-- Prove2me | Definitions.hex_88.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumKeepingLattice
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumKeepingLattice
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T19:10:02.967298+00:00
-- url     : https://prove2.me/theorems/88df1eff-1cd5-52e7-a625-9f8a4b35f40e
-- title:
--   Supremum Keeping Lattice
-- statement:
--   Definitions and structural lemmas for Supremum Keeping Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SupremumKeepingLattice.lean

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_8d.hex_00.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeckeJ
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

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
namespace GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues
section Forms
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
  {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
  {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
  {G : Type} [Group G] [Fintype G] (X : FormsL LL Ks WL W G)
def ball (la : HeightOneSpectrum (𝓞 Ks)) (B : ℝ) : Set X.WK := {f | ∀ y : X.Pt la, X.nrm la y f ≤ B}
def onK (h : WL →ₗ[LL] WL) (hK : ∀ x ∈ X.WK, h x ∈ X.WK) : X.WK →ₗ[Ks] X.WK := (h.restrictScalars Ks).restrict hK
def LiesOver (la : HeightOneSpectrum (𝓞 Ks)) {K' : Type} [Field K'] [Algebra Ks K'] (O : ValuationSubring K') : Prop :=
  ∀ a : Ks, algebraMap Ks K' a ∈ O ↔ la.valuation Ks a ≤ 1
def latK (la : HeightOneSpectrum (𝓞 Ks)) {K' : Type} [Field K'] [Algebra Ks K'] (O : ValuationSubring K') :
    Submodule O (K' ⊗[Ks] X.WK) :=
  Submodule.span O ((fun f => (1 : K') ⊗ₜ[Ks] f) '' ball X la 1)
def partK (U : Submodule LL WL) (K' : Type) [Field K'] [Algebra Ks K'] : Submodule K' (K' ⊗[Ks] X.WK) :=
  ((U.restrictScalars Ks).comap X.WK.subtype).baseChange K'
def latL (la : HeightOneSpectrum (𝓞 Ks)) {K' : Type} [Field K'] [Algebra LL K'] (O : ValuationSubring K') :
    Submodule O (K' ⊗[LL] WL) :=
  Submodule.span O ((fun f : X.WK => (1 : K') ⊗ₜ[LL] (f : WL)) '' ball X la 1)
def KeepsTypes (h : WL →ₗ[LL] WL) : Prop :=
  (∀ g, h ∘ₗ X.ρ g = X.ρ g ∘ₗ h) ∧ (∀ eC : G → LL, h ∘ₗ X.eOp eC = X.eOp eC ∘ₗ h) ∧
    (∀ (J : Subgroup G) (lam : J →* LLˣ), ∀ x ∈ X.typeP J lam, h x ∈ X.typeP J lam) ∧
    ∀ eC : G → LL, ∀ x ∈ X.good eC, h x ∈ X.good eC
def KeepsLatK (h : WL →ₗ[LL] WL) (hK : ∀ x ∈ X.WK, h x ∈ X.WK) (la : HeightOneSpectrum (𝓞 Ks)) : Prop :=
  ∀ (K' : Type) [Field K'] [Algebra Ks K'] (O : ValuationSubring K'), LiesOver la O →
    ∀ x ∈ latK X la O, (onK X h hK).baseChange K' x ∈ latK X la O ∧
      ∀ (J : Subgroup G) (lam : J →* LLˣ),
        (x ∈ partK X (X.typeP J lam) K' → (onK X h hK).baseChange K' x ∈ partK X (X.typeP J lam) K') ∧
        ∀ eC : G → LL, x ∈ partK X (X.Wgood J lam eC) K' → (onK X h hK).baseChange K' x ∈ partK X (X.Wgood J lam eC) K'
def KeepsLatL (h : WL →ₗ[LL] WL) (la : HeightOneSpectrum (𝓞 Ks)) : Prop :=
  ∀ (K' : Type) [Field K'] [Algebra LL K'] [Algebra Ks K'] [IsScalarTower Ks LL K'] (O : ValuationSubring K'), LiesOver la O →
    ∀ x ∈ latL X la O, h.baseChange K' x ∈ latL X la O ∧
      ∀ (J : Subgroup G) (lam : J →* LLˣ),
        (x ∈ (X.typeP J lam).baseChange K' → h.baseChange K' x ∈ (X.typeP J lam).baseChange K') ∧
        ∀ eC : G → LL, x ∈ (X.Wgood J lam eC).baseChange K' → h.baseChange K' x ∈ (X.Wgood J lam eC).baseChange K'
structure KeepsSup (h : WL →ₗ[LL] WL) (hK : ∀ x ∈ X.WK, h x ∈ X.WK) (la : HeightOneSpectrum (𝓞 Ks)) : Prop where

  unitBall : ∀ f ∈ ball X la 1, onK X h hK f ∈ ball X la 1

  types : KeepsTypes X h

  latK : KeepsLatK X h hK la

  latL : KeepsLatL X h la
end Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (i : Fin D.R.m)
structure ReadPinned : Prop where
  frame : ∃ hV : T.V ((i : ℕ) + 1) (res T (sg0 D A)) = Wc D i,
    FramePin T R i (res T (sg0 D A)) hV ∧ JEvAt T R κ v₀ i (sg0 D A) hV
  inj : Function.Injective ((R.FW i).j (sg0 D A))
  act : RhoIs (sg0 D A) ((R.FW i).j (sg0 D A)) (R.HW i (sg0 D A)).e (actW R i (sg0 D A)) (R.FW i).chi (R.FW i).ρ
def hkConst (P : Formalism.L2.DIV.Pl D.host.E) (k : ℕ) : ℂ :=
  (muAt T R i P)⁻¹ ^ k * (Nat.card (kP P) : ℂ)⁻¹ ^ (k * D.R.nV / 2)
def IsHecke (P : Formalism.L2.DIV.Pl D.host.E) (k : ℕ) (Rc : Finset (GA D (Wc D i)))
    (h : (Fin (R.nW i) → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (R.nW i) → D.what₂.LL)) : Prop :=
  HeckeJ.IsHkJ (sg0 D A) ((R.FW i).j (sg0 D A)) (R.HW i (sg0 D A)).e (heckeOn (R.MW i (sg0 D A)) Rc) (hkConst T R i P k) h
def SupAt : Prop :=
  ∀ (P : Formalism.L2.DIV.Pl D.host.E) (p k : ℕ) (α : GA D (Wc D i)) (Rc : Finset (GA D (Wc D i))),
    IsUnitaryHeckeOperatorSplitPrimeData T R i P p k α Rc →
    ∀ (h : (Fin (R.nW i) → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (R.nW i) → D.what₂.LL)), IsHecke T R i P k Rc h →
    ∀ (hK : ∀ x ∈ (R.FW i).WK, h x ∈ (R.FW i).WK) (la : HeightOneSpectrum (𝓞 T.Q.c.F)),
      (p : 𝓞 T.Q.c.F) ∉ la.asIdeal → KeepsSup (R.FW i) h hK la
def HkSup : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m)
    (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A)
    (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec),
    R.Char F → FWTie T R κ v₀ → ∀ i : Fin D.R.m, ReadPinned T R κ v₀ i → SupAt T R i
variable {T R κ v₀ i}
end GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls


