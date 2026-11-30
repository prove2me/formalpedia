-- Prove2me | Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:16:28.645359+00:00
-- url     : https://prove2.me/theorems/67bcdf42-935d-4aa8-b6c8-f45db3a76a87
-- title:
--   Res Bound
-- statement:
--   Definitions and structural lemmas for Res Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ResBound.lean

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineExtensions
import Definitions.hex_35.hex_c4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_InvariantsVanishing
import Definitions.hex_6d.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_AdmissibleCharacterHyp
import Definitions.hex_69.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_AdmissibleCharUnramified
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
namespace GlobalTheory.TopSteps
open scoped LaurentSeries PowerSeries TensorProduct
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1 H2)
def Repr {k G : Type} [Field k] [Group G] {l n : ℕ} {R : RingPG k l} (F : DFun R n G) (A : Ob k G)
    (z : G → Fin A.m → k) (b g : ZMod n → Vc k A.m) : Prop :=
  ∃ (E : Ob k G) (a : (Fin A.m → k) →ₗ[k] (Fin E.m → k)) (p : (Fin E.m → k) →ₗ[k] (Fin 1 → k)) (e : Fin E.m → k)
    (ε : ZMod n → Vc k E.m), F.Obj E ∧ IsHom A E a ∧ IsHom E (chr 1) p ∧ Function.Injective a ∧
    Function.Exact a p ∧ p e = (fun _ => 1) ∧ (∀ σ, E.ρ σ e = e + a (z σ)) ∧
    ∀ i, F.map E (chr 1) p i (ε i) = F.unit i ∧
      F.map A E a i (b i) = (F.D E).φ i (ε (i - 1)) - ε i ∧ F.map A E a i (g i) = (F.D E).γ i (ε i) - ε i
def KerIs {O M N : Type} [CommRing O] [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] (lam : O)
    (q : M →ₗ[O] N) : Prop := ∀ x, q x = 0 ↔ ∃ y, x = lam • y
def IndepMod {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] (lam : O) {s : ℕ} (c : Fin s → M) : Prop :=
  ∀ x : Fin s → O, ∑ a, x a • c a = 0 → ∀ a, lam ∣ x a
variable {l : ℕ} [Fact l.Prime]
structure TopSit (P : LocPrime l) where
  K : FinExt l
  LL : FinExt l
  n : ℕ
  r : ℕ
  [nz : NeZero n]
  emb : ZMod n → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1)
  D : TopData n r
  Γ : GalData ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)
  hyp : GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleTwistedCharClasses.Hyp P K LL emb D Γ
attribute [instance] TopSit.nz
namespace TopSit
variable {P : LocPrime l} (S : TopSit P)
abbrev O : Type := ↥(OL S.LL)
abbrev G : Type := ↥(GK S.K)
abbrev admitted {M : Type} [AddCommGroup M] [Module S.O M] (π : Representation S.O S.G M) : Prop :=
  Admissible (P.PD S.K) S.emb S.Γ S.D.t S.D.Ut π
abbrev cls {M : Type} [AddCommGroup M] [Module S.O M] (W : Representation S.O S.G M) (X : Type) [AddCommGroup X]
    [Module S.O X] : Set (H1 (twCoef W S.Γ.χ₁ X) ⊤) := adm (P.PD S.K) S.emb S.Γ S.D.t S.D.Ut W X
def IsRes (k : Type) [Field k] [Algebra S.O k] : Prop :=
  Function.Surjective (algebraMap S.O k) ∧ ∀ x, algebraMap S.O k x = 0 ↔ S.Γ.lam ∣ x
def Real : Prop :=
  ∀ (k : Type) [Field k] [Algebra S.O k] [CharP k l], S.IsRes k →
    ∃ (R : RingPG k l) (ι : k⸨X⸩ →ₐ[k] k⸨X⸩), GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters.IsCyclotomic R ι ∧
    ∃ (F : DFun R S.n S.G) (M : ModTh F S.D), (∀ σ, (M.ω σ : k) = algebraMap S.O k (S.Γ.ε σ)) ∧
      (∃ q : ↥S.Γ.T₀.L.T →ₗ[S.O] (Fin M.T.m → k), Function.Surjective q ∧
        KerIs S.Γ.lam q ∧ ∀ σ x, q (twistRep S.Γ.W₀ S.Γ.χ₁⁻¹ σ x) = M.T.ρ σ (q x)) ∧
      ∀ (A : Ob k S.G) (N : Type) [AddCommGroup N] [Module S.O N] (π : Representation S.O S.G N)
        (e : N ≃ₗ[S.O] (Fin A.m → k)), S.admitted π → (∀ σ x, e (twistRep π S.Γ.χ₁⁻¹ σ x) = A.ρ σ (e x)) →
        ∃ L, M.Model A L
def Closed : Prop :=
  ∀ (M M' : Type) [AddCommGroup M] [Module S.O M] [AddCommGroup M'] [Module S.O M']
    (π : Representation S.O S.G M) (π' : Representation S.O S.G M'),
    (∀ f : M →ₗ[S.O] M', (∀ σ x, f (π σ x) = π' σ (f x)) →
      (Function.Injective f → S.admitted π' → S.admitted π) ∧ (Function.Surjective f → S.admitted π → S.admitted π')) ∧
    (S.admitted π → S.admitted π' → S.admitted (π.prod π'))
def CoefAdm {M : Type} [AddCommGroup M] [Module S.O M] (W : Representation S.O S.G M) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module S.O X] [Finite X], S.admitted (coefRep W X)
def StdAdm : Prop := S.CoefAdm S.Γ.W₀ ∧ ∀ c : ℕ, 1 ≤ c → c ≤ S.D.t → S.CoefAdm (S.Γ.Wchi c)
def Lem0 {M : Type} [AddCommGroup M] [Module S.O M] (W : Representation S.O S.G M) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module S.O X] [Finite X],
    (∃ A : Submodule S.O (H1 (twCoef W S.Γ.χ₁ X) ⊤), S.cls W X = A) ∧
    (∀ (a : ℕ) (ha : ∀ x : X, S.Γ.lam ^ a • x = 0), 1 ≤ a →
      S.cls W X = admAt (P.PD S.K) S.emb S.Γ S.D.t S.D.Ut W X a ha) ∧
    ∀ (X' : Type) [AddCommGroup X'] [Module S.O X'] [Finite X'] (f : X →ₗ[S.O] X') (c : H1 (twCoef W S.Γ.χ₁ X) ⊤),
      (c ∈ S.cls W X → coefH1 W S.Γ.χ₁ f c ∈ S.cls W X') ∧
      (Function.Injective f → coefH1 W S.Γ.χ₁ f c ∈ S.cls W X' → c ∈ S.cls W X)
def ResBound {M : Type} [AddCommGroup M] [Module S.O M] (W : Representation S.O S.G M) (s₀ : ℕ) : Prop :=
  ∀ (s : ℕ) (c : Fin s → H1 (twCoef W S.Γ.χ₁ (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resK S.Γ)) ⊤),
    (∀ a, c a ∈ S.cls W (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resK S.Γ)) →
    IndepMod S.Γ.lam c → s ≤ s₀
def Vanish : Prop :=
  (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resRep S.Γ).invariants = ⊥ ∧ Subsingleton (H2 (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resRep S.Γ) ⊤)
def FreeH : Prop :=
  (Module.Free S.O (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.HH S.Γ) ∧ Module.Finite S.O (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.HH S.Γ) ∧
    Module.finrank S.O (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.HH S.Γ) = S.r * S.n) ∧
  ∀ (X : Type) [AddCommGroup X] [Module S.O X] [Finite X], TensIso S.Γ.T₀.L S.Γ.χ₁ X
def FSummand : Prop :=
  (∃ C : Submodule S.O (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.HH S.Γ), IsCompl (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.Hf (P.PD S.K) S.Γ) C) ∧
    Module.finrank S.O ↥(GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.Hf (P.PD S.K) S.Γ) = S.D.dsum
def FinAdm : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module S.O X] [Finite X],
    (finiteSelmer (P.PD S.K) S.Γ.T₀.L S.Γ.χ₁ X : Set _) ⊆ S.cls S.Γ.W₀ X
def UnrAdm : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module S.O X] [Finite X],
    GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified.homModInertia S.Γ X (IK S.K) ⊆ S.cls (S.Γ.Wchi 1) X
def CrysCalc : Prop :=
  (∀ (T T' T'' : LocLat S.G ℚ_[l] ↥S.LL.1 S.O) (U U' : ZMod S.n → Multiset ℤ) (e : T''.V ≃ₗ[↥S.LL.1] (T.V × T'.V)),
    (∀ σ x, e (T''.ρ σ x) = (T.ρ σ (e x).1, T'.ρ σ (e x).2)) → CrysWith (P.PD S.K) S.emb T.ρ U →
    CrysWith (P.PD S.K) S.emb T'.ρ U' → CrysWith (P.PD S.K) S.emb T''.ρ (fun i => U i + U' i)) ∧
  (∀ (T : LocLat S.G ℚ_[l] ↥S.LL.1 S.O) (U : ZMod S.n → Multiset ℤ) (θ : S.G →* S.Oˣ) (a : ZMod S.n → ℤ),
    CrysWith (P.PD S.K) S.emb T.ρ U → IsCrysChar (P.PD S.K) S.emb θ a →
    CrysWith (P.PD S.K) S.emb (twistRep T.ρ (chiLL ↥S.LL.1 θ)) (fun i => (U i).map (· + a i)) ∧
    IsCrysChar (P.PD S.K) S.emb θ⁻¹ (fun i => -a i)) ∧
  IsCrysChar (P.PD S.K) S.emb S.Γ.ε (fun _ => -1) ∧
  ∀ μ : S.G →* S.Oˣ, (Continuous fun σ => algebraMap S.O ↥S.LL.1 (μ σ)) → (∀ σ ∈ IK S.K, μ σ = 1) →
    IsCrysChar (P.PD S.K) S.emb μ (fun _ => 0)
end TopSit
end GlobalTheory.TopSteps


