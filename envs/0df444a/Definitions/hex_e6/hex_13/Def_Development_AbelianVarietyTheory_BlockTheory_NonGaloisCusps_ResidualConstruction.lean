-- Prove2me | Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:06:19.717404+00:00
-- url     : https://prove2.me/theorems/e613784a-fcc6-4ff6-b209-c9da37051109
-- title:
--   Residual Construction
-- statement:
--   Definitions and structural lemmas for Residual Construction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ResidualConstruction.lean

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField Polynomial
section Base
variable {Γ : Type} [Group Γ] {X : Type} {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] {n r t : ℕ}
abbrev mat {B : Type} [CommRing B] {k : ℕ} (σ : Γ →* GL (Fin k) B) (g : Γ) : Matrix (Fin k) (Fin k) B :=
  ((σ g : GL (Fin k) B) : Matrix (Fin k) (Fin k) B)
abbrev toFr (A : Type) [CommRing A] : A →+* FractionRing A := algebraMap A (FractionRing A)
def overK {k : ℕ} (σ : Γ →* GL (Fin k) A) : Representation (FractionRing A) Γ (Fin k → FractionRing A) :=
  matRep (mapM (toFr A) ((Units.coeHom _).comp σ))
def InRing (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A))
    (a : X → Matrix (Fin n) (Fin n) A) : Prop :=
  ∃ (m : ℕ) (f : Fin m → X → A) (h : Fin m → Γ), (∀ k, f k ∈ T) ∧
    a = ∑ k, fun x => f k x • mat (rep x) (h k)
def InMatrixCongruenceModule (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A)) (π : X)
    (e s : X → Matrix (Fin n) (Fin n) A) : Prop :=
  ∃ (m : ℕ) (j : Fin m → X → A) (a : Fin m → X → Matrix (Fin n) (Fin n) A),
    (∀ k, j k ∈ T ∧ j k π = 0 ∧ InRing T rep (a k)) ∧
    s = ∑ k, fun x => j k x • (e x * a k x * e x)
def CharPolyIn (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A)) : Prop :=
  ∀ (h : Γ) (d : ℕ), (fun x => (mat (rep x) h).charpolyRev.coeff d) ∈ T
def ResidualSame (rep : X → (Γ →* GL (Fin n) A)) : Prop :=
  ∀ (x y : X) (h : Γ), ((mat (rep x) h).map (IsLocalRing.residue A)).charpoly =
    ((mat (rep y) h).map (IsLocalRing.residue A)).charpoly
def IsDecomp (σ : Γ →* GL (Fin n) A) (ρ : Γ →* GL (Fin r) A) (χ : ℕ → (Γ →* Aˣ))
    (e : (Fin n → FractionRing A) ≃ₗ[FractionRing A] ((Fin r → FractionRing A) × (Fin t → FractionRing A))) :
    Prop :=
  ∀ g u, e (overK σ g u) =
    (overK ρ g (e u).1, fun c : Fin t => toFr A ((χ ((c : ℕ) + 1) g : Aˣ) : A) * (e u).2 c)
def HidaSetting (t : ℕ) (T : Subalgebra A (X → A)) (Z : Finset X) (rep : X → (Γ →* GL (Fin n) A))
    (ρ : X → (Γ →* GL (Fin r) A)) (χ : ℕ → (Γ →* Aˣ)) : Prop :=
  IsLocalRing T ∧ (∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → A) x ≠ (f : X → A) y) ∧
  (∀ x, IsSS (overK (rep x))) ∧
  CharPolyIn T rep ∧
  (∀ x, AbsIrrDistinct (overK (rep x))) ∧ ResidualSame rep ∧
  (∀ x ∈ Z, ∃ e, IsDecomp (t := t) (rep x) (ρ x) χ e) ∧
  (∀ x ∈ Z, AbsIrrSub (mapRep (IsLocalRing.residue A) (ρ x)) ⊤)
def blockPol (e M : Matrix (Fin n) (Fin n) A) : A[X] :=
  Matrix.det ((Polynomial.X : A[X]) • e.map (C (R := A)) - M.map (C (R := A)) + 1 - e.map (C (R := A)))
def IsChoice (t : ℕ) (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A))
    (ρ : X → (Γ →* GL (Fin r) A)) (χ : ℕ → (Γ →* Aˣ)) (π : X) (g0 : Γ) (L : ℕ)
    (eB e1 X0 : X → Matrix (Fin n) (Fin n) A) : Prop :=
  (InRing T rep eB ∧ InRing T rep e1 ∧ eB * eB = eB ∧ e1 * e1 = e1 ∧ eB * e1 = 0 ∧ e1 * eB = 0) ∧
  (∃ e, IsDecomp (t := t) (rep π) (ρ π) χ e ∧
    (∀ u, e (((eB π).map (toFr A)).mulVec u) = (0, (e u).2)) ∧
    ∃ ε : Matrix (Fin r) (Fin r) (FractionRing A), ε.rank = 1 ∧
      ∀ u, e (((e1 π).map (toFr A)).mulVec u) = (ε.mulVec (e u).1, 0)) ∧
  (∃ (ϖ : A) (s : X → Matrix (Fin n) (Fin n) A), Irreducible ϖ ∧ InMatrixCongruenceModule T rep π eB s ∧
    X0 = fun x => eB x * mat (rep x) g0 * eB x + ϖ ^ L • s x) ∧
  ∀ x, (((blockPol (eB x) (X0 x)).map (toFr A)).rootSet (AlgebraicClosure (FractionRing A))).ncard = t
def RootsIn (t : ℕ) (B : Type) [CommRing B] [Algebra A B] (eB X0 : X → Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ x, ∃ α : Fin t → FractionRing B,
    (blockPol (eB x) (X0 x)).map ((toFr B).comp (algebraMap A B)) = ∏ c, (Polynomial.X - C (α c))
end Base
section Record
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)
def IsInertiaCyclotomicGeneratorElement (g0 : GE N) : Prop :=
  (∃ w ∈ placesOver H.E (N.l i), g0 ∈ Ine (F := H.E) (N.plOm.1 w)) ∧
  ∃ u : ℤ_[N.l i]ˣ, ((cycZ (F := H.E) (Ω := N.Om) (N.l i) g0 : ℤ_[N.l i]ˣ) : ℤ_[N.l i]) =
    1 + (N.l i : ℤ_[N.l i]) ^ N.s0 i * (u : ℤ_[N.l i])
def IsEnlargement (rep : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
    (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i)))
    (A : Type) [CommRing A] [Algebra A (N.O i)] (TA : Subalgebra A (N.X i → A))
    (repA : N.X i → (GE N →* GL (Fin R.nV) A)) (ρA : N.X i → (GE N →* GL (Fin R.r) A))
    (χA : ℕ → (GE N →* Aˣ)) : Prop :=
  Function.Injective (algebraMap A (N.O i)) ∧
  Subalgebra.toSubmodule (N.T i) =
    Submodule.span (N.O i) ((fun f : N.X i → A => fun x => algebraMap A (N.O i) (f x)) '' (TA : Set _)) ∧
  (∀ x, rep x = mapRep (algebraMap A (N.O i)) (repA x)) ∧
  (∀ x ∈ N.Z i, ρ x = mapRep (algebraMap A (N.O i)) (ρA x)) ∧
  ∀ c, 1 ≤ c → c ≤ R.t → ∀ g, ((N.chi i c g : (N.O i)ˣ) : N.O i) = algebraMap A (N.O i) ((χA c g : Aˣ) : A)
def RepCont (rep : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) : Prop :=
  ∀ x, Continuous fun g => mat (rep x) g
def ConsExist : Prop :=
  ∀ (rep : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i)))
    (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℤ_[N.l i] A]
    [Module.Finite ℤ_[N.l i] A] [Algebra A (N.O i)] [IsScalarTower ℤ_[N.l i] A (N.O i)]
    (TA : Subalgebra A (N.X i → A)) (repA : N.X i → (GE N →* GL (Fin R.nV) A))
    (ρA : N.X i → (GE N →* GL (Fin R.r) A)) (χA : ℕ → (GE N →* Aˣ)),
    RepCont N i rep → IsEnlargement N i rep ρ A TA repA ρA χA → HidaSetting R.t TA (N.Z i) repA ρA χA →
    (∀ π ∈ N.Z i, ∀ g0, IsInertiaCyclotomicGeneratorElement N i g0 → ∀ L : ℕ,
      ∃ eB e1 X0, IsChoice R.t TA repA ρA χA π g0 L eB e1 X0) ∧
    (∀ (g0 : N.X i → GE N) (L : N.X i → ℕ)
        (eB e1 X0 : N.X i → N.X i → Matrix (Fin R.nV) (Fin R.nV) A),
      (∀ π ∈ N.Z i, IsInertiaCyclotomicGeneratorElement N i (g0 π) ∧ IsChoice R.t TA repA ρA χA π (g0 π) (L π) (eB π) (e1 π) (X0 π)) →
      ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B) (_ : Algebra A B),
        Module.Finite A B ∧ Function.Injective (algebraMap A B) ∧
        ∀ π ∈ N.Z i, RootsIn R.t B (eB π) (X0 π)) ∧
    (∀ π ∈ N.Z i, ∀ g0 L eB e1 X0, IsInertiaCyclotomicGeneratorElement N i g0 → IsChoice R.t TA repA ρA χA π g0 L eB e1 X0 →
      RootsIn R.t (N.O i) eB X0 →
      ∃ S : IdempotentChoiceData N i, S.g0 = g0 ∧
        (∀ x, S.eB x = (eB x).map (algebraMap A (N.O i))) ∧
        (∀ x, S.e1 x = (e1 x).map (algebraMap A (N.O i))) ∧
        (∀ x, S.X0 x = (X0 x).map (algebraMap A (N.O i))) ∧
        GoodCongruenceObjects N rep ρ π S)
def TakenAfter (rep : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
    (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A) (_ : Algebra ℤ_[N.l i] A)
    (_ : Module.Finite ℤ_[N.l i] A) (_ : Algebra A (N.O i)) (_ : IsScalarTower ℤ_[N.l i] A (N.O i))
    (TA : Subalgebra A (N.X i → A)) (repA : N.X i → (GE N →* GL (Fin R.nV) A))
    (ρA : N.X i → (GE N →* GL (Fin R.r) A)) (χA : ℕ → (GE N →* Aˣ)),
    IsEnlargement N i rep ρ A TA repA ρA χA ∧ HidaSetting R.t TA (N.Z i) repA ρA χA ∧
    ∀ π ∈ N.Z i, ∃ g0 L eB e1 X0, IsInertiaCyclotomicGeneratorElement N i g0 ∧ IsChoice R.t TA repA ρA χA π g0 L eB e1 X0 ∧
      RootsIn R.t (N.O i) eB X0
end Record
example {A : Type} [CommRing A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : blockPol 1 M = M.charpoly := by
  unfold blockPol Matrix.charpoly Matrix.charmatrix
  congr 1
  ext a b
  by_cases h : a = b <;> simp [h, Matrix.one_apply]
def ConsExist_at (D : D7) : Prop := ∀ i : D.nd.Loc, ConsExist D.nd i
def ConsExistF {eps : ℝ} (Fm : FamP eps) : Prop := ∀ (x : ℝ) (k : Fm.Ix x), ConsExist_at (Fm.D x k)
def ConsExistClosed (𝒞 : FamClass) : Prop := Closed 𝒞 (fun Fm _ => ConsExistF Fm)
end GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
end


