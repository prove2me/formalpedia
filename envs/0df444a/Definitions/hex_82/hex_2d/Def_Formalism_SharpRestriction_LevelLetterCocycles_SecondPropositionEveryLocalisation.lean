-- Prove2me | Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T17:54:12.398571+00:00
-- url     : https://prove2.me/theorems/822d50bd-26fd-5758-8654-1d2740b12b09
-- title:
--   Second Proposition Every Localisation
-- statement:
--   Definitions and structural lemmas for Second Proposition Every Localisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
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
attribute [local simp] Formalism.NG.epsMap_apply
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
open Formalism.BasicNotions
namespace Formalism.MainNotions.LargeLevelLemmas
namespace Br
open Formalism.NG Matrix Module Kronecker
section Lin
variable {R K : Type*} [CommRing K] {g n d : Type*} [Fintype g] [DecidableEq g] [Fintype n]
  [DecidableEq n] [Fintype d] [DecidableEq d]
end Lin
section Hom
variable {O : Type*} [CommRing O] [IsDomain O] {A : Type*} [Ring A] [Algebra O A]
  {n δ : Type*} [Fintype n] [DecidableEq n] [Fintype δ] [DecidableEq δ]
theorem mat_uniq (pr : (n → FractionRing O) →ₗ[FractionRing O] (δ → FractionRing O))
    (hpr : Function.Surjective pr) (B B' : Matrix δ δ O)
    (h : ∀ u, (B.map (algebraMap O (FractionRing O))) *ᵥ pr u =
      (B'.map (algebraMap O (FractionRing O))) *ᵥ pr u) : B = B' := by
  ext i j
  obtain ⟨u, hu⟩ := hpr (Pi.single j 1)
  have h1 := congrFun (h u) i
  rw [hu] at h1
  have h2 : algebraMap O (FractionRing O) (B i j) = algebraMap O (FractionRing O) (B' i j) := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
  exact IsFractionRing.injective O (FractionRing O) h2
def mkHom (ev : A →ₐ[O] Matrix n n (FractionRing O))
    (pr : (n → FractionRing O) →ₗ[FractionRing O] (δ → FractionRing O))
    (hpr : Function.Surjective pr) (F : A → Matrix δ δ O)
    (h : ∀ a u, pr (ev a *ᵥ u) = ((F a).map (algebraMap O (FractionRing O))) *ᵥ pr u) :
    A →ₐ[O] Matrix δ δ O where
  toFun := F
  map_one' := mat_uniq pr hpr _ _ fun u => by
    rw [← h, map_one, Matrix.one_mulVec, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.one_mulVec]
  map_mul' a b := mat_uniq pr hpr _ _ fun u => by
    rw [← h, map_mul, ← Matrix.mulVec_mulVec, h, h, Matrix.mulVec_mulVec, Matrix.map_mul]
  map_zero' := mat_uniq pr hpr _ _ fun u => by
    rw [← h, map_zero, Matrix.zero_mulVec, map_zero, Matrix.map_zero _ (map_zero _),
      Matrix.zero_mulVec]
  map_add' a b := mat_uniq pr hpr _ _ fun u => by
    rw [← h, map_add, Matrix.add_mulVec, map_add, h, h,
      Matrix.map_add _ (map_add _), Matrix.add_mulVec]
  commutes' c := mat_uniq pr hpr _ _ fun u => by
    rw [← h, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.map_smul_of_tower]
    ext a
    simp [Matrix.mulVec, dotProduct, Matrix.algebraMap_matrix_apply, Algebra.smul_def, apply_ite,
      ite_mul]
@[simp] theorem mkHom_apply (ev : A →ₐ[O] Matrix n n (FractionRing O))
    (pr : (n → FractionRing O) →ₗ[FractionRing O] (δ → FractionRing O))
    (hpr : Function.Surjective pr) (F : A → Matrix δ δ O)
    (h : ∀ a u, pr (ev a *ᵥ u) = ((F a).map (algebraMap O (FractionRing O))) *ᵥ pr u) (a : A) :
    mkHom ev pr hpr F h a = F a := rfl
end Hom
section Ker
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type*} [Ring A]
  [Algebra O A] {δ : Type*} [Fintype δ] {Q : Type*} [AddCommGroup Q] [Module O Q]
end Ker
def dW (r t : ℕ) : Option (Fin t) → Type
  | none => Fin r
  | some _ => Unit
instance (r t : ℕ) : ∀ w, Fintype (dW r t w)
  | none => inferInstanceAs (Fintype (Fin r))
  | some _ => inferInstanceAs (Fintype Unit)
instance (r t : ℕ) : ∀ w, DecidableEq (dW r t w)
  | none => inferInstanceAs (DecidableEq (Fin r))
  | some _ => inferInstanceAs (DecidableEq Unit)
section Core
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {X' : Type} {n : Type} [Fintype n] [DecidableEq n] {r t : ℕ}
  (A : Subalgebra O (X' → Matrix n n O)) (π' : X')
def evK : A →ₐ[O] Matrix n n (FractionRing O) :=
  ((Algebra.ofId O (FractionRing O)).mapMatrix).comp
    ((Pi.evalAlgHom O (fun _ : X' => Matrix n n O) π').comp A.val)
theorem evK_apply (a : A) :
    evK A π' a = ((a : X' → Matrix n n O) π').map (algebraMap O (FractionRing O)) := rfl
variable (e : (n → FractionRing O) ≃ₗ[FractionRing O]
    ((Fin r → FractionRing O) × (Fin t → FractionRing O)))
  (ψρ : A → Matrix (Fin r) (Fin r) O) (ψχ : Fin t → A → O)
  (hint : ∀ (a : A) u, e (((a : X' → Matrix n n O) π').map (algebraMap O (FractionRing O)) *ᵥ u) =
    ((ψρ a).map (algebraMap O (FractionRing O)) *ᵥ (e u).1,
      fun c => algebraMap O (FractionRing O) (ψχ c a) * (e u).2 c))
def homρ : A →ₐ[O] Matrix (Fin r) (Fin r) O :=
  mkHom (evK A π') ((LinearMap.fst _ _ _).comp e.toLinearMap)
    (fun w => ⟨e.symm (w, 0), by simp⟩) ψρ
    (fun a u => by
      show (e (evK A π' a *ᵥ u)).1 = _
      rw [evK_apply, hint]
      rfl)
def homχ (c : Fin t) : A →ₐ[O] Matrix Unit Unit O :=
  mkHom (evK A π')
    ((LinearMap.pi fun _ : Unit => LinearMap.proj c).comp
      ((LinearMap.snd _ _ _).comp e.toLinearMap))
    (fun w => ⟨e.symm (0, fun _ => w ()), by funext x; simp⟩)
    (fun a => Matrix.of fun _ _ => ψχ c a)
    (fun a u => by
      funext x
      show (e (evK A π' a *ᵥ u)).2 c = _
      rw [evK_apply, hint]
      simp [Matrix.mulVec, dotProduct])
def homW : ∀ w, A →ₐ[O] Matrix (dW r t w) (dW r t w) O
  | none => homρ A π' e ψρ ψχ hint
  | some c => homχ A π' e ψρ ψχ hint c
include hint
end Core
section Kap
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (δ : Type*) [Fintype δ]
  [DecidableEq δ]
theorem pi_one_eq :
    Submodule.pi Set.univ (fun _ : δ => (1 : Submodule O (FractionRing O))) =
      LinearMap.range (LinearMap.compLeft (Algebra.linearMap O (FractionRing O)) δ) := by
  ext v
  simp only [Submodule.mem_pi, Set.mem_univ, true_implies, forall_const, Submodule.mem_one,
    LinearMap.mem_range]
  constructor
  · intro h
    choose w hw using h
    exact ⟨w, funext fun b => hw b⟩
  · rintro ⟨w, rfl⟩ b
    exact ⟨w b, rfl⟩
def kap : (δ → KO O) ≃ₗ[O] ((δ → FractionRing O) ⧸
    LinearMap.range (LinearMap.compLeft (Algebra.linearMap O (FractionRing O)) δ)) :=
  (Submodule.quotientPi (fun _ : δ => (1 : Submodule O (FractionRing O)))).symm.trans
    (Submodule.quotEquivOfEq _ _ (pi_one_eq O δ))
end Kap
section Abs
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {X X' : Type} {n : Type} [Fintype n] [DecidableEq n] {r t : ℕ}
  (A : Subalgebra O (X' → Matrix n n O)) (π' : X')
  (e : (n → FractionRing O) ≃ₗ[FractionRing O]
    ((Fin r → FractionRing O) × (Fin t → FractionRing O)))
  (ψρ : A → Matrix (Fin r) (Fin r) O) (ψχ : Fin t → A → O)
  (hint : ∀ (a : A) u, e (((a : X' → Matrix n n O) π').map (algebraMap O (FractionRing O)) *ᵥ u) =
    ((ψρ a).map (algebraMap O (FractionRing O)) *ᵥ (e u).1,
      fun c => algebraMap O (FractionRing O) (ψχ c a) * (e u).2 c))
include hint
end Abs
section Conc
open Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
theorem inSpan_of_fintype {X' : Type} (T' : Subalgebra (N.O i) (X' → N.O i))
    (rep : X' → (GE N →* MatN N i)) {ι : Type} [Fintype ι] (f : ι → X' → N.O i) (γ : ι → GE N)
    (hf : ∀ k, f k ∈ T') : InSpan N i T' rep (∑ k, fun x' => f k x' • rep x' (γ k)) := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => f (e.symm k), fun k => γ (e.symm k), fun k => hf _, ?_⟩
  first
  | exact (Equiv.sum_comp e.symm (fun k => fun x' => f k x' • rep x' (γ k))).symm
  | exact Equiv.sum_comp e.symm (fun k => fun x' => f k x' • rep x' (γ k))
def spanAlg {X' : Type} (T' : Subalgebra (N.O i) (X' → N.O i)) (rep : X' → (GE N →* MatN N i)) :
    Subalgebra (N.O i) (X' → MatN N i) where
  carrier := {a | InSpan N i T' rep a}
  mul_mem' := by
    rintro _ _ ⟨m, f, γ, hf, rfl⟩ ⟨m', f', γ', hf', rfl⟩
    have h := inSpan_of_fintype N T' rep (ι := Fin m × Fin m') (fun k => f k.1 * f' k.2)
      (fun k => γ k.1 * γ' k.2) (fun k => T'.mul_mem (hf _) (hf' _))
    have he : (∑ k, fun x' => f k x' • rep x' (γ k)) * (∑ k, fun x' => f' k x' • rep x' (γ' k)) =
        ∑ k : Fin m × Fin m', fun x' => (f k.1 * f' k.2) x' • rep x' (γ k.1 * γ' k.2) := by
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      funext x'
      simp only [Pi.mul_apply, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm]
    show InSpan N i T' rep _
    rw [he]
    exact h
  add_mem' := by
    rintro _ _ ⟨m, f, γ, hf, rfl⟩ ⟨m', f', γ', hf', rfl⟩
    have h := inSpan_of_fintype N T' rep (ι := Fin m ⊕ Fin m') (Sum.elim f f') (Sum.elim γ γ')
      (fun k => by cases k <;> simp [hf, hf'])
    show InSpan N i T' rep _
    rw [Fintype.sum_sum_type] at h
    exact h
  algebraMap_mem' c := by
    have h := inSpan_of_fintype N T' rep (ι := Unit) (fun _ => algebraMap (N.O i) (X' → N.O i) c)
      (fun _ => 1) (fun _ => T'.algebraMap_mem c)
    have he : algebraMap (N.O i) (X' → MatN N i) c =
        ∑ _k : Unit, fun x' => algebraMap (N.O i) (X' → N.O i) c x' • rep x' 1 := by
      funext x'
      simp [Algebra.algebraMap_eq_smul_one]
    show InSpan N i T' rep _
    rw [he]
    exact h
variable (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i) (S : IdempotentChoiceData N i)
abbrev algR' : Subalgebra (N.O i) (S.X' → MatN N i) :=
  spanAlg N S.T' (fun x' => rO N i r (S.p x'))
def kapN (i : N.Loc) : (Fin R.r → KO (N.O i)) ≃ₗ[N.O i] KOr N i := kap (N.O i) (Fin R.r)
def kapU (i : N.Loc) : (Unit → KO (N.O i)) →ₗ[N.O i] KmodO (N.O i) :=
  (Submodule.quotEquivOfEq (1 : Submodule (N.O i) (KK N i)) _
    Submodule.one_eq_range).toLinearMap.comp (LinearMap.proj ())
def RelationLemmaGenerators (g : ℕ) : Prop :=
  ∀ Rel : Set (Fin g → S.X' → MatN N i),
    (∀ θ ∈ Rel, ∀ j, InR' N r S (θ j)) → 0 ∈ Rel → (∀ θ ∈ Rel, ∀ θ' ∈ Rel, θ + θ' ∈ Rel) →
    (∀ a, InR' N r S a → ∀ θ ∈ Rel, (fun j => a * θ j) ∈ Rel) →
    (∀ x', S.p x' ∉ N.Z i → ∃ v : Fin g → Fin R.nV → KK N i, v ≠ 0 ∧
      ∀ θ ∈ Rel, ∑ j, ((θ j x').map (toK N i)).mulVec (v j) = 0) →
    Module.length (N.O i) ↥(homRho N S Rel) < ⊤ →
    (∀ c, Module.length (N.O i) ↥(homChi N S Rel c) < ⊤) →
    N.vcc i π ≤ lenUnit (O := N.O i) (N.l i) ↥(homRho N S Rel) +
      ∑ c, lenUnit (O := N.O i) (N.l i) ↥(homChi N S Rel c)
end Conc
end Br
end Formalism.MainNotions.LargeLevelLemmas
namespace Formalism.MainNotions.N.Inst
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
section Count
end Count
section Sep
variable {i : N.Loc}
variable {r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))}
  {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))} {π : N.X i} {S : IdempotentChoiceData N i}
end Sep
section Det
open Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.NG
variable (i : N.Loc) {X' : Type} (T' : Subalgebra (N.O i) (X' → N.O i)) (rep : X' → (GE N →* MatN N i))
def repF (Kf : Type) [CommRing Kf] [Algebra (N.O i) Kf] :
    GE N →* (X' → Matrix (Fin R.nV) (Fin R.nV) Kf) :=
  MonoidHom.pi fun x' => ((algebraMap (N.O i) Kf).mapMatrix.toMonoidHom).comp (rep x')
def spanSub : Submodule (N.O i) (X' → MatN N i) :=
  Submodule.span (N.O i) {F | ∃ f ∈ T', ∃ g : GE N, F = fun x' => f x' • rep x' g}
def spanAlg : Subalgebra (N.O i) (X' → MatN N i) :=
  (spanSub N i T' rep).toSubalgebra
    (Submodule.subset_span ⟨1, Subalgebra.one_mem _, 1, by funext x'; simp⟩)
    (by
      intro x y hx hy
      have h := Submodule.mul_mem_mul hx hy
      rw [spanSub, Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨_, ⟨f, hf, g, rfl⟩, _, ⟨f', hf', g', rfl⟩, rfl⟩
      refine ⟨f * f', Subalgebra.mul_mem _ hf hf', g * g', ?_⟩
      funext x'
      change (f x' • rep x' g) * (f' x' • rep x' g') = (f x' * f' x') • rep x' (g * g')
      rw [smul_mul_smul_comm, map_mul])
def toKfun : (X' → MatN N i) →ₐ[N.O i] (X' → Matrix (Fin R.nV) (Fin R.nV) (KK N i)) :=
  ((Algebra.ofId (N.O i) (KK N i)).mapMatrix).compLeft X'
end Det
section Cor
variable {i : N.Loc} (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
end Cor
section Rings
variable {i : N.Loc} {r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))}
  {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))} {π : N.X i} {S : IdempotentChoiceData N i}
end Rings
end Formalism.MainNotions.N.Inst
namespace Formalism.MainNotions.LargeLevelLemmas
open Formalism.BasicNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
end Formalism.MainNotions.LargeLevelLemmas


