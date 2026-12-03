-- Prove2me | Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
-- name    : Formalism_AdmissibleDesigns_RankReductionIdempotentOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:35:00.174356+00:00
-- url     : https://prove2.me/theorems/eabc8cf8-6dae-539b-9eca-10c5bb168a2f
-- title:
--   Rank Reduction Idempotent One
-- statement:
--   Definitions and structural lemmas for Rank Reduction Idempotent One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_92.hex_8b.Thm_Formalism_NG_IdemLiftAlt_mul_mem_right
import Theorems.hex_48.hex_74.Thm_Formalism_RepresentationBoundsCohomology_JW_SpPhi_single
import Theorems.hex_49.hex_7e.Thm_Formalism_RepresentationBoundsCohomology_SF_rank_one_factor
import Theorems.hex_bd.hex_73.Thm_Formalism_RepresentationBoundsCohomology_SF_surjection_of_rank_one_idempotent
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply


set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
namespace Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
section Ko
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
theorem ko_faithful (c : O) (h : ∀ z : KO O, c • z = 0) : c = 0 := by
  by_contra hc
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  let ι := algebraMap O (FractionRing O)
  have hc' : ι c ≠ 0 := fun h0 => hc (IsFractionRing.injective O (FractionRing O) (h0.trans (map_zero ι).symm))
  have hϖ' : ι ϖ ≠ 0 := fun h0 => hϖ0 (IsFractionRing.injective O (FractionRing O) (h0.trans (map_zero ι).symm))
  have h1 := h (Submodule.Quotient.mk ((ι c * ι ϖ)⁻¹))
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ hc', one_mul] at h1
  obtain ⟨o, ho⟩ := Submodule.mem_one.1 h1
  apply hϖ.not_isUnit
  refine isUnit_iff_exists_inv.2 ⟨o, IsFractionRing.injective O (FractionRing O) ?_⟩
  rw [map_mul, map_one]
  change ι ϖ * ι o = 1
  rw [ho, mul_inv_cancel₀ hϖ']
end Ko
section Blocks
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {n : Type} [Fintype n] [DecidableEq n]
theorem mat_eq_of_act (ρ : A →ₐ[O] Matrix n n O) (x : A) (y : O)
    (h : ∀ m : LatQ O n ρ.toRingHom, x • m = y • m) : ρ x = y • (1 : Matrix n n O) := by
  ext i j
  apply sub_eq_zero.1
  apply ko_faithful O
  intro z
  have h1 := congrFun (h (Pi.single j z : n → KO O)) i
  change ∑ j', ρ x i j' • (Pi.single j z : n → KO O) j' = y • (Pi.single j z : n → KO O) i at h1
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)] at h1
  have h2 : ρ x i j • z = y • (Pi.single j z : n → KO O) i := by
    have h3 := h1
    rwa [Pi.single_eq_same] at h3
  rw [sub_smul, h2, Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]
end Blocks
section ZlStr
variable {ℓ : ℕ} [Fact ℓ.Prime]
abbrev zlMod (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O] (M : Type) [AddCommGroup M] [Module O M] : Module ℤ_[ℓ] M :=
  Module.compHom M (algebraMap ℤ_[ℓ] O)
theorem zlTower (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O] (M : Type) [AddCommGroup M] [Module O M] :
    @IsScalarTower ℤ_[ℓ] O M _ _ (zlMod O M).toSMul :=
  @IsScalarTower.mk ℤ_[ℓ] O M _ _ (zlMod O M).toSMul fun a b m => by
    show (a • b) • m = algebraMap ℤ_[ℓ] O a • (b • m)
    rw [Algebra.smul_def, mul_smul]
end ZlStr
section Lat
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {n : Type} [Fintype n] [DecidableEq n]
instance {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O] (ρ : A →ₐ[O] Matrix n n O) :
    Module ℤ_[ℓ] (LatM O O n ρ.toRingHom) := zlMod O _
instance {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O] (ρ : A →ₐ[O] Matrix n n O) :
    IsScalarTower ℤ_[ℓ] O (LatM O O n ρ.toRingHom) := zlTower O _
def vOne (ρ : A →ₐ[O] Matrix n n O) (e₁ : A) (h : SurjectionRankOneIdempotent O A n ρ.toRingHom e₁) : LatM O O n ρ.toRingHom := h.choose
end Lat
def LeftId (O : Type) [CommRing O] {A : Type} [Ring A] [Algebra O A] (x : A) : Type :=
  ↥(Submodule.span A ({x} : Set A))
section LeftId
variable (O : Type) [CommRing O] {A : Type} [Ring A] [Algebra O A] (x : A)
instance : AddCommGroup (LeftId O x) := inferInstanceAs (AddCommGroup ↥(Submodule.span A ({x} : Set A)))
instance : Module A (LeftId O x) := inferInstanceAs (Module A ↥(Submodule.span A ({x} : Set A)))
instance : Module O (LeftId O x) := inferInstanceAs (Module O ↥(Submodule.span A ({x} : Set A)))
def lv (p : LeftId O x) : A := @Subtype.val A (· ∈ Submodule.span A ({x} : Set A)) p
def lmk (a : A) (h : a ∈ Submodule.span A ({x} : Set A)) : LeftId O x := ⟨a, h⟩
theorem lv_smul (c : O) (p : LeftId O x) : lv O x (c • p) = c • lv O x p := rfl
theorem lv_mem (p : LeftId O x) : lv O x p ∈ Submodule.span A ({x} : Set A) := p.2
instance : SMulCommClass A O (LeftId O x) :=
  ⟨fun a c p => Subtype.ext (by
    show a * (c • lv O x p) = c • (a * lv O x p)
    exact mul_smul_comm c a _)⟩
instance {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O] : Module ℤ_[ℓ] (LeftId O x) := zlMod O _
instance {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O] : IsScalarTower ℤ_[ℓ] O (LeftId O x) := zlTower O _
def incl : LeftId O x →ₗ[A] A := (Submodule.span A ({x} : Set A)).subtype
theorem incl_apply (p : LeftId O x) : incl O x p = lv O x p := rfl
theorem incl_mul (p : LeftId O x) : ∃ c : A, incl O x p = c * x := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (lv_mem O x p)
  exact ⟨c, by rw [incl_apply, ← hc, smul_eq_mul]⟩
end LeftId
section Pe
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {n : Type} [Fintype n] [DecidableEq n]
def eveM (ρ : A →ₐ[O] Matrix n n O) (e₁ : A) (v₁ : LatM O O n ρ.toRingHom) :
    LeftId O e₁ →ₗ[O] LatM O O n ρ.toRingHom where
  toFun p := incl O e₁ p • v₁
  map_add' p q := by rw [map_add, add_smul]
  map_smul' c p := by
    rw [RingHom.id_apply, incl_apply, incl_apply, lv_smul]
    funext i
    show ∑ j, ρ (c • lv O e₁ p) i j * (v₁ j : O) = c * ∑ j, ρ (lv O e₁ p) i j * (v₁ j : O)
    rw [map_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
end Pe
section PE
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {m : Type} [Fintype m] [DecidableEq m]
theorem trace_mem (ρ₁ : A →ₐ[O] Matrix m m O) (E : A) (δO : O) (hE : ρ₁ E = δO • (1 : Matrix m m O))
    (p : LeftId O E) : (ρ₁ (incl O E p)).trace ∈ Ideal.span ({δO} : Set O) := by
  obtain ⟨c, hc⟩ := incl_mul O E p
  rw [hc, map_mul, hE, Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self δO)
def evEM (ρ₁ : A →ₐ[O] Matrix m m O) (E : A) (δO : O) (hE : ρ₁ E = δO • (1 : Matrix m m O)) :
    LeftId O E →ₗ[O] ↥(Ideal.span ({δO} : Set O)) where
  toFun p := ⟨(ρ₁ (incl O E p)).trace, trace_mem ρ₁ E δO hE p⟩
  map_add' p q := Subtype.ext (by
    show (ρ₁ (incl O E (p + q))).trace = (ρ₁ (incl O E p)).trace + (ρ₁ (incl O E q)).trace
    rw [map_add, map_add, Matrix.trace_add])
  map_smul' c p := Subtype.ext (by
    show (ρ₁ (lv O E (c • p))).trace = c * (ρ₁ (lv O E p)).trace
    rw [lv_smul, map_smul, Matrix.trace_smul, smul_eq_mul])
end PE
section T12
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {n : Type} [Fintype n] [DecidableEq n] {T' G : Type} [CommRing T'] [Algebra T' A] [Group G]
def rhoTwo (ρ : A →ₐ[O] Matrix n n O) (r : G →* A) (χ : G →* T'ˣ) (ε : G →* Oˣ) : Representation O G (n → O) where
  toFun g := Matrix.mulVecLin (((ε g : Oˣ) : O) • (ρ (uElt r χ g⁻¹)).transpose)
  map_one' := by
    rw [inv_one, uElt_one, map_one ρ, Matrix.transpose_one, map_one ε, Units.val_one, one_smul]
    exact Matrix.mulVecLin_one
  map_mul' g h := by
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, mul_inv_rev, uElt_mul, map_mul ρ, Matrix.transpose_mul,
      map_mul ε, Units.val_mul, smul_mul_smul_comm]
def gamM (ρ : A →ₐ[O] Matrix n n O) : (n → O) →ₗ[O] LatQ O n ρ.toRingHom →ₗ[O] KO O :=
  LinearMap.mk₂ O (fun (t : n → O) (m : LatQ O n ρ.toRingHom) => ∑ a, t a • (m a : KO O))
    (fun t t' m => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib])
    (fun c t m => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum])
    (fun t m m' => by
      show ∑ a, t a • ((m a : KO O) + m' a) = _
      simp only [smul_add, Finset.sum_add_distrib])
    (fun c t m => by
      show ∑ a, t a • (c • (m a : KO O)) = c • ∑ a, t a • (m a : KO O)
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _)
def lamM (ρ : A →ₐ[O] Matrix n n O) (w : n → O) : LatQ O n ρ.toRingHom →ₗ[O] KO O := gamM ρ w
def piM (ρ : A →ₐ[O] Matrix n n O) (e₁ : A) (w : n → O) : FirstSummandSubmodule O e₁ →ₗ[O] (n → O) where
  toFun b := Matrix.vecMul w (ρ (b : A))
  map_add' b b' := by rw [Submodule.coe_add, map_add, Matrix.vecMul_add]
  map_smul' c b := by rw [Submodule.coe_smul, map_smul, Matrix.vecMul_smul, RingHom.id_apply]
end T12
omit hT2Core in

instance submoduleContinuousConstSMul {O M : Type} [Semiring O] [AddCommMonoid M] [Module O M] [TopologicalSpace M]
    [ContinuousConstSMul O M] (S : Submodule O M) : ContinuousConstSMul O ↥S :=
  ⟨fun c => (continuous_subtype_val.const_smul c).subtype_mk _⟩
section Top
variable {O : Type} [CommRing O] {A : Type} [Ring A] [Algebra O A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [ContinuousConstSMul O A] (e₁ : A)
example : TopologicalSpace (FirstSummandSubmodule O e₁) := inferInstance
example : IsTopologicalAddGroup (FirstSummandSubmodule O e₁) := inferInstance
example : ContinuousConstSMul O (FirstSummandSubmodule O e₁) := inferInstance
end Top
section Dd
open Formalism.RepresentationBoundsCohomology.ringDataObjects
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X d G : Type}
  [Fintype d] [DecidableEq d] [Group G] {t : ℕ} {bl : d → Fin (t + 1)}
def cOne (ht : 1 ≤ t) : Fin (t + 1) := ⟨1, by omega⟩
theorem cOne_ne (ht : 1 ≤ t) : cOne ht ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [cOne] at this
variable (Dd : RingData O X d G t bl) (T : Subalgebra O (X → O)) (ht : 1 ≤ t)
  [∀ k, SMulCommClass Dd.R' O (blockRestrictedRepresentationType bl Dd.ρk k)]
theorem top_facts (hT : Dd.Top T ht) :
    Dd.e₁ * Dd.e₁ = Dd.e₁ ∧ (∀ k, Function.Surjective (Dd.ρk k)) ∧ Fintype.card {a // bl a = cOne ht} = 1 ∧
    Dd.ρk (cOne ht) Dd.E = Dd.δO • (1 : Matrix {a // bl a = cOne ht} {a // bl a = cOne ht} O) ∧
    (∀ g (m : blockRestrictedRepresentationType bl Dd.ρk (cOne ht)), uElt Dd.r Dd.χ g • m = m) := by
  obtain ⟨-, -, -, -, hee, -, -, -, hsurj, -, hcard1, -, -, -, -, -, -, hOne⟩ := hT
  obtain ⟨p1, -, p3, -⟩ := hOne
  exact ⟨hee, hsurj, hcard1 _ (cOne_ne ht), mat_eq_of_act _ _ _ p3, p1⟩
theorem rho_hypotheses_of_ring_data (hT : Dd.Top T ht) (hrk : ((Dd.ρk 0 Dd.e₁).map (algebraMap O (FractionRing O))).rank = 1) :
    SurjectionRankOneIdempotent O Dd.R' {a // bl a = 0} (Dd.ρk 0).toRingHom Dd.e₁ :=
  surjection_of_rank_one_idempotent O Dd.R' _ (Dd.ρk 0).toRingHom Dd.e₁ ((top_facts Dd T ht hT).2.1 0) (top_facts Dd T ht hT).1 hrk
theorem rankOne_Dd (hT : Dd.Top T ht) (hrk : ((Dd.ρk 0 Dd.e₁).map (algebraMap O (FractionRing O))).rank = 1) :
    ∃ v w : {a // bl a = 0} → O, (∀ i j, Dd.ρk 0 Dd.e₁ i j = v i * w j) ∧ ∑ j, w j * v j = 1 :=
  rank_one_factor O _ (Dd.ρk 0 Dd.e₁) (by rw [← map_mul, (top_facts Dd T ht hT).1]) hrk
def v1Dd (hT : Dd.Top T ht) (hrk : ((Dd.ρk 0 Dd.e₁).map (algebraMap O (FractionRing O))).rank = 1) :
    LatM O O {a // bl a = 0} (Dd.ρk 0).toRingHom :=
  vOne (Dd.ρk 0) Dd.e₁ (rho_hypotheses_of_ring_data Dd T ht hT hrk)
def wDd (hT : Dd.Top T ht) (hrk : ((Dd.ρk 0 Dd.e₁).map (algebraMap O (FractionRing O))).rank = 1) :
    {a // bl a = 0} → O :=
  (rankOne_Dd Dd T ht hT hrk).choose_spec.choose
def eveDd (hT : Dd.Top T ht) (hrk : ((Dd.ρk 0 Dd.e₁).map (algebraMap O (FractionRing O))).rank = 1) :
    LeftId O Dd.e₁ →ₗ[O] LatM O O {a // bl a = 0} (Dd.ρk 0).toRingHom :=
  eveM (Dd.ρk 0) Dd.e₁ (v1Dd Dd T ht hT hrk)
def evEDd (hT : Dd.Top T ht) : LeftId O Dd.E →ₗ[O] ↥(Ideal.span ({Dd.δO} : Set O)) :=
  evEM (Dd.ρk (cOne ht)) Dd.E Dd.δO (top_facts Dd T ht hT).2.2.2.1
def piDd (hT : Dd.Top T ht) (hrk : ((Dd.ρk 0 Dd.e₁).map (algebraMap O (FractionRing O))).rank = 1) :
    FirstSummandSubmodule O Dd.e₁ →ₗ[O] ({a // bl a = 0} → O) :=
  piM (Dd.ρk 0) Dd.e₁ (wDd Dd T ht hT hrk)
def lamDd (hT : Dd.Top T ht) (hrk : ((Dd.ρk 0 Dd.e₁).map (algebraMap O (FractionRing O))).rank = 1) :
    blockRestrictedRepresentationType bl Dd.ρk 0 →ₗ[O] KO O :=
  lamM (Dd.ρk 0) (wDd Dd T ht hT hrk)
end Dd
section Checks
variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[ℓ] O]
  {A : Type} [Ring A] [Algebra O A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul O A]
  {n : Type} [Fintype n] [DecidableEq n] (ρ : A →ₐ[O] Matrix n n O) (x e₁ : A)
example : Module ℤ_[ℓ] (LatM O O n ρ.toRingHom) := inferInstance
example : IsScalarTower ℤ_[ℓ] O (LatM O O n ρ.toRingHom) := inferInstance
example : SMulCommClass A O (LeftId O x) := inferInstance
example : Module ℤ_[ℓ] (LeftId O x) := inferInstance
example : IsScalarTower ℤ_[ℓ] O (LeftId O x) := inferInstance
example : IsTopologicalAddGroup (FirstSummandSubmodule O e₁) := inferInstance
example : ContinuousConstSMul O (FirstSummandSubmodule O e₁) := inferInstance
end Checks
section Cont
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff IsFGTop)
variable {ℓ : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  {A : Type} [Ring A] [Algebra O A] [TopologicalSpace A] [IsTopologicalAddGroup A]
variable {n : Type} [Fintype n] [DecidableEq n]
def piA (ρ : A →ₐ[O] Matrix n n O) (w : n → O) : A →ₗ[O] (n → O) where
  toFun b := Matrix.vecMul w (ρ b)
  map_add' b b' := by rw [map_add, Matrix.vecMul_add]
  map_smul' c b := by rw [map_smul, Matrix.vecMul_smul, RingHom.id_apply]
end Cont
end Formalism.MainNotions.N.K


