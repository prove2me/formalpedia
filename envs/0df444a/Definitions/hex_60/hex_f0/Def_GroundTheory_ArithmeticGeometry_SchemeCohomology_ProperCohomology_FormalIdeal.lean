-- Prove2me | Definitions.hex_60.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalIdeal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T15:20:14.966118+00:00
-- url     : https://prove2.me/theorems/60f0ba37-8b93-5e04-b00c-5224490a6ac6
-- title:
--   Formal Ideal
-- statement:
--   Definitions and structural lemmas for Formal Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FormalIdeal.lean

import Mathlib
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_16.hex_75.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_biproduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
lemma smulHom_comp_smulHom (F : X.Modules) (r s : Γ(X, ⊤)) :
    smulHom F r ≫ smulHom F s = smulHom F (r * s) := by
  ext U x
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, smulHom_app_apply, map_mul,
    mul_smul]
  rw [smul_comm]
lemma smulHom_sum (F : X.Modules) {ι : Type*} (s : Finset ι) (r : ι → Γ(X, ⊤)) :
    smulHom F (∑ i ∈ s, r i) = ∑ i ∈ s, smulHom F (r i) :=
  map_sum (smulRingHom F) r s
lemma smulHom_one (F : X.Modules) : smulHom F 1 = 𝟙 F := map_one (smulRingHom F)
def imageMapOf {P₁ P₂ G : X.Modules} (f₁ : P₁ ⟶ G) (f₂ : P₂ ⟶ G) (φ : G ⟶ G) (h : P₁ ⟶ P₂)
    (w : f₁ ≫ φ = h ≫ f₂) : kernel (cokernel.π f₁) ⟶ kernel (cokernel.π f₂) :=
  kernel.lift _ (kernel.ι _ ≫ φ) (by
    rw [Category.assoc]
    apply (cancel_epi (Abelian.factorThruImage f₁)).1
    rw [comp_zero, ← Category.assoc, ← Category.assoc]
    have hfac : Abelian.factorThruImage f₁ ≫ kernel.ι (cokernel.π f₁) = f₁ := Abelian.image.fac f₁
    rw [hfac, w, Category.assoc, cokernel.condition, comp_zero])
@[reassoc (attr := simp)]
lemma imageMapOf_ι {P₁ P₂ G : X.Modules} (f₁ : P₁ ⟶ G) (f₂ : P₂ ⟶ G) (φ : G ⟶ G) (h : P₁ ⟶ P₂)
    (w : f₁ ≫ φ = h ≫ f₂) : imageMapOf f₁ f₂ φ h w ≫ kernel.ι _ = kernel.ι _ ≫ φ :=
  kernel.lift_ι _ _ _
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [X.Over (Spec (.of A))]
attribute [local instance] algebraOfOver
section Generators
lemma exists_fin_generators (J : Ideal A) :
    ∃ (k : ℕ) (g : Fin k → A), Ideal.span (Set.range g) = J :=
  Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
def idealGenNum (J : Ideal A) : ℕ := (exists_fin_generators J).choose
def idealGen (J : Ideal A) : Fin (idealGenNum J) → A := (exists_fin_generators J).choose_spec.choose
lemma span_idealGen (J : Ideal A) : Ideal.span (Set.range (idealGen J)) = J :=
  (exists_fin_generators J).choose_spec.choose_spec
lemma idealGen_mem (J : Ideal A) (i : Fin (idealGenNum J)) : idealGen J i ∈ J :=
  (span_idealGen J).le (Ideal.subset_span ⟨i, rfl⟩)
variable (F : X.Modules)
def idealSumMap (J : Ideal A) : (⨁ fun _ : Fin (idealGenNum J) => F) ⟶ F :=
  biproduct.desc fun k => smulHom F (algebraMap A Γ(X, ⊤) (idealGen J k))
lemma exists_idealSumMap_smulHom (J₁ J₂ : Ideal A) (a : A)
    (ha : ∀ i, a * idealGen J₁ i ∈ J₂) :
    ∃ h : (⨁ fun _ : Fin (idealGenNum J₁) => F) ⟶ (⨁ fun _ : Fin (idealGenNum J₂) => F),
      idealSumMap F J₁ ≫ smulHom F (algebraMap A Γ(X, ⊤) a) = h ≫ idealSumMap F J₂ := by
  have key : ∀ i, ∃ c : Fin (idealGenNum J₂) → A,
      ∑ j, c j * idealGen J₂ j = a * idealGen J₁ i := fun i => by
    have := ha i
    rw [← span_idealGen J₂] at this
    exact (Ideal.mem_span_range_iff_exists_fun).1 this
  choose c hc using key
  refine ⟨biproduct.desc fun i => biproduct.lift fun j => smulHom F (algebraMap A Γ(X, ⊤) (c i j)),
    ?_⟩
  apply biproduct.hom_ext'
  intro i
  simp only [idealSumMap, biproduct.ι_desc_assoc, biproduct.lift_desc, smulHom_comp_smulHom,
    ← map_mul, ← smulHom_sum, ← map_sum]
  rw [hc i, mul_comm]
end Generators
variable (I : Ideal A) (F : X.Modules)
abbrev idealPow (n : ℕ) : X.Modules := kernel (cokernel.π (idealSumMap F (I ^ n)))
abbrev idealPowι (n : ℕ) : idealPow I F n ⟶ F := kernel.ι _
def idealPowSucc (n : ℕ) : idealPow I F (n + 1) ⟶ idealPow I F n :=
  imageMapOf _ _ (smulHom F (algebraMap A Γ(X, ⊤) 1))
    (exists_idealSumMap_smulHom F (I ^ (n + 1)) (I ^ n) 1 fun i => by
      rw [one_mul]
      exact Ideal.pow_le_pow_right (Nat.le_succ n) (idealGen_mem _ i)).choose
    (exists_idealSumMap_smulHom F (I ^ (n + 1)) (I ^ n) 1 fun i => by
      rw [one_mul]
      exact Ideal.pow_le_pow_right (Nat.le_succ n) (idealGen_mem _ i)).choose_spec
@[reassoc (attr := simp)]
lemma idealPowSucc_ι (n : ℕ) : idealPowSucc I F n ≫ idealPowι I F n = idealPowι I F (n + 1) := by
  rw [idealPowSucc, imageMapOf_ι, map_one, smulHom_one, Category.comp_id]
def idealPowMul {k n : ℕ} (a : A) (ha : a ∈ I ^ k) : idealPow I F n ⟶ idealPow I F (n + k) :=
  imageMapOf _ _ (smulHom F (algebraMap A Γ(X, ⊤) a))
    (exists_idealSumMap_smulHom F (I ^ n) (I ^ (n + k)) a fun i => by
      have := Ideal.mul_mem_mul ha (idealGen_mem (I ^ n) i)
      rwa [← pow_add, add_comm] at this).choose
    (exists_idealSumMap_smulHom F (I ^ n) (I ^ (n + k)) a fun i => by
      have := Ideal.mul_mem_mul ha (idealGen_mem (I ^ n) i)
      rwa [← pow_add, add_comm] at this).choose_spec
abbrev quotPow (n : ℕ) : X.Modules := cokernel (idealPowι I F (n + 1))
abbrev quotPowπ (n : ℕ) : F ⟶ quotPow I F n := cokernel.π _
def quotPowMap (n : ℕ) : quotPow I F (n + 1) ⟶ quotPow I F n :=
  cokernel.desc _ (quotPowπ I F n) (by
    rw [← idealPowSucc_ι, Category.assoc, cokernel.condition, comp_zero])
def quotPowSC (n : ℕ) : ShortComplex X.Modules :=
  ShortComplex.mk (idealPowι I F (n + 1)) (quotPowπ I F n) (cokernel.condition _)
section Qcoh
variable [F.IsQuasicoherent]
instance (J : Ideal A) : (⨁ fun _ : Fin (idealGenNum J) => F).IsQuasicoherent :=
  isQuasicoherent_biproduct _
instance (n : ℕ) : (idealPow I F n).IsQuasicoherent := inferInstance
instance (n : ℕ) : (quotPow I F n).IsQuasicoherent := inferInstance
abbrev toFunctions (V : X.Opens) : A →+* Γ(X, V) := (restrictTop V).comp (algebraMap A Γ(X, ⊤))
end Qcoh
section Coherent
variable {F}
end Coherent
end
end GroundTheory.Arith.SchemeCoh


