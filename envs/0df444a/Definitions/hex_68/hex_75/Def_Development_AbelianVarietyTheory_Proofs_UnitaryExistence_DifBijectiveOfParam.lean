-- Prove2me | Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:36:29.361134+00:00
-- url     : https://prove2.me/theorems/68759c66-d662-4cbd-91a6-b969811fb7b4
-- title:
--   Dif Bijective Of Param
-- statement:
--   Definitions and structural lemmas for Dif Bijective Of Param, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DifBijectiveOfParam.lean

import Mathlib
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_JetChartLaws
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_c8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCoord
import Theorems.hex_0b.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_JetChartLaws_jetVec_X
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_6f.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jetLift_zR
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ChartCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.FrameTangent
open MvPolynomial (X C)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
section Jets
variable {S : Type} [CommRing S]
abbrev z {κ : Type} (m : ℕ) (j : κ) : Jet S κ m := Ideal.Quotient.mk _ (X j)
theorem jext {κ : Type} {m : ℕ} {A : Type} [CommRing A] [Algebra S A] {ψ₁ ψ₂ : Jet S κ m →ₐ[S] A}
    (h : ∀ j, ψ₁ (z m j) = ψ₂ (z m j)) : ψ₁ = ψ₂ :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)
theorem jetMap_z {κ κ' : Type} (m : ℕ) (φ : κ → MvPolynomial κ' S) (h) (s : κ) :
    (jetMap φ h : Jet S κ m →ₐ[S] Jet S κ' m) (z m s) = Ideal.Quotient.mk _ (φ s) := by
  show Ideal.Quotient.mkₐ S _ (MvPolynomial.aeval φ (MvPolynomial.X s)) = _
  rw [MvPolynomial.aeval_X]; rfl
theorem jetAug_z {κ : Type} (m : ℕ) (s : κ) : (jetAug : Jet S κ m →ₐ[S] S) (z m s) = 0 :=
  MvPolynomial.aeval_X (fun _ => (0 : S)) s
variable (S) in

abbrev jIn (d m : ℕ) : Jet S (Fin d) m →ₐ[S] Jet S (Fin 1 × Fin d) m := jetIn (0 : Fin 1)
variable (S) in

def jOut (d m : ℕ) : Jet S (Fin 1 × Fin d) m →ₐ[S] Jet S (Fin d) m := jetMap (fun p => X p.2) fun _ => X_mem_orig _
variable {d : ℕ}
theorem jet_inclusion_z (m : ℕ) (j : Fin d) : jIn S d m (z m j) = z m (0, j) := jetMap_z m _ _ j
theorem jOut_jIn (m : ℕ) : (jOut S d m).comp (jIn S d m) = AlgHom.id S _ :=
  jext fun j => by rw [AlgHom.comp_apply, jet_inclusion_z]; exact jetMap_z m _ _ _
theorem jIn_jOut (m : ℕ) : (jIn S d m).comp (jOut S d m) = AlgHom.id S _ :=
  jext fun p => by
    obtain ⟨i, j⟩ := p
    obtain rfl := Subsingleton.elim i 0
    rw [AlgHom.comp_apply, jOut, jetMap_z]
    exact jet_inclusion_z m j
theorem jetVec_z_one {σ : Type} (c : σ → S) (i : σ) : jetVec c (z 1 i) = TrivSqZeroExt.inr (c i) := by
  rw [jetVec_X]
  ext <;> simp
end Jets
section Fam
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
theorem hcomp {A B D : Type} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B] [CommRing D] [Algebra S D]
    (f : A →ₐ[S] B) (g : B →ₐ[S] D) {G : Over X0} (y : overAt x0 A ⟶ G) :
    homAt x0 g ≫ homAt x0 f ≫ y = homAt x0 (g.comp f) ≫ y := by
  rw [← Category.assoc, homAt_comp]
def famEquiv (G : Over X0) (d : ℕ) : JetPts G x0 d ≃ ∀ m, jOG x0 d m 1 ⟶ G where
  toFun j m := homAt x0 (jIn S d m) ≫ j m
  invFun x m := homAt x0 (jOut S d m) ≫ x m
  left_inv j := funext fun m => by
    change homAt x0 _ ≫ homAt x0 _ ≫ j m = j m
    rw [hcomp, jOut_jIn, homAt_id, Category.id_comp]
  right_inv x := funext fun m => by
    change homAt x0 _ ≫ homAt x0 _ ≫ x m = x m
    rw [hcomp, jIn_jOut, homAt_id, Category.id_comp]
variable {G : Over X0} [GrpObj G]
theorem split_axes (W : overAt x0 (TrivSqZeroExt S (S × S)) ⟶ G)
    (h0 : homAt x0 (TrivSqZeroExt.fstHom S S (S × S)) ≫ W = 1) :
    W = (homAt x0 (tm (LinearMap.inl S S S)) ≫ homAt x0 (tm (LinearMap.fst S S S)) ≫ W) *
      (homAt x0 (tm (LinearMap.inr S S S)) ≫ homAt x0 (tm (LinearMap.snd S S S)) ≫ W) := by
  have hz : homAt x0 (tm (0 : S × S →ₗ[S] S)) ≫ W = 1 := by
    have e : tm (0 : S × S →ₗ[S] S) = (Algebra.ofId S (DualNumber S)).comp (TrivSqZeroExt.fstHom S S (S × S)) := by
      apply AlgHom.ext
      intro r
      ext <;> simp [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]
    rw [e, ← hcomp, h0, MonObj.comp_one]
  apply Over.OverMorphism.ext
  apply spec_ext_two (tm (LinearMap.fst S S S) : TrivSqZeroExt S (S × S) →+* DualNumber S)
    (tm (LinearMap.snd S S S) : TrivSqZeroExt S (S × S) →+* DualNumber S)
  · intro y
    refine ⟨tm (LinearMap.inl S S S) y, ?_⟩
    ext <;> simp
  · intro x hx
    have h1 : x.fst = 0 := by simpa using congrArg TrivSqZeroExt.fst hx
    ext <;> simp [h1]
  · intro x hx hx'
    have h1 : x.fst = 0 := by simpa using congrArg TrivSqZeroExt.fst hx
    have h2 : x.snd.1 = 0 := by simpa using congrArg TrivSqZeroExt.snd hx
    have h3 : x.snd.2 = 0 := by simpa using congrArg TrivSqZeroExt.snd hx'
    ext <;> simp [h1, h2, h3]
  · have h : homAt x0 (tm (LinearMap.fst S S S)) ≫ W = homAt x0 (tm (LinearMap.fst S S S)) ≫
        ((homAt x0 (tm (LinearMap.inl S S S)) ≫ homAt x0 (tm (LinearMap.fst S S S)) ≫ W) *
          (homAt x0 (tm (LinearMap.inr S S S)) ≫ homAt x0 (tm (LinearMap.snd S S S)) ≫ W)) := by
      rw [MonObj.comp_mul]
      simp only [hcomp, ← TrivSqZeroExt.map_comp_map, ← LinearMap.comp_assoc, LinearMap.fst_comp_inl,
        LinearMap.fst_comp_inr, LinearMap.id_comp, LinearMap.zero_comp]
      rw [hz, _root_.mul_one]
    exact congrArg (fun φ => φ.left) h
  · have h : homAt x0 (tm (LinearMap.snd S S S)) ≫ W = homAt x0 (tm (LinearMap.snd S S S)) ≫
        ((homAt x0 (tm (LinearMap.inl S S S)) ≫ homAt x0 (tm (LinearMap.fst S S S)) ≫ W) *
          (homAt x0 (tm (LinearMap.inr S S S)) ≫ homAt x0 (tm (LinearMap.snd S S S)) ≫ W)) := by
      rw [MonObj.comp_mul]
      simp only [hcomp, ← TrivSqZeroExt.map_comp_map, ← LinearMap.comp_assoc, LinearMap.snd_comp_inl,
        LinearMap.snd_comp_inr, LinearMap.id_comp, LinearMap.zero_comp]
      rw [hz, _root_.one_mul]
    exact congrArg (fun φ => φ.left) h
variable {σ : Type} (y : overAt x0 (Jet S σ 1) ⟶ G) (h0 : homAt x0 (jetAug : Jet S σ 1 →ₐ[S] S) ≫ y = 1)
theorem smT_vec (a : S) (c : σ → S) :
    smT x0 a (homAt x0 (jetVec c) ≫ y) = homAt x0 (jetVec (a • c)) ≫ y := by
  rw [smT, hcomp]
  congr 2
  refine jext fun i => ?_
  rw [AlgHom.comp_apply, jetVec_z_one, jetVec_z_one]
  ext <;> simp [mul_comm]
include h0
theorem vec_zero : homAt x0 (jetVec (0 : σ → S)) ≫ y = 1 := by
  have e : jetVec (0 : σ → S) = (Algebra.ofId S (DualNumber S)).comp jetAug :=
    jext fun i => by rw [jetVec_z_one, AlgHom.comp_apply, jetAug_z, map_zero]; simp
  rw [e, ← hcomp, h0, MonObj.comp_one]
theorem vec_add (c c' : σ → S) :
    homAt x0 (jetVec (c + c')) ≫ y = (homAt x0 (jetVec c) ≫ y) * (homAt x0 (jetVec c') ≫ y) := by
  let Φ : Jet S σ 1 →ₐ[S] TrivSqZeroExt S (S × S) :=
    Chart.jetLift S _ Chart.delta_sq (fun i => TrivSqZeroExt.inr (c i, c' i)) (fun i => (RingHom.mem_ker).mpr rfl)
  have hΦ : ∀ i, Φ (z 1 i) = TrivSqZeroExt.inr (c i, c' i) := fun i => Chart.jetLift_zR _ _ _ _ i
  have e : ∀ (l : S × S →ₗ[S] S) (b : σ → S), (∀ i, l (c i, c' i) = b i) → (tm l).comp Φ = jetVec b :=
    fun l b h => jext fun i => by rw [AlgHom.comp_apply, hΦ, jetVec_z_one, TrivSqZeroExt.map_inr, h]
  have key := split_axes x0 (homAt x0 Φ ≫ y) (by
    have : (TrivSqZeroExt.fstHom S S (S × S)).comp Φ = jetAug :=
      jext fun i => by rw [AlgHom.comp_apply, hΦ, jetAug_z]; rfl
    rw [hcomp, this, h0])
  rw [hcomp x0 Φ (tm (LinearMap.fst S S S)), hcomp x0 Φ (tm (LinearMap.snd S S S)), e _ c fun _ => rfl,
    e _ c' fun _ => rfl] at key
  have h := congrArg (homAt x0 (tm (LinearMap.coprod (LinearMap.id : S →ₗ[S] S) LinearMap.id)) ≫ ·) key
  beta_reduce at h
  rw [MonObj.comp_mul, hcomp, e _ (c + c') (fun _ => rfl), hcomp x0 (tm (LinearMap.inl S S S)),
    hcomp x0 (tm (LinearMap.inr S S S)), ← TrivSqZeroExt.map_comp_map, ← TrivSqZeroExt.map_comp_map,
    LinearMap.coprod_inl, LinearMap.coprod_inr, TrivSqZeroExt.map_id, homAt_id, Category.id_comp,
    Category.id_comp] at h
  exact h
variable [IsCommMonObj G]
def dif : (σ → S) →ₗ[S] TanM x0 G where
  toFun c := mkT (homAt x0 (jetVec c) ≫ y) (by rw [smT_vec, zero_smul, vec_zero x0 y h0])
  map_add' c c' := tv_injective (vec_add x0 y h0 c c')
  map_smul' a c := tv_injective (smT_vec x0 y a c).symm
end Fam
section Param
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {G : Over X0} [GrpObj G] [IsCommMonObj G] {d : ℕ}
  {j : JetPts G x0 d}
end Param
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ} {κ : Type} [Fintype κ]
def IsTanBasisG (tg : κ → (Sp (DualNumber S) ⟶ t.G.left)) : Prop :=
  (∀ ℓ, IsTanAtG t x0 (tg ℓ)) ∧ ∀ w, IsTanAtG t x0 w → ∃! a : κ → S, IsCombAtG t x0 (m := Fintype.card κ)
    (fun i => tg ((Fintype.equivFin κ).symm i)) (fun i => a ((Fintype.equivFin κ).symm i)) w
variable (j : JetPts t.G x0 d)
end Main
section Framed
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) {d : ℕ}
end Framed
end GlobalTheory.ChartCompare


