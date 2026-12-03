-- Prove2me | Definitions.hex_17.hex_85.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ProjectiveBundleFormulaRankOneOfHomotopyInvarian
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ProjectiveBundleFormulaRankOneOfHomotopyInvarian
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:09:05.825944+00:00
-- url     : https://prove2.me/theorems/17857b68-5c89-56fd-930e-176ac8cb3181
-- title:
--   Projective Bundle Formula Rank One Of Homotopy Invarian
-- statement:
--   Definitions and structural lemmas for Projective Bundle Formula Rank One Of Homotopy Invarian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ProjectiveBundleFormulaRankOneOfHomotopyInvarian.lean

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_c9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoHypercohomologyBijectiveStatement
import Definitions.hex_b3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductGradedCommStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
import Theorems.hex_5f.hex_cf.Thm_GlobalTheory_EtC_ClsSpec_map_comp
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf Simplicial
noncomputable section
namespace UpperTheory.Rank1
def tupP (m : ℕ) : PSh where
  obj T := Fin m → (Γ(T.unop, ⊤))ˣ
  map g := TypeCat.ofHom fun v k => Units.map g.unop.appTop.hom.toMonoidHom (v k)
  map_id T := by
    ext v k
    simp
  map_comp f g := by
    ext v k
    simp
    rfl
def Cn : Spc where
  obj k := tupP (k.unop.len + 1)
  map θ :=
    { app := fun T => TypeCat.ofHom fun v => v ∘ θ.unop.toOrderHom
      naturality := fun T T' g => by
        ext v k
        rfl }
  map_id k := by
    ext T v j
    rfl
  map_comp f g := by
    ext T v j
    rfl
def hT {A : Type} [One A] {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → A) : Fin (n + 2) → A :=
  fun k => if h : (k : ℕ) ≤ i then v ⟨k, by omega⟩ else 1
theorem sa_val {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    ((i.succAbove k : Fin (n + 2)) : ℕ) = if (k : ℕ) < i then (k : ℕ) else k + 1 := by
  unfold Fin.succAbove
  split_ifs with h h' <;> simp [Fin.lt_def] at * <;> omega
theorem pa_val {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    ((i.predAbove k : Fin (n + 1)) : ℕ) = if (i : ℕ) < k then (k : ℕ) - 1 else k := by
  by_cases h : (i : ℕ) < k
  · have h' : i.castSucc < k := by
      rw [Fin.lt_def]
      simpa using h
    rw [Fin.predAbove_of_castSucc_lt _ _ h', Fin.coe_pred, if_pos h]
  · have h' : k ≤ i.castSucc := by
      rw [Fin.le_def]
      simp
      omega
    rw [Fin.predAbove_of_le_castSucc _ _ h', Fin.coe_castPred, if_neg h]
theorem hT_val {A : Type} [One A] {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → A) (k : Fin (n + 2)) (a : Fin (n + 1))
    (h : (k : ℕ) ≤ i) (ha : (a : ℕ) = k) : hT i v k = v a := by
  unfold hT
  rw [dif_pos h]
  congr 1
  exact Fin.ext ha.symm
theorem hT_one {A : Type} [One A] {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → A) (k : Fin (n + 2))
    (h : (i : ℕ) < k) : hT i v k = 1 := by
  unfold hT
  rw [dif_neg (by omega)]
theorem hT_a {A : Type} [One A] {n : ℕ} (v : Fin (n + 1) → A) (j : Fin (n + 1)) :
    hT 0 v ((0 : Fin (n + 2)).succAbove j) = 1 :=
  hT_one _ _ _ (by simp [sa_val])
theorem hT_b {A : Type} [One A] {n : ℕ} (v : Fin (n + 1) → A) (j : Fin (n + 1)) :
    hT (Fin.last n) v ((Fin.last (n + 1)).succAbove j) = v j :=
  hT_val _ _ _ _ (by simp [sa_val]; omega) (by simp [sa_val])
theorem hT_eq_hT_of_le_iff_of_apply_eq {A : Type} [One A] {n m : ℕ} (a : Fin (n + 1)) (b : Fin (m + 1)) (v : Fin (n + 1) → A)
    (w : Fin (m + 1) → A) (x : Fin (n + 2)) (y : Fin (m + 2)) (h1 : (x : ℕ) ≤ a ↔ (y : ℕ) ≤ b)
    (h2 : ∀ (hx : (x : ℕ) ≤ a) (hy : (y : ℕ) ≤ b), v ⟨x, by omega⟩ = w ⟨y, by omega⟩) :
    hT a v x = hT b w y := by
  unfold hT
  by_cases hx : (x : ℕ) ≤ a
  · rw [dif_pos hx, dif_pos (h1.mp hx)]
    exact h2 hx (h1.mp hx)
  · rw [dif_neg hx, dif_neg (fun hy => hx (h1.mpr hy))]
theorem hT_c {A : Type} [One A] {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i ≤ j.castSucc) (v : Fin (n + 2) → A)
    (k : Fin (n + 2)) : hT j.succ v (i.castSucc.succAbove k) = hT j (v ∘ i.succAbove) k := by
  rw [Fin.le_def, Fin.coe_castSucc] at hij
  refine hT_eq_hT_of_le_iff_of_apply_eq _ _ _ _ _ _ ?_ ?_
  · simp only [sa_val, Fin.coe_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · intro hx hy
    simp only [Function.comp_apply]
    congr 1
    apply Fin.ext
    simp only [sa_val, Fin.coe_castSucc, Fin.val_succ, Fin.val_mk] at hx hy ⊢
    all_goals (split_ifs at hx hy ⊢ <;> omega)
theorem hT_d {A : Type} [One A] {n : ℕ} (j : Fin (n + 1)) (v : Fin (n + 2) → A)
    (k : Fin (n + 2)) : hT j.succ v (j.castSucc.succ.succAbove k) = hT j.castSucc v (j.castSucc.succ.succAbove k) := by
  refine hT_eq_hT_of_le_iff_of_apply_eq _ _ _ _ _ _ ?_ (fun _ _ => rfl)
  simp only [sa_val, Fin.coe_castSucc, Fin.val_succ]
  split_ifs <;> omega
theorem hT_e {A : Type} [One A] {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (hji : j.castSucc < i) (v : Fin (n + 2) → A)
    (k : Fin (n + 2)) : hT j.castSucc v (i.succ.succAbove k) = hT j (v ∘ i.succAbove) k := by
  rw [Fin.lt_def, Fin.coe_castSucc] at hji
  refine hT_eq_hT_of_le_iff_of_apply_eq _ _ _ _ _ _ ?_ ?_
  · simp only [sa_val, Fin.coe_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · intro hx hy
    simp only [Function.comp_apply]
    congr 1
    apply Fin.ext
    simp only [sa_val, Fin.coe_castSucc, Fin.val_succ, Fin.val_mk] at hx hy ⊢
    split_ifs at hx hy ⊢ <;> omega
theorem hT_f {A : Type} [One A] {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) (v : Fin (n + 1) → A)
    (k : Fin (n + 3)) : hT j v (i.castSucc.predAbove k) = hT j.succ (v ∘ i.predAbove) k := by
  rw [Fin.le_def] at hij
  refine hT_eq_hT_of_le_iff_of_apply_eq _ _ _ _ _ _ ?_ ?_
  · simp only [pa_val, Fin.coe_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · intro hx hy
    simp only [Function.comp_apply]
    congr 1
    apply Fin.ext
    simp only [pa_val, Fin.coe_castSucc, Fin.val_succ, Fin.val_mk] at hx hy ⊢
    all_goals (split_ifs at hx hy ⊢ <;> omega)
theorem hT_g {A : Type} [One A] {n : ℕ} (i j : Fin (n + 1)) (hji : j ≤ i) (v : Fin (n + 1) → A)
    (k : Fin (n + 3)) : hT j v (i.succ.predAbove k) = hT j.castSucc (v ∘ i.predAbove) k := by
  rw [Fin.le_def] at hji
  refine hT_eq_hT_of_le_iff_of_apply_eq _ _ _ _ _ _ ?_ ?_
  · simp only [pa_val, Fin.coe_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · intro hx hy
    simp only [Function.comp_apply]
    congr 1
    apply Fin.ext
    simp only [pa_val, Fin.coe_castSucc, Fin.val_succ, Fin.val_mk] at hx hy ⊢
    split_ifs at hx hy ⊢ <;> omega
theorem hT_map {A B : Type} [One A] [One B] {n : ℕ} (f : A → B) (hf : f 1 = 1) (i : Fin (n + 1)) (v : Fin (n + 1) → A)
    (k : Fin (n + 2)) : f (hT i v k) = hT i (f ∘ v) k := by
  unfold hT
  split_ifs <;> simp [hf]
def kap : Cn ⟶ Cn where
  app k :=
    { app := fun T => TypeCat.ofHom fun _ _ => 1
      naturality := fun T T' g => by
        ext v
        funext j
        exact (map_one (Units.map g.unop.appTop.hom.toMonoidHom)).symm }
  naturality k k' θ := by
    ext T v
    rfl
def Hc : SimplicialObject.Homotopy (𝟙 Cn) kap where
  h {n} i :=
    { app := fun T => TypeCat.ofHom (hT i)
      naturality := fun T T' g => by
        ext v
        funext k
        exact (hT_map (Units.map g.unop.appTop.hom.toMonoidHom) (map_one _) i v k).symm }
  h_zero_comp_δ_zero n := by
    ext T v
    funext j
    exact hT_a v j
  h_last_comp_δ_last n := by
    ext T v
    funext j
    exact hT_b v j
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    ext T v
    funext k
    exact hT_c i j hij v k
  h_succ_comp_δ_castSucc_succ j := by
    ext T v
    funext k
    exact hT_d j v k
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    ext T v
    funext k
    exact hT_e i j hji v k
  h_comp_σ_castSucc_of_le i j hij := by
    ext T v
    funext k
    exact hT_f i j hij v k
  h_comp_σ_succ_of_lt i j hji := by
    ext T v
    funext k
    exact hT_g i j hji v k
def liftH {C : Type*} [Category C] {X Y₁ Y₂ : SimplicialObject C} (p₁ : X ⟶ Y₁) (p₂ : X ⟶ Y₂)
    (jm : ∀ (k : SimplexCategoryᵒᵖ) (T : C) (a b : T ⟶ X.obj k), a ≫ p₁.app k = b ≫ p₁.app k →
      a ≫ p₂.app k = b ≫ p₂.app k → a = b)
    {f g : X ⟶ X} {f₁ g₁ : Y₁ ⟶ Y₁} {f₂ g₂ : Y₂ ⟶ Y₂}
    (H₁ : SimplicialObject.Homotopy f₁ g₁) (H₂ : SimplicialObject.Homotopy f₂ g₂)
    (hf₁ : f ≫ p₁ = p₁ ≫ f₁) (hf₂ : f ≫ p₂ = p₂ ≫ f₂) (hg₁ : g ≫ p₁ = p₁ ≫ g₁) (hg₂ : g ≫ p₂ = p₂ ≫ g₂)
    (l : ∀ {n : ℕ} (_ : Fin (n + 1)), X _⦋n⦌ ⟶ X _⦋n + 1⦌)
    (l₁ : ∀ {n : ℕ} (i : Fin (n + 1)), l i ≫ p₁.app _ = p₁.app _ ≫ H₁.h i)
    (l₂ : ∀ {n : ℕ} (i : Fin (n + 1)), l i ≫ p₂.app _ = p₂.app _ ≫ H₂.h i) :
    SimplicialObject.Homotopy f g := by
  have l₁' : ∀ {n : ℕ} (i : Fin (n + 1)) {Z : C} (t : Y₁ _⦋n + 1⦌ ⟶ Z), l i ≫ p₁.app _ ≫ t = p₁.app _ ≫ H₁.h i ≫ t :=
    fun i _ t => by rw [← Category.assoc, l₁, Category.assoc]
  have l₂' : ∀ {n : ℕ} (i : Fin (n + 1)) {Z : C} (t : Y₂ _⦋n + 1⦌ ⟶ Z), l i ≫ p₂.app _ ≫ t = p₂.app _ ≫ H₂.h i ≫ t :=
    fun i _ t => by rw [← Category.assoc, l₂, Category.assoc]
  have e₁ := fun k => NatTrans.congr_app hf₁ k
  have e₂ := fun k => NatTrans.congr_app hf₂ k
  have e₃ := fun k => NatTrans.congr_app hg₁ k
  have e₄ := fun k => NatTrans.congr_app hg₂ k
  simp only [NatTrans.comp_app] at e₁ e₂ e₃ e₄
  exact
  { h := l
    h_zero_comp_δ_zero := fun n => jm _ _ _ _
      (by simp only [Category.assoc, SimplicialObject.δ_naturality, l₁', H₁.h_zero_comp_δ_zero, e₃])
      (by simp only [Category.assoc, SimplicialObject.δ_naturality, l₂', H₂.h_zero_comp_δ_zero, e₄])
    h_last_comp_δ_last := fun n => jm _ _ _ _
      (by simp only [Category.assoc, SimplicialObject.δ_naturality, l₁', H₁.h_last_comp_δ_last, e₁])
      (by simp only [Category.assoc, SimplicialObject.δ_naturality, l₂', H₂.h_last_comp_δ_last, e₂])
    h_succ_comp_δ_castSucc_of_lt := fun i j hij => jm _ _ _ _
      (by simp only [Category.assoc, SimplicialObject.δ_naturality, SimplicialObject.δ_naturality_assoc, l₁', l₁,
            H₁.h_succ_comp_δ_castSucc_of_lt i j hij])
      (by simp only [Category.assoc, SimplicialObject.δ_naturality, SimplicialObject.δ_naturality_assoc, l₂', l₂,
            H₂.h_succ_comp_δ_castSucc_of_lt i j hij])
    h_succ_comp_δ_castSucc_succ := fun j => jm _ _ _ _
      (by simp only [Category.assoc, SimplicialObject.δ_naturality, l₁', H₁.h_succ_comp_δ_castSucc_succ j])
      (by simp only [Category.assoc, SimplicialObject.δ_naturality, l₂', H₂.h_succ_comp_δ_castSucc_succ j])
    h_castSucc_comp_δ_succ_of_lt := fun i j hji => jm _ _ _ _
      (by simp only [Category.assoc, SimplicialObject.δ_naturality, SimplicialObject.δ_naturality_assoc, l₁', l₁,
            H₁.h_castSucc_comp_δ_succ_of_lt i j hji])
      (by simp only [Category.assoc, SimplicialObject.δ_naturality, SimplicialObject.δ_naturality_assoc, l₂', l₂,
            H₂.h_castSucc_comp_δ_succ_of_lt i j hji])
    h_comp_σ_castSucc_of_le := fun i j hij => jm _ _ _ _
      (by simp only [Category.assoc, SimplicialObject.σ_naturality, SimplicialObject.σ_naturality_assoc, l₁', l₁,
            H₁.h_comp_σ_castSucc_of_le i j hij])
      (by simp only [Category.assoc, SimplicialObject.σ_naturality, SimplicialObject.σ_naturality_assoc, l₂', l₂,
            H₂.h_comp_σ_castSucc_of_le i j hij])
    h_comp_σ_succ_of_lt := fun i j hji => jm _ _ _ _
      (by simp only [Category.assoc, SimplicialObject.σ_naturality, SimplicialObject.σ_naturality_assoc, l₁', l₁,
            H₁.h_comp_σ_succ_of_lt i j hji])
      (by simp only [Category.assoc, SimplicialObject.σ_naturality, SimplicialObject.σ_naturality_assoc, l₂', l₂,
            H₂.h_comp_σ_succ_of_lt i j hji]) }
theorem unimodularRow_one_isUnit {A : Type} [CommRing A] (v : Um 1 A) : IsUnit (v.1 0) := by
  have h := v.2
  rw [Set.range_unique] at h
  exact Ideal.span_singleton_eq_top.mp h
def toU {A : Type} [CommRing A] (v : Um 1 A) : Aˣ := (unimodularRow_one_isUnit v).unit
def ofU {A : Type} [CommRing A] (u : Aˣ) : Um 1 A :=
  ⟨fun _ => u, by
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨0, rfl⟩) u.isUnit⟩
theorem toU_ofU {A : Type} [CommRing A] (u : Aˣ) : toU (ofU u) = u := Units.ext rfl
theorem ofU_toU {A : Type} [CommRing A] (v : Um 1 A) : ofU (toU v) = v := by
  apply Subtype.ext
  funext i
  fin_cases i
  rfl
theorem rankOne_hom_ext {A : Type} [CommRing A] {v w : Um 1 A} (p p' : v ⟶ w) (h : p.1.1 = p'.1.1) : p = p' := by
  have e1 := p.2
  have e2 := p'.2
  rw [h] at e1
  have e3 : ((p.1.2 : A) • w.1) 0 = ((p'.1.2 : A) • w.1) 0 := by
    rw [← e1, ← e2]
  simp only [Pi.smul_apply, smul_eq_mul] at e3
  have e4 : (p.1.2 : A) = p'.1.2 := (unimodularRow_one_isUnit w).mul_right_cancel e3
  exact Subtype.ext (Prod.ext h (Units.ext e4))
def arr {A : Type} [CommRing A] (u w : Aˣ) : ofU u ⟶ ofU w :=
  ⟨(1, u * w⁻¹), by
    funext i
    simp [ofU]⟩
theorem eqToHom_g {A : Type} [CommRing A] {v w : Um 1 A} (h : v = w) : (eqToHom h).1.1 = 1 := by
  subst h
  rfl
theorem chain_ext {A : Type} [CommRing A] {m : ℕ} (F G : Fin m ⥤ Um 1 A) (h : ∀ k, F.obj k = G.obj k)
    (hg : ∀ {a b : Fin m} (f : a ⟶ b), (F.map f).1.1 = (G.map f).1.1) : F = G := by
  have hc : ∀ {u v w : Um 1 A} (p : u ⟶ v) (p' : v ⟶ w), (p ≫ p').1.1 = p'.1.1 * p.1.1 :=
    fun _ _ => rfl
  refine CategoryTheory.Functor.ext h (fun a b f => ?_)
  apply rankOne_hom_ext
  rw [hc, hc, eqToHom_g, eqToHom_g, one_mul, mul_one]
  exact hg f
def chainOf {A : Type} [CommRing A] {m : ℕ} (v : Fin m → Aˣ) : Fin m ⥤ Um 1 A where
  obj k := ofU (v k)
  map {a b} _ := arr (v a) (v b)
  map_id a := rankOne_hom_ext _ _ rfl
  map_comp f g := rankOne_hom_ext _ _ (mul_one _).symm
def phi : Cn ⟶ PGL 1 where
  app k :=
    { app := fun T => TypeCat.ofHom fun v => (chainOf v : Fin (k.unop.len + 1) ⥤ Um 1 Γ(T.unop, ⊤))
      naturality := fun T T' g => by
        ext v
        exact chain_ext _ _ (fun j => Subtype.ext (funext fun _ => rfl))
          (fun f => (map_one (Matrix.GeneralLinearGroup.map (n := Fin 1) g.unop.appTop.hom)).symm) }
  naturality k k' θ := by
    ext T v
    exact chain_ext _ _ (fun j => rfl) (fun f => rfl)
def ob : PGL 1 ⟶ Cn where
  app k :=
    { app := fun T => TypeCat.ofHom fun c j => toU ((show Fin (k.unop.len + 1) ⥤ Um 1 Γ(T.unop, ⊤) from c).obj j)
      naturality := fun T T' g => by
        ext v
        funext j
        exact Units.ext rfl }
  naturality k k' θ := by
    ext T v
    rfl
theorem phi_ob : phi ≫ ob = 𝟙 Cn := by
  ext k T v
  funext j
  exact toU_ofU _
abbrev X1 (E : Spc) : Spc := pullback (triv E 1) (PGL.pr 1)
abbrev fst1 (E : Spc) : X1 E ⟶ E := pullback.fst _ _
abbrev snd1 (E : Spc) : X1 E ⟶ PGL 1 := pullback.snd _ _
theorem isPB (E : Spc) (k : SimplexCategoryᵒᵖ) :
    IsPullback ((fst1 E).app k) ((snd1 E).app k) ((triv E 1).app k) ((PGL.pr 1).app k) :=
  (IsPullback.of_hasPullback (triv E 1) (PGL.pr 1)).map ((evaluation _ _).obj k)
theorem comp_triv {E E' : Spc} (f : E ⟶ E') : f ≫ triv E' 1 = triv E 1 := by
  ext k T x
  rfl
theorem phi_pr : phi ≫ PGL.pr 1 = triv Cn 1 := by
  ext k T v
  rfl
def c1 (E : Spc) : E ⟶ Cn where
  app k :=
    { app := fun T => TypeCat.ofHom fun _ _ => 1
      naturality := fun T T' g => by
        ext v
        funext j
        exact (map_one (Units.map g.unop.appTop.hom.toMonoidHom)).symm }
  naturality k k' θ := by
    ext T v
    rfl
def sec1 (E : Spc) : E ⟶ X1 E :=
  pullback.lift (𝟙 E) (c1 E ≫ phi) (by rw [Category.assoc, phi_pr, comp_triv, comp_triv])
theorem diagonal_section_fst (E : Spc) : sec1 E ≫ fst1 E = 𝟙 E := pullback.lift_fst _ _ _
theorem diagonal_section_snd (E : Spc) : sec1 E ≫ snd1 E = c1 E ≫ phi := pullback.lift_snd _ _ _
theorem snd_ob_phi (E : Spc) : snd1 E ≫ ob ≫ phi = snd1 E := by
  ext k T x
  apply chain_ext
  · intro j
    exact ofU_toU _
  · intro a b f
    have hc := congr_arg (fun φ => ((φ.app k).app T) x) (pullback.condition (f := triv E 1) (g := PGL.pr 1))
    simp only [NatTrans.comp_app] at hc
    have h2 := CategoryTheory.Functor.congr_hom hc f
    have h3 : (𝟙 (SingleObj.star (GL (Fin 1) Γ(T.unop, ⊤)))) =
        𝟙 _ ≫ (show SingleObj.star (GL (Fin 1) Γ(T.unop, ⊤)) ⟶ SingleObj.star _ from
          ((show Fin ((unop k).len + 1) ⥤ Um 1 Γ(T.unop, ⊤) from ((snd1 E).app k).app T x).map f).1.1) ≫ 𝟙 _ :=
      h2
    rw [Category.id_comp, Category.comp_id] at h3
    exact h3
def H1 (E : Spc) : SimplicialObject.Homotopy (𝟙 (X1 E)) (fst1 E ≫ sec1 E) := by
  have e : ∀ k, (snd1 E).app k ≫ ob.app k ≫ phi.app k = (snd1 E).app k :=
    fun k => NatTrans.congr_app (snd_ob_phi E) k
  have eo : ∀ k, phi.app k ≫ ob.app k = 𝟙 _ := fun k => NatTrans.congr_app phi_ob k
  have cond : ∀ {n : ℕ} (i : Fin (n + 1)),
      ((fst1 E).app (op ⦋n⦌) ≫ E.σ i) ≫ (triv E 1).app (op ⦋n + 1⦌) =
        ((snd1 E ≫ ob).app (op ⦋n⦌) ≫ Hc.h i ≫ phi.app (op ⦋n + 1⦌)) ≫ (PGL.pr 1).app (op ⦋n + 1⦌) := by
    intro n i
    have h := NatTrans.congr_app phi_pr (op ⦋n + 1⦌)
    simp only [NatTrans.comp_app] at h
    simp only [Category.assoc, NatTrans.comp_app, h]
    ext T x
    rfl
  refine liftH (fst1 E) (snd1 E ≫ ob) ?_ (SimplicialObject.Homotopy.refl (𝟙 E)) Hc ?_ ?_ ?_ ?_
    (fun {n} i => (isPB E (op ⦋n + 1⦌)).lift _ _ (cond i)) ?_ ?_
  · intro k T a b h1 h2
    refine (isPB E k).hom_ext h1 ?_
    have h3 := congrArg (· ≫ phi.app k) h2
    simp only [NatTrans.comp_app, Category.assoc, e] at h3
    exact h3
  · simp
  · simp
  · rw [Category.assoc, diagonal_section_fst, Category.comp_id]
  · rw [Category.assoc, ← Category.assoc (sec1 E), diagonal_section_snd, Category.assoc (c1 E), phi_ob, Category.comp_id]
    ext k T x
    funext j
    rfl
  · intro n i
    simp
  · intro n i
    have h := (isPB E (op ⦋n + 1⦌)).lift_snd _ _ (cond i)
    rw [NatTrans.comp_app (snd1 E) ob (op ⦋n + 1⦌), ← Category.assoc, h, Category.assoc, Category.assoc, eo, Category.comp_id]
section
variable {q : ℕ} {X : Spc}
end
end UpperTheory.Rank1
end


