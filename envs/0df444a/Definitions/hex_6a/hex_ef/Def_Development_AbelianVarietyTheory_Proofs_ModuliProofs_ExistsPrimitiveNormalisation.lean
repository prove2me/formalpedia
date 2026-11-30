-- Prove2me | Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:16:03.404843+00:00
-- url     : https://prove2.me/theorems/6aef9326-2550-4a50-967c-4c797426c6ca
-- title:
--   Exists Primitive Normalisation
-- statement:
--   Definitions and structural lemmas for Exists Primitive Normalisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPrimitiveNormalisation.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.PrimNorm
open GlobalTheory.MulPull
section Classes
variable {X Y Z : Scheme.{0}}
def trivialSums (L : LB X) (Y : Scheme.{0}) : Subgroup (Abelianization (FreeGroup (Y ⟶ X))) where
  carrier := {s | ∃ (K : Type) (_ : Fintype K) (φ : K → (Y ⟶ X)) (ε : K → ℤ), HasGen L φ ε ∧
    ∏ k, Abelianization.of (FreeGroup.of (φ k)) ^ ε k = s}
  one_mem' := ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, ⟨LB.oneGen L, fun _ _ => (map_one _).trans
    ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm⟩,
    Fintype.prod_empty _⟩
  mul_mem' := by
    rintro _ _ ⟨K, _, φ, ε, h, rfl⟩ ⟨K', _, φ', ε', h', rfl⟩
    exact ⟨K ⊕ K', inferInstance, _, _, h.mul h', Fintype.prod_sum_type _⟩
  inv_mem' := by
    rintro _ ⟨K, _, φ, ε, h, rfl⟩
    exact ⟨K, inferInstance, _, _, h.inv, by simp only [zpow_neg, Finset.prod_inv_distrib]⟩
abbrev PullClass (L : LB X) (Y : Scheme.{0}) : Type := Abelianization (FreeGroup (Y ⟶ X)) ⧸ trivialSums L Y
def cls (L : LB X) (ψ : Y ⟶ X) : PullClass L Y := QuotientGroup.mk' _ (Abelianization.of (FreeGroup.of ψ))
variable {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
def chartDivOut (L : LB X) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (φ' : K' → (Y ⟶ X)) (ε' : K' → ℤ) :
    ChartPull (LB.div (LB.LinComb L φ' ε') (LB.LinComb L φ ε))
      (LB.LinComb L (Sum.elim φ' φ) (Sum.elim ε' fun k => -ε k)) (𝟙 Y) :=
  have le : ∀ p : (K' → L.ι) × (K → L.ι), LB.wchart L φ' p.1 ⊓ LB.wchart L φ p.2 ≤
      LB.wchart L (Sum.elim φ' φ) (Sum.elim p.1 p.2) := fun p y hy => Set.mem_iInter.2 fun k => by
    rcases k with k | k
    exacts [Set.mem_iInter.1 hy.1 k, Set.mem_iInter.1 hy.2 k]
  { idx := fun p => Sum.elim p.1 p.2
    le := le
    g := fun y p q hp hq => by
      refine (gm_div _ _ (𝟙 Y) y p q ⟨hp, hq⟩).trans (Eq.trans ?_
        (gm_linComb L _ _ (𝟙 Y) y _ _ (le p hp) (le q hq)).symm)
      refine (congrArg₂ (fun a b => a * b⁻¹) (gm_linComb L φ' ε' (𝟙 Y) y p.1 q.1 hp.1 hq.1)
        (gm_linComb L φ ε (𝟙 Y) y p.2 q.2 hp.2 hq.2)).trans ?_
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib]
      rfl }
def chartDivIn (L : LB X) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (φ' : K' → (Y ⟶ X)) (ε' : K' → ℤ) :
    ChartPull (LB.LinComb L (Sum.elim φ' φ) (Sum.elim ε' fun k => -ε k))
      (LB.div (LB.LinComb L φ' ε') (LB.LinComb L φ ε)) (𝟙 Y) :=
  have le : ∀ j : K' ⊕ K → L.ι, LB.wchart L (Sum.elim φ' φ) j ≤
      LB.wchart L φ' (j ∘ Sum.inl) ⊓ LB.wchart L φ (j ∘ Sum.inr) := fun j y hy =>
    ⟨Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy (.inl k), Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy (.inr k)⟩
  { idx := fun j => (j ∘ Sum.inl, j ∘ Sum.inr)
    le := le
    g := fun y p q hp hq => by
      refine (gm_linComb L _ _ (𝟙 Y) y p q hp hq).trans (Eq.trans ?_
        (gm_div (LB.LinComb L φ ε) (LB.LinComb L φ' ε') (𝟙 Y) y (p ∘ Sum.inl, p ∘ Sum.inr) (q ∘ Sum.inl, q ∘ Sum.inr)
          ⟨le p hp, le q hq⟩).symm)
      refine Eq.trans ?_ (congrArg₂ (fun a b => a * b⁻¹) (gm_linComb L φ' ε' (𝟙 Y) y _ _ (le p hp).1 (le q hq).1)
        (gm_linComb L φ ε (𝟙 Y) y _ _ (le p hp).2 (le q hq).2)).symm
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib]
      rfl }
def chartFlat (L : LB X) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (ψ : K' → (Z ⟶ Y)) (δ : K' → ℤ) :
    ChartPull (LB.LinComb (LB.LinComb L φ ε) ψ δ)
      (LB.LinComb L (fun p : K' × K => ψ p.1 ≫ φ p.2) (fun p => ε p.2 * δ p.1)) (𝟙 Z) :=
  have le : ∀ j : K' → K → L.ι, LB.wchart (LB.LinComb L φ ε) ψ j ≤
      LB.wchart L (fun p : K' × K => ψ p.1 ≫ φ p.2) (fun p => j p.1 p.2) := fun j y hy =>
    Set.mem_iInter.2 fun p => Set.mem_iInter.1 (Set.mem_iInter.1 hy p.1) p.2
  { idx := fun j p => j p.1 p.2
    le := le
    g := fun y p q hp hq => by
      refine (gm_linComb (LB.LinComb L φ ε) ψ δ (𝟙 Z) y p q hp hq).trans (Eq.trans ?_
        (gm_linComb L _ _ (𝟙 Z) y _ _ (le p hp) (le q hq)).symm)
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun k _ => ?_
      refine (congrArg (· ^ δ k) (gm_linComb L φ ε (𝟙 Z ≫ ψ k) y (p k) (q k) (Set.mem_iInter.1 hp k)
        (Set.mem_iInter.1 hq k))).trans ?_
      simp only [← Finset.prod_zpow, zpow_mul, Category.assoc] }
end Classes
section Algebra
variable {A U : Type} [CommGroup A] [CommGroup U]
def diff₂ (m : A → U) (x y : A) : U := m (x * y) * (m x)⁻¹ * (m y)⁻¹ * m 1
def diff₃ (m : A → U) (x y z : A) : U :=
  m (x * y * z) * (m (x * y))⁻¹ * (m (x * z))⁻¹ * (m (y * z))⁻¹ * m x * m y * m z * (m 1)⁻¹
variable {m : A → U}
variable (hc : ∀ x y z, diff₃ m x y z = 1)
include hc
end Algebra
section Group
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B]
theorem psum_pre {T T' : Over S} (ρ : T' ⟶ T) {n : ℕ} (x : Fin n → (T ⟶ B)) (x' : Fin n → (T' ⟶ B))
    (hx : ∀ i, x' i = ρ ≫ x i) (I : Finset (Fin n)) : (psum B x' I).left = ρ.left ≫ (psum B x I).left := by
  obtain rfl : x' = fun i => ρ ≫ x i := funext hx
  exact congrArg (fun q : T' ⟶ B => q.left) (foldr_padd_pre ρ x _)
def chartSquare (L : LB B.left) {T T' : Over S} (ρ : T' ⟶ T) {a b : T ⟶ B} {a' b' : T' ⟶ B} (ha : a' = ρ ≫ a)
    (hb : b' = ρ ≫ b) : ChartPull (cubeLB B ![a', b'] L) (cubeLB B ![a, b] L) ρ.left :=
  chartPullSame L _ _ _ ρ.left fun I => psum_pre ρ ![a, b] ![a', b'] (fun i => by
    fin_cases i
    exacts [ha, hb]) I.down
end Group
section Main
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {M : LB B.left}
omit [IsCommMonObj B] in

def postHom (f : B ⟶ B) [IsMonHom f] (T : Over S) : (T ⟶ B) →* (T ⟶ B) :=
  MonoidHom.mk' (· ≫ f) fun x y => MonObj.mul_comp x y f
abbrev ptCls (M : LB B.left) (T : Over S) : (T ⟶ B) → PullClass M T.left := fun q => cls M q.left
def normCls (M : LB B.left) (w : B ⟶ B) {Y : Scheme.{0}} (ψ : Y ⟶ B.left) : PullClass M Y :=
  ∏ I : ULift.{0} (Finset (Fin 2)), cls M (ψ ≫ (psum B ![𝟙 B, w] I.down).left) ^ ((-1 : ℤ) ^ (2 - I.down.card))
end Main
end GlobalTheory.PrimNorm


