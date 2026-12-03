-- Prove2me | Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T06:51:31.305628+00:00
-- url     : https://prove2.me/theorems/64e7a008-ee1c-5e5a-ade6-9641044eb2b3
-- title:
--   Has Basis Of Basis
-- statement:
--   Definitions and structural lemmas for Has Basis Of Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/HasBasisOfBasis.lean

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Theorems.hex_6d.hex_c2.Thm_GlobalTheory_IndivisibleSection_exists_pull_chart
import Theorems.hex_c1.hex_4e.Thm_GlobalTheory_IndivisibleSection_gs_scal
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GenericSectionBasis
section Calc
variable {F : Type} [CommRing F] {X Y Y' Z : Scheme.{0}} {n : ℕ}
def IsComb {M : LB Y} (p : Y ⟶ Sp F) (b : Fin n → LB.Sec M) (c : Fin n → F) (s : LB.Sec M) : Prop :=
  ∀ j, s.f j = ∑ i, resTop _ (scal p (c i)) * (b i).f j
def HasBasis (M : LB Y) (p : Y ⟶ Sp F) (n : ℕ) : Prop :=
  ∃ b : Fin n → LB.Sec M, ∀ s : LB.Sec M, ∃! c : Fin n → F, IsComb p b c s
theorem gs_comb {M : LB Y} (p : Y ⟶ Sp F) (b : Fin n → LB.Sec M) (c : Fin n → F) (r : Z ⟶ Y) (z : Z) (j : M.ι)
    (hz : r z ∈ M.U j) :
    gs r z (M.U j) (∑ i, resTop _ (scal p (c i)) * (b i).f j) =
      ∑ i, cst (r ≫ p) z (c i) * gs r z (M.U j) ((b i).f j) := by
  rw [gs_eq r z _ hz, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← gs_eq r z _ hz, gs_mul r z _ hz, GlobalTheory.IndivisibleSection.gs_scal p r z _ hz]
theorem HasBasis.transfer {A : LB Y'} {B : LB Y} (hA : A.IsLB) (hB : B.IsLB) (σ : Y' ⟶ Y) (τ : Y ⟶ Y')
    (h₁ : τ ≫ σ = 𝟙 Y) (p : Y ⟶ Sp F) (p' : Y' ⟶ Sp F) (hp : σ ≫ p = p')
    (u : ∀ (Z : Scheme.{0}) (_ : Z ⟶ Y') (z : Z), A.ι → B.ι → (Z.presheaf.stalk z)ˣ)
    (Rel : LB.Sec A → LB.Sec B → Prop)
    (hRel : ∀ s t, Rel s t → ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (a : A.ι) (b : B.ι), r z ∈ A.U a →
      (r ≫ σ) z ∈ B.U b → gs r z (A.U a) (s.f a) = (u Z r z a b).val * gs (r ≫ σ) z (B.U b) (t.f b))
    (hl : ∀ t, ∃ s, Rel s t) (hr : ∀ s, ∃ t, Rel s t) (H : HasBasis B p n) : HasBasis A p' n := by
  obtain ⟨β, hβ⟩ := H
  choose β' hβ' using fun i => hl (β i)
  refine ⟨β', fun s => ?_⟩
  obtain ⟨t, ht⟩ := hr s
  have key : ∀ c, IsComb p' β' c s ↔ IsComb p β c t := fun c => by
    constructor
    · intro h j
      refine fn_ext fun y hy => ?_
      obtain ⟨a, ha⟩ := exists_chart hA (τ y)
      have hy' : (τ ≫ σ) y ∈ B.U j := by rw [h₁]; exact hy
      have e := hRel s t ht Y τ y a j ha hy'
      rw [h a, gs_comb p' β' c τ y a ha] at e
      simp only [fun i => hRel _ _ (hβ' i) Y τ y a j ha hy', h₁] at e
      rw [gs_comb p β c (𝟙 Y) y j hy, ← (u Y τ y a j).mul_right_inj, ← e, Finset.mul_sum, ← hp,
        ← Category.assoc, h₁]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    · intro h a
      refine fn_ext fun y hy => ?_
      obtain ⟨j, hj⟩ := exists_chart hB (σ y)
      have hy' : (𝟙 Y' ≫ σ) y ∈ B.U j := hj
      rw [hRel s t ht Y' (𝟙 Y') y a j hy hy', h j, gs_comb p β c _ y j hy', gs_comb p' β' c (𝟙 Y') y a hy,
        Finset.mul_sum, ← hp, Category.assoc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hRel _ _ (hβ' i) Y' (𝟙 Y') y a j hy hy']
      exact mul_left_comm _ _ _
  simp only [key]
  exact hβ t
theorem exists_pull_gs {L : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
    (s : LB.Sec (LB.LinComb L φ ε)) (h : Y' ⟶ Y) (φ' : K → (Y' ⟶ X)) (e : ∀ k, h ≫ φ k = φ' k) :
    ∃ s' : LB.Sec (LB.LinComb L φ' ε), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (j : K → L.ι),
      r z ∈ LB.wchart L φ' j →
      gs r z (LB.wchart L φ' j) (s'.f j) = gs (r ≫ h) z (LB.wchart L φ j) (s.f j) := by
  obtain ⟨s', hs'⟩ := GlobalTheory.IndivisibleSection.exists_pull_chart s h φ' e
  refine ⟨s', fun Z r z j hz => ?_⟩
  have le : LB.wchart L φ' j ≤ h ⁻¹ᵁ LB.wchart L φ j := fun y hy => Set.mem_iInter.2 fun k => by
    have := Set.mem_iInter.1 hy k
    rw [← e] at this
    exact this
  rw [hs' j le]
  exact (gs_res r z le hz _).trans (gs_pull r h z _ (le hz) _)
theorem HasBasis.pull {L : LB X} (hL : L.IsLB) {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {φ' : K → (Y' ⟶ X)}
    {ε : K → ℤ} (σ : Y' ⟶ Y) (τ : Y ⟶ Y') (h₁ : τ ≫ σ = 𝟙 Y) (h₂ : σ ≫ τ = 𝟙 Y') (e : ∀ k, σ ≫ φ k = φ' k)
    (p : Y ⟶ Sp F) (p' : Y' ⟶ Sp F) (hp : σ ≫ p = p') (H : HasBasis (LB.LinComb L φ ε) p n) :
    HasBasis (LB.LinComb L φ' ε) p' n := by
  have e' : ∀ k, τ ≫ φ' k = φ k := fun k => by rw [← e, ← Category.assoc, h₁, Category.id_comp]
  have mem : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (b : K → L.ι), (r ≫ σ) z ∈ LB.wchart L φ b →
      r z ∈ LB.wchart L φ' b := fun Z r z b hb => Set.mem_iInter.2 fun k => by
    have := Set.mem_iInter.1 hb k
    rw [← e]
    exact this
  refine H.transfer (linComb_isLB L hL _ _) (linComb_isLB L hL _ _) σ τ h₁ p p' hp
    (fun Z r z a b => trF φ' ε r z a b) _ (fun _ _ h => h) (fun t => ?_) (fun s => ?_)
  · obtain ⟨s, hs⟩ := exists_pull_gs t σ φ' e
    exact ⟨s, fun Z r z a b ha hb => (sec_trans s r z ha (mem Z r z b hb)).trans
      (congrArg _ (hs Z r z b (mem Z r z b hb)))⟩
  · obtain ⟨t, ht⟩ := exists_pull_gs s τ φ e'
    refine ⟨t, fun Z r z a b ha hb => (sec_trans s r z ha (mem Z r z b hb)).trans (congrArg _ ?_)⟩
    refine Eq.trans ?_ (ht Z (r ≫ σ) z b hb).symm
    rw [Category.assoc, h₂, Category.comp_id]
end Calc
section Field
variable {F : Type} [Field F] (P : PolAV (Spec (CommRingCat.of F))) (k : ℕ)
end Field
end GlobalTheory.GenericSectionBasis


