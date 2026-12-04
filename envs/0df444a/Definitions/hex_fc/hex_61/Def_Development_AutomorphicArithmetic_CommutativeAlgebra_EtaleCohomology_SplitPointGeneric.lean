-- Prove2me | Definitions.hex_fc.hex_61.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitPointGeneric
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitPointGeneric
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:59:26.703253+00:00
-- url     : https://prove2.me/theorems/fc619ca6-2776-5687-b1bb-a6e29ff90226
-- title:
--   Split Point Generic
-- statement:
--   Definitions and structural lemmas for Split Point Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/SplitPointGeneric.lean

import Definitions.hex_19.hex_4b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrystallineComparison
import Definitions.hex_b1.hex_d3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFactsAlt
import Definitions.hex_38.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_LiftIntegral
import Definitions.hex_22.hex_8c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitOnSpec
import Definitions.hex_bb.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitsOfSplitOn
import Theorems.hex_24.hex_da.Thm_CrystallineSemistableComparison_RL_split_pt
import Theorems.hex_cb.hex_48.Thm_CrystallineSemistableComparison_RL_u_tf
import Theorems.hex_53.hex_f3.Thm_GroundTheory_PAdicHodge_IsAdicSum_unique
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_cc.hex_e3.Thm_UpperTheory_Ru_crystallineComparison_splitRules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison
section Act
variable {l : ℕ} {Y : Scheme.{0}} {J : Type} {T : J → Corr l Y} (D : WDat l T)
lemma unit_away (U : Type) [CommRing U] :
    IsUnit ((l : ℕ) : Γ(Spec (CommRingCat.of (Localization.Away (l : U))), ⊤)) := by
  have hunit : IsUnit ((l : ℕ) : Localization.Away (l : U)) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (l : U)) (l : U)
    simpa using this
  have := hunit.map (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (l : U)))).inv.hom
  rwa [map_natCast] at this
lemma split_point_generic {U : Type} [CommRing U] (w : Spec (CommRingCat.of U) ⟶ D.W) (j : J) :
    SplitOn (T j).p (awayPt l U ≫ w ≫ D.π) fun i => awayPt l U ≫ w ≫ D.s j i := by
  have h := D.gen _ (awayPt l U ≫ w) (unit_away U) j
  simp only [Category.assoc] at h
  exact h
lemma split_pt {U : Type} [CommRing U] (w : Spec (CommRingCat.of U) ⟶ D.W)
    (σ : ∀ j, Equiv.Perm (Fin (T j).d)) (j : J) :
    SplitOn (T j).p (awayPt l U ≫ w ≫ D.π) fun i => awayPt l U ≫ w ≫ D.s j (σ j i) :=
  (splitRules.1 _ _ (𝟙 _) _ (split_point_generic D w j)).2 (σ j)
lemma act_ex {U : Type} [CommRing U] (hl : (l : U) ∈ nonZeroDivisors U)
    (w : Spec (CommRingCat.of U) ⟶ D.W) (σ : ∀ j, Equiv.Perm (Fin (T j).d)) :
    ∃! w₁ : Spec (CommRingCat.of U) ⟶ D.W, w₁ ≫ D.π = w ≫ D.π ∧ ∀ j i, w₁ ≫ D.s j i = w ≫ D.s j (σ j i) :=
  D.univ U hl (w ≫ D.π) (fun j i => w ≫ D.s j (σ j i)) (fun j i => by rw [Category.assoc, D.hs])
    (fun j => split_pt D w σ j)
def act {U : Type} [CommRing U] (hl : (l : U) ∈ nonZeroDivisors U)
    (w : Spec (CommRingCat.of U) ⟶ D.W) (σ : ∀ j, Equiv.Perm (Fin (T j).d)) :
    Spec (CommRingCat.of U) ⟶ D.W := (act_ex D hl w σ).exists.choose
lemma act_spec {U : Type} [CommRing U] (hl : (l : U) ∈ nonZeroDivisors U)
    (w : Spec (CommRingCat.of U) ⟶ D.W) (σ : ∀ j, Equiv.Perm (Fin (T j).d)) :
    act D hl w σ ≫ D.π = w ≫ D.π ∧ ∀ j i, act D hl w σ ≫ D.s j i = w ≫ D.s j (σ j i) :=
  (act_ex D hl w σ).exists.choose_spec
lemma act_eq {U : Type} [CommRing U] (hl : (l : U) ∈ nonZeroDivisors U)
    (w w₁ : Spec (CommRingCat.of U) ⟶ D.W) (σ : ∀ j, Equiv.Perm (Fin (T j).d))
    (h₁ : w₁ ≫ D.π = w ≫ D.π) (h₂ : ∀ j i, w₁ ≫ D.s j i = w ≫ D.s j (σ j i)) :
    act D hl w σ = w₁ :=
  (act_ex D hl w σ).unique (act_spec D hl w σ) ⟨h₁, h₂⟩
end Act
section Idem
variable {R : Type} [CommRing R]
end Idem
variable {l : ℕ} [Fact l.Prime]
variable {O : Type} [CommRing O] {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of O)} {J : Type}
  {T : J → Corr l Y}
def gAct (κ : O →+* OC l) (D : WDat l T) (σ : ∀ j, Equiv.Perm (Fin (T j).d)) :
    PX (D.π ≫ q) κ ⟶ PX (D.π ≫ q) κ where
  app A := TypeCat.ofHom fun w => ⟨act D (RL.u_tf A).1 w.1 σ, by
    rw [← Category.assoc, (act_spec D (RL.u_tf A).1 w.1 σ).1, Category.assoc]
    exact w.2⟩
  naturality A B f := by
    ext w
    refine Subtype.ext ?_
    change act D (RL.u_tf B).1 (Spec.map (CommRingCat.ofHom (PAlg.mapU f)) ≫ w.1) σ =
      Spec.map (CommRingCat.ofHom (PAlg.mapU f)) ≫ act D (RL.u_tf A).1 w.1 σ
    refine act_eq D _ _ _ σ ?_ fun j i => ?_
    · rw [Category.assoc, (act_spec D (RL.u_tf A).1 w.1 σ).1, Category.assoc]
    · rw [Category.assoc, (act_spec D (RL.u_tf A).1 w.1 σ).2, Category.assoc]
end UpperTheory.Ru.crystallineComparison


