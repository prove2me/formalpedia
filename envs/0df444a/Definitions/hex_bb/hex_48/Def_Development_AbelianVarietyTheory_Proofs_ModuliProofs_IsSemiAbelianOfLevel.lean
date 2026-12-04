-- Prove2me | Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T12:35:46.592962+00:00
-- url     : https://prove2.me/theorems/bb482ded-3da4-50cf-ba96-9d0057b94072
-- title:
--   Is Semi Abelian Of Level
-- statement:
--   Definitions and structural lemmas for Is Semi Abelian Of Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsSemiAbelianOfLevel.lean

import Mathlib
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_AlgebraLevelSetting
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianAndTqOfIsGt
import Definitions.hex_f6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MumfordTowerRepWtMulAdd
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_98.hex_df.Thm_GlobalTheory_TrivDescentCompare_comp_of_eq
import Theorems.hex_d5.hex_24.Thm_GlobalTheory_TrivDescentCompare_connected
import Theorems.hex_2e.hex_ff.Thm_GlobalTheory_TrivDescentCompare_cpMap_unique
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_d6.hex_97.Thm_GlobalTheory_UU_TowerEx_toBase_mul
import Theorems.hex_48.hex_5f.Thm_GlobalTheory_UU_isCPMap_comp_cancel
import Theorems.hex_15.hex_8c.Thm_GlobalTheory_even_cubic_unit_eq_one
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UniformizationSetting
section Weights
variable {S A Y₁ Y₂ : Scheme.{0}} {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X] {i : splitTorus S X ⟶ G}
  {L : LB A}
end Weights
section Packages
variable {S S' S'' : Scheme.{0}} {G : Over S} {G' : Over S'} {G'' : Over S''} [GrpObj G] [IsCommMonObj G] [GrpObj G']
  [IsCommMonObj G'] [GrpObj G''] [IsCommMonObj G''] {X : Type} [AddCommGroup X]
theorem cp_unique [ConnectedSpace S'] [Module.Free ℤ X] [Module.Finite ℤ X] (Q : TQ G' X) {P' : CP G'} {P : CP G}
    {f : S' ⟶ S} {F : G'.left ⟶ G.left} {hw : F ≫ G.hom = G'.hom ≫ f} {w₁ w₂ : LB.Iso P'.L.L (P.L.L.pull F)}
    (h₁ : IsCPMap P' P f F hw w₁) (h₂ : IsCPMap P' P f F hw w₂) : w₁ = w₂ :=
  have := TrivDescentCompare.connected Q
  TrivDescentCompare.cpMap_unique (fun u hu => even_cubic_unit_eq_one globalFns_holds S' X G' Q u hu) h₁ h₂
variable {P : CP G} {P' : CP G'} {P'' : CP G''} {f : S' ⟶ S} {f' : S'' ⟶ S'} {f'' : S'' ⟶ S}
  {F : G'.left ⟶ G.left} {F' : G''.left ⟶ G'.left} {F'' : G''.left ⟶ G.left} {hw : F ≫ G.hom = G'.hom ≫ f}
theorem comp_of_eq {hw' : F' ≫ G'.hom = G''.hom ≫ f'} (hw'' : F'' ≫ G.hom = G''.hom ≫ f'') (ef : f' ≫ f = f'')
    (eF : F' ≫ F = F'') {w : LB.Iso P'.L.L (P.L.L.pull F)} {w' : LB.Iso P''.L.L (P'.L.L.pull F')}
    (h : IsCPMap P' P f F hw w) (h' : IsCPMap P'' P' f' F' hw' w') :
    ∃ w'', IsCPMap P'' P f'' F'' hw'' w'' ∧ ∀ (Y : Scheme.{0}) (r : Y ⟶ G''.left) (y : Y) (j : P.L.L.ι) (i : P'.L.L.ι)
      (k : P''.L.L.ι), F'' (r y) ∈ P.L.L.U j → F' (r y) ∈ P'.L.L.U i → r y ∈ P''.L.L.U k →
      gw w'' r y j k = gw w (r ≫ F') y j i * gw w' r y i k := by
  subst ef eF
  obtain ⟨w'', T, H⟩ := h.exists_comp h' hw''
  exact ⟨w'', H, T⟩
theorem cancel_of_eq {hw'' : F'' ≫ G.hom = G''.hom ≫ f''} (hF : IsGrpPullback G'' G' f' F') (ef : f' ≫ f = f'')
    (eF : F' ≫ F = F'') {w : LB.Iso P'.L.L (P.L.L.pull F)} {w'' : LB.Iso P''.L.L (P.L.L.pull F'')}
    (h : IsCPMap P' P f F hw w) (h'' : IsCPMap P'' P f'' F'' hw'' w'') :
    ∃ w', IsCPMap P'' P' f' F' hF.1.w w' ∧ ∀ (Y : Scheme.{0}) (r : Y ⟶ G''.left) (y : Y) (j : P.L.L.ι) (i : P'.L.L.ι)
      (k : P''.L.L.ι), F'' (r y) ∈ P.L.L.U j → F' (r y) ∈ P'.L.L.U i → r y ∈ P''.L.L.U k →
      gw w'' r y j k = gw w (r ≫ F') y j i * gw w' r y i k := by
  subst ef eF
  exact (isCPMap_comp_cancel S S' S'' f f' G G' G'' P P' P'' F hw w F' hF.1.w hw'' h).2
    (TowerEx.toBase_mul hF _) w'' h''
end Packages
section Triv
variable {S S' : Scheme.{0}} {G : Over S} {G' H : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  [GrpObj H] {P : CP G} {P' : CP G'} {f : S' ⟶ S} {F : G'.left ⟶ G.left} {hw : F ≫ G.hom = G'.hom ≫ f}
  {w : LB.Iso P'.L.L (P.L.L.pull F)} {i : H ⟶ G'}
variable {S'' : Scheme.{0}} {X : Type} [AddCommGroup X]
end Triv
section Levels
variable {S S₁ S₂ : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : CP G} {X : Type} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {f₁ : S₁ ⟶ S} {f₂ : S₂ ⟶ S}
  {G₁ : Over S₁} [GrpObj G₁] [IsCommMonObj G₁] {F₁ : G₁.left ⟶ G.left} {h₁ : F₁ ≫ G.hom = G₁.hom ≫ f₁}
  {G₂ : Over S₂} [GrpObj G₂] [IsCommMonObj G₂] {F₂ : G₂.left ⟶ G.left} {h₂ : F₂ ≫ G.hom = G₂.hom ≫ f₂}
  [ConnectedSpace S₁] {L₁ : Level P X f₁ G₁ F₁ h₁} {L₂ : Level P X f₂ G₂ F₂ h₂} {t : S₁ ⟶ S₂} {m : G₁.left ⟶ G₂.left}
def mkStep (hm : IsGrpPullback G₁ G₂ t m) (ef : t ≫ f₂ = f₁) (eF : m ≫ F₂ = F₁)
    (tor : TorusCompat t m L₁.Q.i L₂.Q.i) (β : L₁.Q.B.left ⟶ L₂.Q.B.left) (hβ : IsCPPullback L₁.D.M L₂.D.M t β)
    (hq : L₁.Q.q.left ≫ β = m ≫ L₂.Q.q.left) : Step L₁ L₂ t m where
  torus := tor
  β := β
  β_pull := hβ.1
  q_β := hq
  u := hβ.2.choose
  u_map := hβ.2.choose_spec
  compat Z x z l k₁ k₂ j₁ j₂ hl hk₁ hk₂ hj₁ hj₂ := by
    have w : (L₁.Q.q.left ≫ β) ≫ L₂.Q.B.hom = G₁.hom ≫ t := by
      rw [Category.assoc, hβ.1.1.w, ← Category.assoc, Over.w]
    obtain ⟨a, ha, va⟩ := cancel_of_eq hm ef eF L₂.v_map L₁.v_map
    obtain ⟨b, hb, vb⟩ := comp_of_eq w (Category.comp_id t) hq.symm L₂.D.map ha
    obtain ⟨c, hc, vc⟩ := comp_of_eq w (Category.id_comp t) rfl hβ.2.choose_spec L₁.D.map
    obtain rfl := cp_unique L₁.Q hb hc
    rw [← vc Z x z j₂ j₁ k₁ hj₂ hj₁ hk₁, vb Z x z j₂ k₂ k₁ hj₂ hk₂ hk₁, va Z x z l k₂ k₁ hl hk₂ hk₁]
    ac_rfl
variable {B : Over S} [GrpObj B] [IsCommMonObj B] {M : CP B}
end Levels
end GlobalTheory.UniformizationSetting
end


