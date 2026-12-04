-- Prove2me | Definitions.hex_5c.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ResVq
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ResVq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:57:33.649002+00:00
-- url     : https://prove2.me/theorems/5cca1230-4ebf-545a-8138-29ef267e2ac1
-- title:
--   Res Vq
-- statement:
--   Definitions and structural lemmas for Res Vq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalSystemQuotients/ResVq.lean

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Pb.SubquotientResolution
open CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb.LsG
section Sub
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O]
  {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (ρ : O →+* k)
abbrev stF (m : ℕ) (𝒱 : Set X.Opens) : ObjectProperty (Thick (Wc.L l (B.schFn q) ρ m)) :=
  St (γ := Wc.pd l k m) (p := l) (q := q) (κ := (Wc.res l k m).comp ρ) FlatT 𝒱
abbrev ιS (m : ℕ) (𝒱 : Set X.Opens) : (stF q ρ m 𝒱).FullSubcategory ⥤ (fl l (B.schFn q) ρ m).FullSubcategory :=
  ObjectProperty.ιOfLE fun _ h => h.1
abbrev sV (m : ℕ) (𝒱 : Set X.Opens) : PDF (WittVector l k) (stF q ρ m 𝒱).FullSubcategory :=
  (thW l (B.schFn q) ρ m).res (stF q ρ m 𝒱).ι
def resV (m : ℕ) (𝒱 : Set X.Opens) :
    CH.Mor (CH.modF (sW l (B.schFn q) ρ m).A) (CH.modF (sV q ρ m 𝒱).A) (RingHom.id (WittVector l k)) where
  G := ιS q ρ m 𝒱
  τ _ := LinearMap.id
  nat _ _ := rfl
def resVq (m : ℕ) (𝒱 : Set X.Opens) (c : WittVector l k) :
    CH.Mor (sq (IdF.top (sW l (B.schFn q) ρ m).A) (IdF.span (sW l (B.schFn q) ρ m).A c))
      (sq (IdF.top (sV q ρ m 𝒱).A) (IdF.span (sV q ρ m 𝒱).A c)) (RingHom.id (WittVector l k)) where
  G := ιS q ρ m 𝒱
  τ _ := LinearMap.id
  nat _ _ := rfl
end Sub
section Gen
variable {R : Type} [CommRing R] {D D' : Type 1} [Category.{0} D] [Category.{0} D'] {Θ : PDF R D} {Θ' : PDF R D'}
  {P : ObjectProperty D} {P' : ObjectProperty D'}
def subQ {c : R} (m : QMor (Θ.res P.ι) (Θ'.res P'.ι) (IdF.span _ c)) (Q : ObjectProperty D) (Q' : ObjectProperty D')
    (hQ' : Q' ≤ P') (hG : ∀ T : Q'.FullSubcategory, Q (m.G.obj ⟨T.obj, hQ' _ T.property⟩).obj) :
    QMor (Θ.res Q.ι) (Θ'.res Q'.ι) (IdF.span _ c) where
  G := Q.lift (ObjectProperty.ιOfLE hQ' ⋙ m.G ⋙ P.ι) hG
  ρ T := m.ρ ⟨T.obj, hQ' _ T.property⟩
  inj _ := m.inj _
  nat φ x y h := m.nat ((ObjectProperty.ιOfLE hQ').map φ) x y h
  dp _ k x y hx hy h := m.dp _ k x y hx hy h
end Gen
end CrystallineSemistableComparison.Pb.SubquotientResolution
end


