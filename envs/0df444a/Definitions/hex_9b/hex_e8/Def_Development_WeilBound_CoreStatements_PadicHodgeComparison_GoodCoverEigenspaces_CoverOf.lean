-- Prove2me | Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CoverOf
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CoverOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T17:50:19.521161+00:00
-- url     : https://prove2.me/theorems/9be86c7f-84be-54cf-8491-a8e71fe4ce6a
-- title:
--   Cover Of
-- statement:
--   Definitions and structural lemmas for Cover Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CoverOf.lean

import Definitions.hex_0f.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_LocalHodgeTateComplexTower
import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalV GlobalTheory.HTLink GlobalTheory.HodgeCoh GlobalTheory.EtC GlobalTheory.Pst
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
variable {l : ℕ} [Fact l.Prime]
def GoodModel {K : FinExt l} {X : Scheme.{0}} (q : X ⟶ Sp ↥K.1) (M : CrystallineSemistableComparison.Model l K.1) : Prop :=
  M.Sm ∧ (∃ d, SmoothOfRelativeDimension d M.p) ∧ ∃ e : M.gen ≅ X, e.hom ≫ q = M.q
def HasGoodCovers {K : FinExt l} (H : HTower ↥K.1) {J : Type} (ι : J → H.Γ) : Prop :=
  ∃ (MZ : CrystallineSemistableComparison.Model l K.1) (eZ : MZ.gen ≅ H.Z), GoodModel H.q MZ ∧ eZ.hom ≫ H.q = MZ.q ∧ ∀ j, ∃ (W : Scheme.{0})
    (c : W ⟶ H.Z) (G : Type) (_ : Group G) (_ : Finite G) (a : G → (W ⟶ W)) (I : Type) (_ : Fintype I) (σ : I → (W ⟶ H.Y (ι j))),
    IsGalois c G a ∧ Splits (H.s (ι j)) c σ ∧ ∃ (MW : CrystallineSemistableComparison.Model l K.1) (eW : MW.gen ≅ W), GoodModel (c ≫ H.q) MW ∧
      (∃ (uc : MW.X ⟶ MZ.X) (hu : uc ≫ MZ.p = MW.p), CrystallineSemistableComparison.Model.genMap uc hu ≫ eZ.hom = eW.hom ≫ c) ∧
      ∀ i, ∃ (ui : MW.X ⟶ MZ.X) (hu : ui ≫ MZ.p = MW.p), CrystallineSemistableComparison.Model.genMap ui hu ≫ eZ.hom = eW.hom ≫ σ i ≫ H.t (ι j)
def CoverOf : Prop :=
  CrystallineSemistableComparison.HTSpecB.HTSpecGood → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (H : HTower ↥K.1) {J : Type} (ι : J → H.Γ),
    HasGoodCovers H ι → ∀ n, HTCover H ι n
end PositivityTheory.AutomorphicGaloisHodgeTate.G8


