-- Prove2me | Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_HeckeCl
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_HeckeCl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:45.852979+00:00
-- url     : https://prove2.me/theorems/e207b2f0-3829-5f06-a3a6-9d8222fc3c39
-- title:
--   Hecke Cl
-- statement:
--   Definitions and structural lemmas for Hecke Cl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/HeckeCl.lean

import Mathlib
import Definitions.hex_a2.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitsBasic
import Definitions.hex_b5.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_LocFacts
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_cb.hex_f6.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux1__94f92b22043b
import Theorems.hex_d9.hex_12.Thm_P2M_UpperTheory_Reformulated_B_Qh34_aux2__09dfafc3a222
import Theorems.hex_fd.hex_39.Thm_P2M_UpperTheory_Reformulated_B_Qh34_infiniteTrace_algebraMap__e3e49869e150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_fe.hex_fd.Thm_P2M_UpperTheory_Reformulated_B_Qp7_summable_absNorm_rpow_inv__1131da3fa2ce
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_dc.hex_95.Thm_P2M_UpperTheory_Reformulated_B_RightCosetSpaceCompact_exists_isCompact_subset_mk_image__602cb71fd151
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison UpperTheory.Gal.G3
open UpperTheory.Gal.Int.Geo (FEt Cover gen)
namespace UpperTheory.Gal.crystallineComparison.Br
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {L : Type} [Field L] {H : HTower K} {θ : H.Γ → L}
def mdl (C : Cover H θ (OK l K)) : Model l K := ⟨C.Y, C.p⟩
def inTot (M : Model l K) (j : ℕ) : M.V j →ₗ[ℚ_[l]] Htot l M.spc :=
  DirectSum.lof ℚ_[l] ℤ (fun n : ℤ => HQ l M.spc n 0) (j : ℤ)
def piTot (C : Cover H θ (OK l K)) : Htot l (mdl C).spc →ₗ[ℚ_[l]] Htot l (sch.obj (H.geomZ (PadicAlgCl l))) :=
  (etG l K (PadicAlgCl l)).pull (piK C) (piK_snd C)
def GenFEt : Prop := ∀ (l : ℕ) (O k : Type) [CommRing O] [Field k] [Algebra O k], (l : k) ≠ 0 → ∀ {Y : Scheme.{0}} (p : Y ⟶ sp O)
  (T : Corr l Y), FEt (bcMap (gen O k) T.p (rfl : T.p ≫ p = _)) T.d
def TrTot : Prop := ∀ (l : ℕ) [Fact l.Prime] {B Z Y : Scheme.{0}} (p : Z ⟶ B) (q : Y ⟶ B) (s : Y ⟶ Z)
  (tr : ∀ n : ℤ, HQ l (sch.obj Y) n 0 →ₗ[ℚ_[l]] HQ l (sch.obj Z) n 0), (∀ n, (etn l B n 0).IsTr p q s (tr n)) →
  (et l B).IsTr p q s (DirectSum.lmap tr)
def TrBc : Prop := ∀ {B B' : Scheme.{0}} {R : Type} [Field R] (T : Th.{1} B R) (g : B ⟶ B') {Z Y : Scheme.{0}} (p : Z ⟶ B') (q : Y ⟶ B')
  (s : Y ⟶ Z) [IsFinite s] [Etale s] (hs : s ≫ p = q) (tr), T.IsTr (pullback.snd p g) (pullback.snd q g) (bcMap g s hs) tr → (T.bc g).IsTr p q s tr
def TrPush : Prop := ∀ (l : ℕ) [Fact l.Prime] {B Z Y : Scheme.{0}} (p : Z ⟶ B) (q : Y ⟶ B) (s : Y ⟶ Z), s ≫ p = q → ∀ (n : ℤ)
  (tr : HQ l (sch.obj Y) n 0 →ₗ[ℚ_[l]] HQ l (sch.obj Z) n 0), (etn l B n 0).IsTr p q s tr → LateralTheory.EtaleTrace.IsPush l s n tr
def HeckeCl : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (L : Type) [Field L] (H : HTower K)
  (θ : H.Γ → L) (C : Cover H θ (OK l K)) (T : Corr l C.Y) (hr : T.r ≫ C.p = T.p ≫ C.p) (γ : H.Γ) (m d : ℕ), FEt (H.s γ) d →
  C.Lies γ T.p T.r m → ∃ A : ∀ j : ℕ, (mdl C).V j →ₗ[ℚ_[l]] (mdl C).V j, ∀ j, IsHk (mdl C) T hr j (A j) ∧
    ∀ v, hop l H (PadicAlgCl l) γ (piTot C (inTot (mdl C) j v)) = (m : ℚ_[l]) • piTot C (inTot (mdl C) j (A j v))
end UpperTheory.Gal.crystallineComparison.Br


