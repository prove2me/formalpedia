-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.Di.Steps.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:37:32.532427+00:00
-- url     : https://prove2.me/submissions/743c1245-013c-47c8-925f-94047a71af2d

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_7f.hex_82.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_UntwZero
import Theorems.hex_88.hex_f6.Thm_UpperTheory_Gal_KunnethLefschetz_Di_neg_sub
import Theorems.hex_fe.hex_e1.Thm_UpperTheory_Gal_KunnethLefschetz_Di_pull_untw
import Theorems.hex_5e.hex_38.Thm_UpperTheory_Gal_KunnethLefschetz_Di_untw_zero
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_aa.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_pow
import Theorems.hex_39.hex_5b.Thm_GroundTheory_PAdicHodge_Moves_pow
import Theorems.hex_67.hex_04.Thm_LateralTheory_EtaleTrace_LPdCut_unit_of
import Theorems.hex_43.hex_8e.Thm_LateralTheory_EtaleTrace_LRingPf_pb_tmul
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.Di
namespace UpperTheory.Gal.KunnethLefschetz.Di
namespace Steps
theorem _root_.solution (H : Steps) (hI : In) (hQ : QDiag) (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k]
    (hl : (l : k) ≠ 0) (d : ℕ) (hd : 1 ≤ d) {X P W : Scheme.{0}} (p : X ⟶ S k) (p₁ p₂ : P ⟶ X) (Δ : X ⟶ P)
    (hP : IsPullback p₁ p₂ p p) (h₁ : Δ ≫ p₁ = 𝟙 _) (h₂ : Δ ≫ p₂ = 𝟙 _) (hp : SP (d + 1) p) (hpr : IsProj p) (π : W ⟶ P)
    (hπ : IsProper π) (D : CrystallineSemistableComparison.E.LineData W) (hB : Nonempty (Blow (p₁ ≫ p) Δ π D (d + 1)))
    (ζ : ∀ n, Prim (l ^ n) Γ(S k, ⊤)) (x : ∀ n, Ht (l ^ n) (sch.obj W) 2 1) (hx : ∀ n, IsFirstChernClassOfLineBundle (l ^ n) D (x n))
    (v : Hl l (sch.obj W) 2 0)
    (hv : ∀ n, v.1 n = Di.untw (l ^ n) (x n) (rootClass (-1) ((ζ n).map (π ≫ p₁ ≫ p).appTop.hom))) :
    DiagL l d p₁ p₂ π v := by
  have hR := H.ring hI l
  have hlX : IsUnit (l : Γ(X, ⊤)) := LPdCut.unit_of p (isUnit_iff_ne_zero.2 hl)
  have hs := hp.2
  have hs1 : SmoothOfRelativeDimension (d + 1) p₁ :=
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange.{0} (d + 1)
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (d + 1)) hP.flip hs
  have hpb := IsPullback.of_hasPullback π Δ
  obtain ⟨hi, hr⟩ := H.blowE k (p₁ ≫ p) Δ π D d (d + 1) hB inferInstance hπ _ _ hpb
  have hcl := hi.cl
  let U : W.Opens := ⟨(Set.range (pullback.fst π Δ))ᶜ, (pullback.fst π Δ).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hU : Off (pullback.fst π Δ) U := rfl
  have hE : ∀ n, PBT (l ^ n) (d + 1) (pullback.snd π Δ) (pull _ (sch.map (pullback.fst π Δ)) _ 2 (x n)) ∧
      pull _ (sch.map U.ι) _ 2 (x n) = 0 := fun n => by
    have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    obtain ⟨L, hL, hxL⟩ := hx n
    have h := H.pbe hI (l ^ n) k (by rw [Nat.cast_pow]; exact (IsUnit.mk0 _ hl).pow _) (p₁ ≫ p) Δ π D (d + 1) hB _ _ hpb
      L hL (x n) hxL
    exact ⟨h.1, h.2 U hU⟩
  have hcomp : pullback.fst π Δ ≫ π ≫ p₁ ≫ p = pullback.snd π Δ ≫ p := by
    rw [pullback.condition_assoc, reassoc_of% h₁]
  have h0 : pb l U.ι 2 (toV v) = 0 := by
    have : pullHl l (sch.map U.ι) 2 0 v = 0 := Subtype.ext (funext fun n => by
      have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
      change pull _ (sch.map U.ι) _ 2 (v.1 n) = 0
      rw [hv n, pull_untw hI, (hE n).2, untw_zero])
    rw [LRingPf.pb_tmul, this, TensorProduct.tmul_zero]
  have hPB : PBQ l (pullback.snd π Δ) (pb l (pullback.fst π Δ) 2 (toV v)) := by
    rw [LRingPf.pb_tmul]
    refine H.pbq l hR (neg_sub hI l) (d + 1) (by omega) _ hlX _ (H.lim hI l hR (d + 1) _ hlX _ fun n => ?_)
    have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    have h := H.untw hI H.rootNat H.powRoot (l ^ n) (d + 1) _ ((ζ n).map p.appTop.hom) _ (hE n).1
    have e : ((ζ n).map p.appTop.hom).map (pullback.snd π Δ).appTop.hom =
        ((ζ n).map (π ≫ p₁ ≫ p).appTop.hom).map (pullback.fst π Δ).appTop.hom := Subtype.ext (by
      change (p.appTop ≫ (pullback.snd π Δ).appTop).hom (ζ n).1 = ((π ≫ p₁ ≫ p).appTop ≫ (pullback.fst π Δ).appTop).hom (ζ n).1
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hcomp])
    rw [e, ← H.rootNat, ← pull_untw hI, ← hv n] at h
    exact h
  exact H.clear hI l hR d p₁ p₂ π hlX v
    (H.sq hQ l k hl hR d p p₁ p₂ Δ hP h₁ h₂ hp hpr π _ _ _ hpb hi hr U hU _ h0 hPB)
end Steps
end UpperTheory.Gal.KunnethLefschetz.Di
