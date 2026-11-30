-- Prove2me | Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:16:23.43235+00:00
-- url     : https://prove2.me/theorems/761ddecd-9809-5374-bb6d-0a792d1c5f79
-- title:
--   Restriction Eq Zero Iff Mem Vanishing Filtration
-- statement:
--   Definitions and structural lemmas for Restriction Eq Zero Iff Mem Vanishing Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
section Generic
variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] (s : R)
variable (L : Type*) [CommRing L] [Algebra R L] [IsLocalization.Away s L] [Algebra K L] [IsScalarTower K R L]
def frMap (k : ℕ) : R →ₗ[K] L :=
  (LinearMap.mulRight K ((IsLocalization.Away.invSelf s : L) ^ k)) ∘ₗ (IsScalarTower.toAlgHom K R L).toLinearMap
theorem frMap_apply (k : ℕ) (g : R) :
    frMap (K := K) s L k g = algebraMap R L g * (IsLocalization.Away.invSelf s : L) ^ k := rfl
theorem frMap_pow_mul (k m : ℕ) (g : R) : frMap (K := K) s L (k + m) (s ^ m * g) = frMap (K := K) s L k g := by
  have h : algebraMap R L s * (IsLocalization.Away.invSelf s : L) = 1 := IsLocalization.Away.mul_invSelf s
  rw [frMap_apply, frMap_apply, map_mul, map_pow, pow_add]
  calc algebraMap R L s ^ m * algebraMap R L g * ((IsLocalization.Away.invSelf s : L) ^ k *
        (IsLocalization.Away.invSelf s : L) ^ m)
      = (algebraMap R L s * (IsLocalization.Away.invSelf s : L)) ^ m *
        (algebraMap R L g * (IsLocalization.Away.invSelf s : L) ^ k) := by rw [mul_pow]; ring
    _ = _ := by rw [h, one_pow, one_mul]
theorem frMap_mul (k l : ℕ) (g g' : R) :
    frMap (K := K) s L k g * frMap (K := K) s L l g' = frMap (K := K) s L (k + l) (g * g') := by
  simp only [frMap_apply, map_mul, pow_add]; ring
def frSpan (V : ℕ → Submodule K R) : Submodule K L :=
  Submodule.span K {x | ∃ k : ℕ, ∃ g ∈ V k, x = algebraMap R L g * (IsLocalization.Away.invSelf s : L) ^ k}
variable {s}
theorem frMap_mem_frSpan {V : ℕ → Submodule K R} {k : ℕ} {g : R} (hg : g ∈ V k) :
    frMap (K := K) s L k g ∈ frSpan s L V :=
  Submodule.subset_span ⟨k, g, hg, rfl⟩
theorem mem_frSpan {V : ℕ → Submodule K R} (hV : ∀ k, ∀ g ∈ V k, s * g ∈ V (k + 1)) {x : L} :
    x ∈ frSpan s L V ↔ ∃ k : ℕ, ∃ g ∈ V k, x = frMap (K := K) s L k g := by
  have hV' : ∀ m k, ∀ g ∈ V k, s ^ m * g ∈ V (k + m) := by
    intro m
    induction m with
    | zero => intro k g hg; simpa using hg
    | succ m ih =>
      intro k g hg
      rw [pow_succ', mul_assoc, ← add_assoc]
      exact hV _ _ (ih k g hg)
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, 0, Submodule.zero_mem _, (map_zero _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, g, hg, rfl⟩ := hx
      obtain ⟨l, g', hg', rfl⟩ := hy
      refine ⟨k + l, s ^ l * g + s ^ k * g', Submodule.add_mem _ (hV' l k g hg) ?_, ?_⟩
      · rw [add_comm k l]; exact hV' k l g' hg'
      · rw [map_add, frMap_pow_mul, add_comm k l, frMap_pow_mul]
    | smul a x _ hx =>
      obtain ⟨k, g, hg, rfl⟩ := hx
      exact ⟨k, a • g, Submodule.smul_mem _ _ hg, (map_smul _ _ _).symm⟩
  · rintro ⟨k, g, hg, rfl⟩
    exact frMap_mem_frSpan L hg
theorem frSpan_mul_le {V V' V'' : ℕ → Submodule K R} (h : ∀ k l, ∀ g ∈ V k, ∀ g' ∈ V' l, g * g' ∈ V'' (k + l)) :
    frSpan s L V * frSpan s L V' ≤ frSpan s L V'' := by
  unfold frSpan
  rw [Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨k, g, hg, rfl⟩, _, ⟨l, g', hg', rfl⟩, rfl⟩
  exact ⟨k + l, g * g', h k l g hg g' hg', frMap_mul (K := K) s L k l g g'⟩
theorem quot_isScalarTower {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] (I : Ideal A) :
    IsScalarTower A (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) := inferInstance
end Generic
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
def wt0 (D : D7) (j : ℕ) : WeightFamilies.Wt D j := wscalar D j 0 ⟨0, rfl⟩
theorem addL_zero (u wL : WeightFamilies.Wt D j) : addL u wL 0 = u := by
  obtain ⟨a, b, _, _, n, _⟩ := u
  simp [addL, wadd, wsmul]
theorem add_zero_weight_one_eq (wL : WeightFamilies.Wt D j) : addL (wt0 D j) wL 1 = wL := by
  obtain ⟨a, b, _, _, n, _⟩ := wL
  simp [addL, wadd, wsmul, wt0, wscalar]
theorem wadd_addL_addL (u u' wL : WeightFamilies.Wt D j) (k l : ℕ) :
    wadd (addL u wL k) (addL u' wL l) = addL (wadd u u') wL (k + l) := by
  unfold addL wadd wsmul
  simp only [WeightFamilies.Wt.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext τ i; ring
  · funext τ i; ring
  · ring
theorem zero_weight_add (u : WeightFamilies.Wt D j) : wadd (wt0 D j) u = u := by
  obtain ⟨a, b, _, _, n, _⟩ := u
  simp [wadd, wt0, wscalar]
section
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
def Lw : Type := Localization.Away (sec X la w 0)
instance Lw.commRing : CommRing (Lw X la w) := inferInstanceAs (CommRing (Localization.Away (sec X la w 0)))
instance Lw.algRp : Algebra (Rp X la N) (Lw X la w) :=
  inferInstanceAs (Algebra (Rp X la N) (Localization.Away (sec X la w 0)))
instance Lw.isLoc : IsLocalization.Away (sec X la w 0) (Lw X la w) :=
  inferInstanceAs (IsLocalization.Away (sec X la w 0) (Localization.Away (sec X la w 0)))
instance Lw.algKp : Algebra (Kp X la N) (Lw X la w) :=
  inferInstanceAs (Algebra (Kp X la N) (Localization.Away (sec X la w 0)))
instance Lw.towKp : IsScalarTower (Kp X la N) (Rp X la N) (Lw X la w) :=
  inferInstanceAs (IsScalarTower (Kp X la N) (Rp X la N) (Localization.Away (sec X la w 0)))
instance Lw.algOp : Algebra (Op X la N) (Lw X la w) :=
  inferInstanceAs (Algebra (Op X la N) (Localization.Away (sec X la w 0)))
instance Lw.towOpRp : IsScalarTower (Op X la N) (Rp X la N) (Lw X la w) :=
  inferInstanceAs (IsScalarTower (Op X la N) (Rp X la N) (Localization.Away (sec X la w 0)))
instance Lw.towOpKp : IsScalarTower (Op X la N) (Kp X la N) (Lw X la w) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply (Op X la N) (Rp X la N) (Lw X la w),
      IsScalarTower.algebraMap_apply (Op X la N) (Kp X la N) (Rp X la N),
      ← IsScalarTower.algebraMap_apply (Kp X la N) (Rp X la N) (Lw X la w)]
def w0inv : Lw X la w := IsLocalization.Away.invSelf (sec X la w 0)
theorem section_mul_inverse_eq_one : algebraMap (Rp X la N) (Lw X la w) (sec X la w 0) * w0inv X la w = 1 :=
  IsLocalization.Away.mul_invSelf _
def frac (k : ℕ) : Rp X la N →ₗ[Kp X la N] Lw X la w := frMap (sec X la w 0) (Lw X la w) k
theorem frac_apply (k : ℕ) (g : Rp X la N) :
    frac X la w k g = algebraMap (Rp X la N) (Lw X la w) g * w0inv X la w ^ k := rfl
theorem frac_mul (k l : ℕ) (g g' : Rp X la N) : frac X la w k g * frac X la w l g' = frac X la w (k + l) (g * g') :=
  frMap_mul _ _ k l g g'
def Hfr (u : WeightFamilies.Wt D j) : Submodule (Kp X la N) (Lw X la w) :=
  Submodule.span (Kp X la N) {x | ∃ k : ℕ, ∃ g ∈ Vw X la N (addL u wL k),
    x = algebraMap (Rp X la N) (Lw X la w) g * w0inv X la w ^ k}
theorem frac_mem_Hfr {u : WeightFamilies.Wt D j} {k : ℕ} {g : Rp X la N} (hg : g ∈ Vw X la N (addL u wL k)) :
    frac X la w k g ∈ Hfr X la w u :=
  Submodule.subset_span ⟨k, g, hg, rfl⟩
theorem mem_Hfr {u : WeightFamilies.Wt D j} {x : Lw X la w} :
    x ∈ Hfr X la w u ↔ ∃ k : ℕ, ∃ g ∈ Vw X la N (addL u wL k), x = frac X la w k g :=
  mem_frSpan (Lw X la w) fun k g hg => by simpa using sec_pow_mul_mem X la w 0 u k 1 hg
theorem Hfr_mul_le (u u' : WeightFamilies.Wt D j) : Hfr X la w u * Hfr X la w u' ≤ Hfr X la w (wadd u u') :=
  frSpan_mul_le (Lw X la w) fun k l g hg g' hg' => by
    rw [← wadd_addL_addL]
    exact mul_mem_Vw X la N hg hg'
theorem mul_mem_Hfr {u u' : WeightFamilies.Wt D j} {x y : Lw X la w} (hx : x ∈ Hfr X la w u) (hy : y ∈ Hfr X la w u') :
    x * y ∈ Hfr X la w (wadd u u') :=
  Hfr_mul_le X la w u u' (Submodule.mul_mem_mul hx hy)
theorem frac_sec_mem_Hfr (i : Fin (WeightFamilies.dimY D j + 1)) : frac X la w 1 (sec X la w i) ∈ Hfr X la w (wt0 D j) :=
  frac_mem_Hfr X la w (by rw [add_zero_weight_one_eq]; exact sec_mem_Vw X la w i)
theorem one_mem_Hfr : (1 : Lw X la w) ∈ Hfr X la w (wt0 D j) := by
  have h := frac_sec_mem_Hfr X la w 0
  rwa [frac_apply, pow_one, section_mul_inverse_eq_one] at h
def Frac0 : Subalgebra (Kp X la N) (Lw X la w) := Algebra.adjoin (Kp X la N) (Hfr X la w (wt0 D j) : Set (Lw X la w))
instance Frac0.commRing : CommRing ↥(Frac0 X la w) := inferInstance
instance Frac0.algKp : Algebra (Kp X la N) ↥(Frac0 X la w) := inferInstance
instance Frac0.algLw : Algebra ↥(Frac0 X la w) (Lw X la w) := inferInstance
instance Frac0.modLw : Module ↥(Frac0 X la w) (Lw X la w) := inferInstance
instance Frac0.towLw : IsScalarTower (Kp X la N) ↥(Frac0 X la w) (Lw X la w) := inferInstance
theorem Frac0_toSubmodule : Subalgebra.toSubmodule (Frac0 X la w) = Hfr X la w (wt0 D j) := by
  refine le_antisymm ?_ fun x hx => Algebra.subset_adjoin hx
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_Hfr X la w)
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have := mul_mem_Hfr X la w hx hy
    rwa [zero_weight_add] at this
theorem mem_Frac0 {x : Lw X la w} : x ∈ Frac0 X la w ↔ x ∈ Hfr X la w (wt0 D j) := by
  rw [← Frac0_toSubmodule]; rfl
def sfr (i : Fin (WeightFamilies.dimY D j + 1)) : ↥(Frac0 X la w) :=
  ⟨frac X la w 1 (sec X la w i), Algebra.subset_adjoin (frac_sec_mem_Hfr X la w i)⟩
def Jid : Ideal ↥(Frac0 X la w) := Ideal.span (Set.range fun i : Fin (WeightFamilies.dimY D j) => sfr X la w i.succ)
def OsK : Type := ↥(Frac0 X la w) ⧸ Jid X la w
instance OsK.commRing : CommRing (OsK X la w) := inferInstanceAs (CommRing (↥(Frac0 X la w) ⧸ Jid X la w))
instance OsK.algFrac0 : Algebra ↥(Frac0 X la w) (OsK X la w) :=
  inferInstanceAs (Algebra ↥(Frac0 X la w) (↥(Frac0 X la w) ⧸ Jid X la w))
instance OsK.algKp : Algebra (Kp X la N) (OsK X la w) :=
  inferInstanceAs (Algebra (Kp X la N) (↥(Frac0 X la w) ⧸ Jid X la w))
instance OsK.towKp : IsScalarTower (Kp X la N) ↥(Frac0 X la w) (OsK X la w) :=
  inferInstanceAs (IsScalarTower (Kp X la N) ↥(Frac0 X la w) (↥(Frac0 X la w) ⧸ Jid X la w))
instance OsK.algOp : Algebra (Op X la N) (OsK X la w) :=
  ((algebraMap (Kp X la N) (OsK X la w)).comp (algebraMap (Op X la N) (Kp X la N))).toAlgebra
instance OsK.towOp : IsScalarTower (Op X la N) (Kp X la N) (OsK X la w) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
def toOsK : ↥(Frac0 X la w) →ₐ[Kp X la N] OsK X la w := Ideal.Quotient.mkₐ (Kp X la N) (Jid X la w)
theorem toOsK_surjective : Function.Surjective (toOsK X la w) := Ideal.Quotient.mkₐ_surjective _ _
def HK (u : WeightFamilies.Wt D j) : Submodule ↥(Frac0 X la w) (Lw X la w) :=
  Submodule.span ↥(Frac0 X la w) (Hfr X la w u : Set (Lw X la w))
instance HK.addCommGroup (u : WeightFamilies.Wt D j) : AddCommGroup ↥(HK X la w u) := inferInstance
instance HK.modFrac0 (u : WeightFamilies.Wt D j) : Module ↥(Frac0 X la w) ↥(HK X la w u) := inferInstance
instance HK.modKp (u : WeightFamilies.Wt D j) : Module (Kp X la N) ↥(HK X la w u) := inferInstance
instance HK.towKp (u : WeightFamilies.Wt D j) : IsScalarTower (Kp X la N) ↥(Frac0 X la w) ↥(HK X la w u) := inferInstance
theorem frac_mem_HK {u : WeightFamilies.Wt D j} {k : ℕ} {g : Rp X la N} (hg : g ∈ Vw X la N (addL u wL k)) :
    frac X la w k g ∈ HK X la w u :=
  Submodule.subset_span (frac_mem_Hfr X la w hg)
def WK (u : WeightFamilies.Wt D j) (a : ℕ) : Type :=
  ↥(HK X la w u) ⧸ (Jid X la w ^ a • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)))
instance WK.addCommGroup (u : WeightFamilies.Wt D j) (a : ℕ) : AddCommGroup (WK X la w u a) :=
  inferInstanceAs (AddCommGroup
    (↥(HK X la w u) ⧸ (Jid X la w ^ a • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)))))
instance WK.modFrac0 (u : WeightFamilies.Wt D j) (a : ℕ) : Module ↥(Frac0 X la w) (WK X la w u a) :=
  inferInstanceAs (Module ↥(Frac0 X la w)
    (↥(HK X la w u) ⧸ (Jid X la w ^ a • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)))))
instance WK.modKp (u : WeightFamilies.Wt D j) (a : ℕ) : Module (Kp X la N) (WK X la w u a) :=
  inferInstanceAs (Module (Kp X la N)
    (↥(HK X la w u) ⧸ (Jid X la w ^ a • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)))))
instance WK.towKp (u : WeightFamilies.Wt D j) (a : ℕ) : IsScalarTower (Kp X la N) ↥(Frac0 X la w) (WK X la w u a) :=
  inferInstanceAs (IsScalarTower (Kp X la N) ↥(Frac0 X la w)
    (↥(HK X la w u) ⧸ (Jid X la w ^ a • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)))))
instance WK.modQuot (u : WeightFamilies.Wt D j) (a : ℕ) : Module (↥(Frac0 X la w) ⧸ Jid X la w ^ a) (WK X la w u a) :=
  inferInstanceAs (Module (↥(Frac0 X la w) ⧸ Jid X la w ^ a)
    (↥(HK X la w u) ⧸ (Jid X la w ^ a • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)))))
instance WK.towQuot (u : WeightFamilies.Wt D j) (a : ℕ) :
    IsScalarTower ↥(Frac0 X la w) (↥(Frac0 X la w) ⧸ Jid X la w ^ a) (WK X la w u a) :=
  quot_isScalarTower (M := ↥(HK X la w u)) (Jid X la w ^ a)
instance WK.modOp (u : WeightFamilies.Wt D j) (a : ℕ) : Module (Op X la N) (WK X la w u a) :=
  Module.compHom _ (algebraMap (Op X la N) (Kp X la N))
instance WK.towOp (u : WeightFamilies.Wt D j) (a : ℕ) : IsScalarTower (Op X la N) (Kp X la N) (WK X la w u a) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl
def toWK (u : WeightFamilies.Wt D j) (a : ℕ) : ↥(HK X la w u) →ₗ[↥(Frac0 X la w)] WK X la w u a :=
  (Jid X la w ^ a • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u))).mkQ
def SectionSheafQuotient (u : WeightFamilies.Wt D j) : Type :=
  ↥(HK X la w u) ⧸ (Jid X la w • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)))
instance SectionSheafQuotient.addCommGroup (u : WeightFamilies.Wt D j) : AddCommGroup (SectionSheafQuotient X la w u) :=
  inferInstanceAs (AddCommGroup (↥(HK X la w u) ⧸ (Jid X la w • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)))))
instance SectionSheafQuotient.modFrac0 (u : WeightFamilies.Wt D j) : Module ↥(Frac0 X la w) (SectionSheafQuotient X la w u) :=
  inferInstanceAs (Module ↥(Frac0 X la w)
    (↥(HK X la w u) ⧸ (Jid X la w • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)))))
instance SectionSheafQuotient.modKp (u : WeightFamilies.Wt D j) : Module (Kp X la N) (SectionSheafQuotient X la w u) :=
  inferInstanceAs (Module (Kp X la N)
    (↥(HK X la w u) ⧸ (Jid X la w • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)))))
instance SectionSheafQuotient.towKp (u : WeightFamilies.Wt D j) : IsScalarTower (Kp X la N) ↥(Frac0 X la w) (SectionSheafQuotient X la w u) :=
  inferInstanceAs (IsScalarTower (Kp X la N) ↥(Frac0 X la w)
    (↥(HK X la w u) ⧸ (Jid X la w • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)))))
instance SectionSheafQuotient.modOsK (u : WeightFamilies.Wt D j) : Module (OsK X la w) (SectionSheafQuotient X la w u) :=
  inferInstanceAs (Module (↥(Frac0 X la w) ⧸ Jid X la w)
    (↥(HK X la w u) ⧸ (Jid X la w • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)))))
instance SectionSheafQuotient.towOsK (u : WeightFamilies.Wt D j) : IsScalarTower ↥(Frac0 X la w) (OsK X la w) (SectionSheafQuotient X la w u) :=
  quot_isScalarTower (M := ↥(HK X la w u)) (Jid X la w)
instance SectionSheafQuotient.towKpOsK (u : WeightFamilies.Wt D j) : IsScalarTower (Kp X la N) (OsK X la w) (SectionSheafQuotient X la w u) where
  smul_assoc c x m := by
    obtain ⟨x, rfl⟩ := toOsK_surjective X la w x
    rw [← map_smul]
    show (algebraMap ↥(Frac0 X la w) (OsK X la w) (c • x)) • m = c • (algebraMap ↥(Frac0 X la w) (OsK X la w) x) • m
    rw [algebraMap_smul, algebraMap_smul, smul_assoc]
instance SectionSheafQuotient.modOp (u : WeightFamilies.Wt D j) : Module (Op X la N) (SectionSheafQuotient X la w u) :=
  Module.compHom _ (algebraMap (Op X la N) (Kp X la N))
instance SectionSheafQuotient.towOp (u : WeightFamilies.Wt D j) : IsScalarTower (Op X la N) (Kp X la N) (SectionSheafQuotient X la w u) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl
instance SectionSheafQuotient.towOpOsK (u : WeightFamilies.Wt D j) : IsScalarTower (Op X la N) (OsK X la w) (SectionSheafQuotient X la w u) :=
  IsScalarTower.of_algebraMap_smul fun r x => by
    rw [IsScalarTower.algebraMap_apply (Op X la N) (Kp X la N) (OsK X la w), algebraMap_smul, algebraMap_smul]
def toA0K (u : WeightFamilies.Wt D j) : ↥(HK X la w u) →ₗ[↥(Frac0 X la w)] SectionSheafQuotient X la w u :=
  (Jid X la w • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u))).mkQ
def toHK (u : WeightFamilies.Wt D j) (T : ℕ) : ↥(Vw X la N (addL u wL T)) →ₗ[Kp X la N] ↥(HK X la w u) :=
  ((frac X la w T).domRestrict (Vw X la N (addL u wL T))).codRestrict ((HK X la w u).restrictScalars (Kp X la N))
    fun f => frac_mem_HK X la w f.2
def rhoK (u : WeightFamilies.Wt D j) (a T : ℕ) : ↥(Vw X la N (addL u wL T)) →ₗ[Kp X la N] WK X la w u a :=
  ((toWK X la w u a).restrictScalars (Kp X la N)) ∘ₗ toHK X la w u T
def toHK0 (u : WeightFamilies.Wt D j) : ↥(Vw X la N u) →ₗ[Kp X la N] ↥(HK X la w u) :=
  ((frac X la w 0).domRestrict (Vw X la N u)).codRestrict ((HK X la w u).restrictScalars (Kp X la N))
    fun f => frac_mem_HK X la w (by rw [addL_zero]; exact f.2)
def rho0 (u : WeightFamilies.Wt D j) : ↥(Vw X la N u) →ₗ[Kp X la N] SectionSheafQuotient X la w u :=
  ((toA0K X la w u).restrictScalars (Kp X la N)) ∘ₗ toHK0 X la w u
def rhoW (u : WeightFamilies.Wt D j) (a : ℕ) : ↥(Vw X la N u) →ₗ[Kp X la N] WK X la w u a :=
  ((toWK X la w u a).restrictScalars (Kp X la N)) ∘ₗ toHK0 X la w u
def fr0 (k : ℕ) (g : ↥(Vw X la N (addL (wt0 D j) wL k))) : ↥(Frac0 X la w) :=
  ⟨frac X la w k g, Algebra.subset_adjoin (frac_mem_Hfr X la w g.2)⟩
theorem mul_mem_Vw_addL {u : WeightFamilies.Wt D j} {k T : ℕ} {g f : Rp X la N} (hg : g ∈ Vw X la N (addL (wt0 D j) wL k))
    (hf : f ∈ Vw X la N (addL u wL T)) : g * f ∈ Vw X la N (addL u wL (k + T)) := by
  have := mul_mem_Vw X la N hg hf
  rwa [wadd_addL_addL, zero_weight_add] at this
theorem secPow_mul_mem_Mon {u : WeightFamilies.Wt D j} {a n : ℕ} {α : Fin (WeightFamilies.dimY D j) → ℕ} (hα : ∑ i, α i = a)
    {v : Rp X la N} (hv : v ∈ Vw X la N (addL u wL n)) : secPow X la w α * v ∈ Mon X la w u a n :=
  Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα
    (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (Kp X la N) (secPow X la w α)) hv))
theorem mul_mem_Mon (u : WeightFamilies.Wt D j) (a n k : ℕ) {g x : Rp X la N} (hg : g ∈ Vw X la N (addL (wt0 D j) wL k))
    (hx : x ∈ Mon X la w u a n) : g * x ∈ Mon X la w u a (k + n) := by
  have h : Mon X la w u a n ≤ (Mon X la w u a (k + n)).comap (LinearMap.mulLeft (Kp X la N) g) := by
    refine iSup₂_le fun α hα => ?_
    rw [Submodule.map_le_iff_le_comap]
    intro v hv
    show g * (secPow X la w α * v) ∈ Mon X la w u a (k + n)
    rw [mul_left_comm]
    refine secPow_mul_mem_Mon X la w hα ?_
    have := mul_mem_Vw X la N hg hv
    rwa [wadd_addL_addL, zero_weight_add] at this
  exact h hx
def JHfr (u : WeightFamilies.Wt D j) (a : ℕ) : Submodule (Kp X la N) (Lw X la w) :=
  (frSpan (sec X la w 0) (Lw X la w) fun n => Mon X la w u a n).map
    (LinearMap.mulRight (Kp X la N) (w0inv X la w ^ a))
theorem mem_JHfr {u : WeightFamilies.Wt D j} {a : ℕ} {x : Lw X la w} :
    x ∈ JHfr X la w u a ↔ ∃ n : ℕ, ∃ m ∈ Mon X la w u a n, x = frac X la w (n + a) m := by
  have hV : ∀ k, ∀ g ∈ Mon X la w u a k, sec X la w 0 * g ∈ Mon X la w u a (k + 1) := fun k g hg => by
    simpa using sec_pow_mul_mem_Mon X la w u a k 1 hg
  have e : ∀ (n : ℕ) (m : Rp X la N), frac X la w (n + a) m = frac X la w n m * w0inv X la w ^ a := fun n m => by
    rw [frac_apply, frac_apply, pow_add, mul_assoc]
  unfold JHfr
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨n, m, hm, rfl⟩ := (mem_frSpan (Lw X la w) hV).1 hy
    exact ⟨n, m, hm, (e n m).symm⟩
  · rintro ⟨n, m, hm, rfl⟩
    exact ⟨frac X la w n m, frMap_mem_frSpan (Lw X la w) (V := fun n => Mon X la w u a n) hm, (e n m).symm⟩
def JHs (u : WeightFamilies.Wt D j) (a : ℕ) : Submodule ↥(Frac0 X la w) (Lw X la w) where
  carrier := JHfr X la w u a
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' := by
    rintro c x hx
    obtain ⟨k, g, hg, hc⟩ := (mem_Hfr X la w).1 ((mem_Frac0 X la w).1 c.2)
    obtain ⟨n, m, hm, rfl⟩ := (mem_JHfr X la w).1 hx
    refine (mem_JHfr X la w).2 ⟨k + n, g * m, mul_mem_Mon X la w u a n k hg hm, ?_⟩
    show (c : Lw X la w) * _ = _
    rw [hc, frac_mul, add_assoc]
def WKoneEquiv (u : WeightFamilies.Wt D j) : WK X la w u 1 ≃ₗ[↥(Frac0 X la w)] SectionSheafQuotient X la w u :=
  Submodule.quotEquivOfEq _ _ (by rw [pow_one])
def WKres (u : WeightFamilies.Wt D j) {a b : ℕ} (h : a ≤ b) : WK X la w u b →ₗ[↥(Frac0 X la w)] WK X la w u a :=
  Submodule.factor (Submodule.smul_mono (Ideal.pow_le_pow_right h) le_rfl)
end
end Formalism.MainNotions.Gaps.EtaleWeightGaps


