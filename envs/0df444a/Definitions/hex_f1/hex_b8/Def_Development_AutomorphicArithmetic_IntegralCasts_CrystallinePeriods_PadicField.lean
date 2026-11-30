-- Prove2me | Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:38:17.646676+00:00
-- url     : https://prove2.me/theorems/f1b83c77-4ac5-491e-bae9-0b848ef48f64
-- title:
--   Padic Field
-- statement:
--   Definitions and structural lemmas for Padic Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/PadicField.lean

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f0.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Residue
import Definitions.hex_b8.hex_8b.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Coefficients
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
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
import Theorems.hex_07.hex_f2.Thm_Reformulated_AutPerF_wittResidueToRing_finite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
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
open Ideal
namespace Reformulated.AutPerF
universe u
variable (p : ℕ) [Fact p.Prime]
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
abbrev ResK : Type u := IsLocalRing.ResidueField (unitBall K)
abbrev KZero [CharP (ResK K) p] [PerfectRing (ResK K) p] : Type u :=
  FractionRing (WittVector p (ResK K))
variable [CompleteSpace K] [CharZero K] [Fact (‖(p : K)‖ < 1)]
  [IsDiscreteValuationRing (unitBall K)] [CharP (ResK K) p] [PerfectRing (ResK K) p]
def wittToInteger : WittVector p (ResK K) →+* unitBall K := wittResidueToRing p (unitBall K)
instance : Algebra (KZero p K) K :=
  (fracWittLift p ((unitBall K).subtype.comp (wittToInteger p K))
    (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))).toAlgebra
theorem KZero.algebraMap_algebraMap (a : WittVector p (ResK K)) :
    algebraMap (KZero p K) K (algebraMap _ _ a) = wittToInteger p K a :=
  fracWittLift_algebraMap p _ _ a
instance : Module.Finite (KZero p K) K := by
  classical
  letI := (wittToInteger p K).toAlgebra
  obtain ⟨s, hs⟩ : (⊤ : Submodule (WittVector p (ResK K)) (unitBall K)).FG :=
    Module.Finite.fg_top (self := wittResidueToRing_finite p (unitBall K))
  refine ⟨⟨s.image (fun x : unitBall K => (x : K)), ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  have key (a : unitBall K) : (a : K) ∈ Submodule.span (KZero p K)
      (↑(s.image (fun x : unitBall K => (x : K))) : Set K) := by
    have ha : a ∈ Submodule.span (WittVector p (ResK K)) (s : Set (unitBall K)) := by
      rw [hs]; trivial
    induction ha using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (by simpa using hy)
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy =>
      have : ((c • y : unitBall K) : K) = (algebraMap _ (KZero p K) c) • (y : K) := by
        rw [Algebra.smul_def, Algebra.smul_def, KZero.algebraMap_algebraMap]
        rfl
      rw [this]
      exact Submodule.smul_mem _ _ hy
  obtain ⟨⟨a, _, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (p : unitBall K)) x
  simp only [map_pow, map_natCast] at h
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : x = ((p : KZero p K) ^ n)⁻¹ • (a : K) := by
    rw [Algebra.smul_def, map_inv₀, map_pow, map_natCast, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hp),
      mul_comm]
    exact h
  rw [this]
  exact Submodule.smul_mem _ _ (key a)
instance : Algebra (KZero p K) (AlgCl K) :=
  ((algebraMap K (AlgCl K)).comp (algebraMap (KZero p K) K)).toAlgebra
instance : IsScalarTower (KZero p K) K (AlgCl K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
instance : Algebra.IsAlgebraic (KZero p K) (AlgCl K) := Algebra.IsAlgebraic.trans _ K _
def wittToOCK : WittVector p (ResK K) →+* OCK K := (OCK.ofInteger K).comp (wittToInteger p K)
def wittToAinf : WittVector p (ResK K) →+* Ainf p (OCK K) := Ainf.liftWitt p (wittToOCK p K)
def kZeroToBcrisPlus : KZero p K →+* BcrisPlus p (OCK K) :=
  BcrisPlus.liftFracWitt p (wittToOCK p K)
def kZeroToBcris : KZero p K →+* Bcris p (OCK K) :=
  (algebraMap (BcrisPlus p (OCK K)) _).comp (kZeroToBcrisPlus p K)
def kZeroToBst : KZero p K →+* Bst p (OCK K) :=
  (algebraMap (Bcris p (OCK K)) _).comp (kZeroToBcris p K)
theorem algebraMap_wittVector_eq (a : WittVector p (ResK K)) :
    algebraMap (AlgCl K) (CK K) (algebraMap (KZero p K) (AlgCl K) (algebraMap _ _ a)) =
      wittToOCK p K a := by
  rw [IsScalarTower.algebraMap_apply (KZero p K) K (AlgCl K), KZero.algebraMap_algebraMap]
  rfl
def algClToBdRPlus : AlgCl K →+* BdRPlus p (OCK K) :=
  BdRPlus.wittSection (wittToOCK p K) (algebraMap (AlgCl K) (CK K)) (algebraMap_wittVector_eq p K)
end Reformulated.AutPerF


