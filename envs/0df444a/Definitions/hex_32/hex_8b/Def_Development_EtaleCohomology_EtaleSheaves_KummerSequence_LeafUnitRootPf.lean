-- Prove2me | Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
-- name    : Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:40:46.875048+00:00
-- url     : https://prove2.me/theorems/328bc3d1-7f93-4d8b-bdf4-552ddbbf2549
-- title:
--   Leaf Unit Root Pf
-- statement:
--   Definitions and structural lemmas for Leaf Unit Root Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafUnitRootPf.lean

import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open Polynomial
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
namespace LateralTheory.E.H2CurveOrder.LeafUnitRootPf
variable {R : Type} [CommRing R]
noncomputable def kf (q : ℕ) (b : Rˣ) : R[X] := X ^ q - C (b : R)
theorem kf_monic (q : ℕ) [NeZero q] (b : Rˣ) : (kf q b).Monic :=
  monic_X_pow_sub_C _ (NeZero.ne q)
noncomputable def kpair (q : ℕ) [NeZero q] (hq : IsUnit (q : R)) (b : Rˣ) : StandardEtalePair R where
  f := kf q b
  monic_f := kf_monic q b
  g := 1
  cond := by
    refine ⟨C (↑hq.unit⁻¹ : R) * C (↑b⁻¹ : R) * X, -C (↑b⁻¹ : R), 0, ?_⟩
    have h1 : C (q : R) * C (↑hq.unit⁻¹ : R) = 1 := by
      rw [← C_mul, ← map_one C]; congr 1; simpa using hq.mul_val_inv
    have h2 : C (b : R) * C (↑b⁻¹ : R) = 1 := by
      rw [← C_mul, ← map_one C]; simp
    have h3 : (X : R[X]) ^ (q - 1) * X = X ^ q := pow_sub_one_mul (NeZero.ne q) _
    simp only [kf, derivative_sub, derivative_X_pow, derivative_C, sub_zero, pow_zero]
    linear_combination (C (q : R) * C (↑hq.unit⁻¹ : R) * C (↑b⁻¹ : R)) * h3 +
      (C (↑b⁻¹ : R) * X ^ q) * h1 + h2
theorem kpair_hasMap (q : ℕ) [NeZero q] (hq : IsUnit (q : R)) (b : Rˣ) :
    (kpair q hq b).HasMap (AdjoinRoot.root (kf q b)) :=
  ⟨by simp [kpair], by simp [kpair]⟩
noncomputable def kpres (q : ℕ) [NeZero q] (hq : IsUnit (q : R)) (b : Rˣ) :
    StandardEtalePresentation R (AdjoinRoot (kf q b)) where
  P := kpair q hq b
  x := AdjoinRoot.root (kf q b)
  hasMap := kpair_hasMap q hq b
  lift_bijective := by
    let Q := kpair q hq b
    let φ := Q.lift _ (kpair_hasMap q hq b)
    have hX : Polynomial.aeval Q.X (kf q b) = 0 := Q.hasMap_X.1
    let ψ : AdjoinRoot (kf q b) →ₐ[R] Q.Ring := AdjoinRoot.liftAlgHom (kf q b) (Algebra.ofId R Q.Ring) Q.X
      (by simpa [Polynomial.aeval_def] using hX)
    have e1 : ψ.comp φ = AlgHom.id R _ := Q.hom_ext (by simp [φ, ψ])
    have e2 : φ.comp ψ = AlgHom.id R _ := AdjoinRoot.algHom_ext (by simp [φ, ψ])
    exact ⟨Function.LeftInverse.injective (g := ψ) (fun x => congrArg (· x) e1),
      Function.RightInverse.surjective (g := ψ) (fun x => congrArg (· x) e2)⟩
instance (q : ℕ) [NeZero q] [Fact (IsUnit (q : R))] (b : Rˣ) : Algebra.IsStandardEtale R (AdjoinRoot (kf q b)) :=
  ⟨⟨kpres q Fact.out b⟩⟩
section geo
variable (q : ℕ) [NeZero q] (V : Scheme.{0}) (b : (Γ(V, ⊤))ˣ)
noncomputable abbrev kA : CommRingCat.{0} := CommRingCat.of (AdjoinRoot (kf q b))
noncomputable abbrev kφ : Γ(V, ⊤) ⟶ kA q V b := CommRingCat.ofHom (algebraMap _ _)
noncomputable abbrev kW : Scheme.{0} := pullback V.toSpecΓ (Spec.map (kφ q V b))
noncomputable abbrev kπ : kW q V b ⟶ V := pullback.fst _ _
noncomputable abbrev kψ : kA q V b ⟶ Γ(kW q V b, ⊤) :=
  (Scheme.ΓSpecIso (kA q V b)).inv ≫ (pullback.snd V.toSpecΓ (Spec.map (kφ q V b))).appTop
end geo
end LateralTheory.E.H2CurveOrder.LeafUnitRootPf


