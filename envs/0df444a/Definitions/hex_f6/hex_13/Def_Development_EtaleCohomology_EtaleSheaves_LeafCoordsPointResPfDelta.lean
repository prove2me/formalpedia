-- Prove2me | Definitions.hex_f6.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T21:00:49.321585+00:00
-- url     : https://prove2.me/theorems/f61324c4-b704-42da-8df1-dd39a1d2c795
-- title:
--   Leaf Coords Point Res Pf Delta
-- statement:
--   Definitions and structural lemmas for Leaf Coords Point Res Pf Delta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfDelta.lean

import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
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
noncomputable section
namespace LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (P : Ideal B) [P.IsPrime]
def delta0 (hIP : I ≤ P) : I →ₗ[B] P.ResidueField ⊗[B] Ω[B⁄A] where
  toFun x := (1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (x : B)
  map_add' x y := by simp [TensorProduct.tmul_add]
  map_smul' b x := by
    simp only [SetLike.val_smul, smul_eq_mul, Derivation.leibniz, TensorProduct.tmul_add, RingHom.id_apply]
    have : (1 : P.ResidueField) ⊗ₜ[B] ((x : B) • KaehlerDifferential.D A B b) = 0 := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        Ideal.algebraMap_residueField_eq_zero.mpr (hIP x.2), TensorProduct.zero_tmul]
    rw [this, add_zero, TensorProduct.tmul_smul]
def delta (hIP : I ≤ P) : P.ResidueField ⊗[B] I →ₗ[P.ResidueField] P.ResidueField ⊗[B] Ω[B⁄A] :=
  LinearMap.liftBaseChange P.ResidueField (delta0 (A := A) I P hIP)
def cot (hIP : I ≤ P) : (RingHom.ker (algebraMap B (B ⧸ I))).Cotangent →ₗ[B] P.ResidueField ⊗[B] I :=
  Submodule.liftQ _ ((TensorProduct.mk B P.ResidueField I 1) ∘ₗ
    Submodule.inclusion (p := RingHom.ker (algebraMap B (B ⧸ I))) (p' := I)
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx))) (by
    intro z hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro a ha m _
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, LinearMap.map_smul_of_tower]
      rw [TensorProduct.mk_apply, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
        Ideal.algebraMap_residueField_eq_zero.mpr (hIP (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp ha))),
        TensorProduct.zero_tmul]
    · intro x y hx hy; exact add_mem hx hy)
def LeafResSpanD : Prop := ∀ (d e : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B),
  Algebra.IsStandardSmoothOfRelativeDimension (e + d) A B → Algebra.IsStandardSmoothOfRelativeDimension e A (B ⧸ I) →
  ∀ (P : Ideal B) [P.IsPrime], I ≤ P →
    FiniteDimensional P.ResidueField (Submodule.span P.ResidueField (Set.range fun x : I =>
      (1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (x : B))) ∧
    Module.finrank P.ResidueField (Submodule.span P.ResidueField (Set.range fun x : I =>
      (1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (x : B))) ≤ d
end LateralTheory.E.LeafCoordsPointResPf


