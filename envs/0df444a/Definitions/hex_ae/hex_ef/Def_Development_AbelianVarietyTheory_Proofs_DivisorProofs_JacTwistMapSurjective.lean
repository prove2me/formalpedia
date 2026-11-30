-- Prove2me | Definitions.hex_ae.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacTwistMapSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacTwistMapSurjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:47:30.931204+00:00
-- url     : https://prove2.me/theorems/aeef9447-c401-4602-8038-c94d5c2a8602
-- title:
--   Jac Twist Map Surjective
-- statement:
--   Definitions and structural lemmas for Jac Twist Map Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacTwistMapSurjective.lean

import Mathlib
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneSubOfIsIrreducible
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilTensorLiftConclusion
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cd.hex_bc.Thm_GlobalTheory_SmGL_det_eq_one_of_mem_unipRad
import Theorems.hex_8b.hex_b9.Thm_GlobalTheory_SmGL_jac_mk
import Theorems.hex_82.hex_5c.Thm_P2M_GlobalTheory_SmGL_det_emb__b005fdd5e485

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.TypeTwo
open scoped TensorProduct
namespace GlobalTheory.TypeTwo.EndTwist
section General
variable {F G V W : Type} [Field F] [Group G] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
def twistSubIso (ρ : Representation F G V) (χ : G →* Fˣ) :
    Subrepresentation ρ ≃o Subrepresentation (twist ρ χ) where
  toFun S := ⟨S.toSubmodule, fun g v hv => by
    show (χ g : F) • ρ g v ∈ S.toSubmodule
    exact S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule g hv)⟩
  invFun S := ⟨S.toSubmodule, fun g v hv => by
    have h := S.toSubmodule.smul_mem ((χ g)⁻¹ : Fˣ).val (S.apply_mem_toSubmodule g hv)
    have h2 : ((χ g)⁻¹ : Fˣ).val • (twist ρ χ g v) = ρ g v := by
      rw [twist_apply, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rwa [h2] at h⟩
  left_inv S := rfl
  right_inv S := rfl
  map_rel_iff' := Iff.rfl
end General
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n a b V : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [AddCommGroup V] [Module ℂ V]
def pairChar (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (μ : kˣ →* ℂˣ) :
    GL a k × GL b k →* ℂˣ :=
  (detChar a μ).comp (MonoidHom.fst _ _) * (detChar b μ).comp (MonoidHom.snd _ _)
theorem pairChar_apply (μ : kˣ →* ℂˣ) (g : GL a k × GL b k) :
    pairChar a b μ g = μ (Matrix.GeneralLinearGroup.det g.1) * μ (Matrix.GeneralLinearGroup.det g.2) := rfl
theorem twKer_twist_le (e : a ⊕ b ≃ n) (X : Representation ℂ (GL n k) V) (μ : kˣ →* ℂˣ) :
    twKer (twist X (detChar n μ)) (unipRad k (two e)) 1 ≤ twKer X (unipRad k (two e)) 1 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, rfl⟩
  refine Submodule.subset_span ⟨u, v, ?_⟩
  simp [det_eq_one_of_mem_unipRad k u.2]
def jacTwistMap (e : a ⊕ b ≃ n) (X : Representation ℂ (GL n k) V) (μ : kˣ →* ℂˣ) :
    (jac₂ e (twist X (detChar n μ))).IntertwiningMap (twist (jac₂ e X) (pairChar a b μ)) where
  toLinearMap := (twKer _ _ 1).mapQ (twKer X _ 1) LinearMap.id (twKer_twist_le e X μ)
  isIntertwining' g := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    have hd : Matrix.GeneralLinearGroup.det (leviEmb k (two e) (leviTwo k a b g)) =
        Matrix.GeneralLinearGroup.det g.1 * Matrix.GeneralLinearGroup.det g.2 := det_emb₂ k e g
    show (twKer _ _ 1).mapQ (twKer X _ 1) LinearMap.id (twKer_twist_le e X μ)
        (jac (two e) (twist X (detChar n μ)) (leviTwo k a b g) (Submodule.Quotient.mk v)) =
      (pairChar a b μ g : ℂ) • jac (two e) X (leviTwo k a b g) (Submodule.Quotient.mk v)
    rw [jac_mk, jac_mk, twist_apply, detChar_apply, hd, pairChar_apply, map_mul]
    simp only [map_smul, Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_smul, smul_smul]
    congr 1
    ring
end Local
section Ends
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
end Ends
end GlobalTheory.TypeTwo.EndTwist


