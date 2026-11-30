-- Prove2me | Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T08:55:49.974565+00:00
-- url     : https://prove2.me/theorems/15e6d6a9-7828-463d-9111-9eea67e72005
-- title:
--   Theta Family Admissible Three
-- statement:
--   Definitions and structural lemmas for Theta Family Admissible Three, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.Inhab NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Classical.propDecidable
variable (D : D7)
abbrev HG : Type := WithLp 2 (HR D × WithLp 2 (HC D × ℂ))
def rowJ (μ : D.what₂.Tup) (j : ℕ) : D.what₂.Mult μ j →ₗ[ℂ] HG D :=
  (WithLp.linearEquiv 2 ℂ (HR D × WithLp 2 (HC D × ℂ))).symm.toLinearMap.comp
    ((LinearMap.inl ℂ (HR D) (WithLp 2 (HC D × ℂ))).comp
      (lp.lsingle (𝕜 := ℂ) (E := fun i : (Σ _ : D.what₂.Tup, ℕ) => D.what₂.Mult i.1 i.2) 2 ⟨μ, j⟩))
def rowQ (μ : D.what₂.Tup) (j : ℕ) : HG D →ₗ[ℂ] D.what₂.Mult μ j :=
  (lp.evalₗ (𝕜 := ℂ) (fun i : (Σ _ : D.what₂.Tup, ℕ) => D.what₂.Mult i.1 i.2) 2 ⟨μ, j⟩).comp
    (WithLp.fstₗ 2 ℂ (HR D) (WithLp 2 (HC D × ℂ)))
def colJ (u : D.what₂.Word) : D.what₂.Mu u →ₗ[ℂ] HG D :=
  (WithLp.linearEquiv 2 ℂ (HR D × WithLp 2 (HC D × ℂ))).symm.toLinearMap.comp
    ((LinearMap.inr ℂ (HR D) (WithLp 2 (HC D × ℂ))).comp
      ((WithLp.linearEquiv 2 ℂ (HC D × ℂ)).symm.toLinearMap.comp
        ((LinearMap.inl ℂ (HC D) ℂ).comp (lp.lsingle (𝕜 := ℂ) (E := fun u : D.what₂.Word => D.what₂.Mu u) 2 u))))
def v0 : HG D := WithLp.toLp 2 (0, WithLp.toLp 2 (0, 1))
def toTopG {M : Type} [AddCommGroup M] [Module ℂ M] (f : M →ₗ[ℂ] HG D) : M →ₗ[ℂ] (⊤ : Submodule ℂ (HG D)) :=
  f.codRestrict ⊤ fun _ => Submodule.mem_top
def Zsp : HSp D := posSpace star_isIntegral 0
def thG (W : HSp D) : (HG D →ₗ[ℂ] HG D) →ₗ[ℂ] (⊤ : Submodule ℂ (HG D)) →ₗ[ℂ] HG D :=
  if W = Zsp D then 0 else LinearMap.lcomp ℂ (HG D) (⊤ : Submodule ℂ (HG D)).subtype
def ysLow (t j : ℕ) : ℕ → HSp D
  | 0 => (tow D t).Ys j
  | _ + 1 => Zsp D
def thetaG : ThetaX D where
  AF := fun _ => HG D
  cusp := fun _ => ⊤
  pet := fun _ F G => inner ℂ F (G : HG D)
  pet_add_left := fun _ F F' G => inner_add_left _ _ _
  pet_smul_left := fun _ c F G => inner_smul_left _ _ _
  pet_right := fun _ F => ⟨fun G G' => inner_add_right _ _ _, fun c G => inner_smul_right _ _ _⟩
  pet_symm := fun _ F G => (inner_conj_symm (𝕜 := ℂ) (F : HG D) (G : HG D)).symm
  pet_pos := fun _ F hF => by
    have h1 : (F : HG D) ≠ 0 := fun h => hF (Subtype.ext h)
    show 0 < (inner ℂ (F : HG D) (F : HG D)).re
    have e := inner_self_eq_norm_sq (𝕜 := ℂ) (F : HG D)
    have e' : (inner ℂ (F : HG D) (F : HG D)).re = ‖(F : HG D)‖ ^ 2 := e
    rw [e']
    have := norm_pos_iff.mpr h1
    positivity
  actR := fun _ _ _ => 1
  actR_one := fun _ _ => rfl
  actR_mul := fun _ _ _ _ _ _ => (one_mul _).symm
  actR_cusp := fun _ _ _ _ _ _ => Submodule.mem_top
  Gf := fun _ => PUnit
  actF := fun _ => 1
  actF_cusp := fun _ _ _ _ => Submodule.mem_top
  actF_actR := fun _ _ _ _ => rfl
  Ksph := fun _ _ => ⊤
  Ksph_mono := fun _ _ _ _ => le_refl _
  typ := fun _ _ => ⊤
  Chr := Multiplicative (D.what₂.Tau → ℚ)
  infTy := fun χ τ => Multiplicative.toAdd χ τ
  infTy_mul := fun _ _ _ => rfl
  chrOf := fun _ j => Multiplicative.ofAdd (chrExp D j)
  chrOf_inf := fun _ j τ => by
    show chrExp D (j.1 + 1) τ = _
    unfold chrExp
    rw [dif_pos ⟨Nat.le_add_left _ _, j.2⟩]
    rfl
  etaT := Multiplicative.ofAdd fun _ => 1 / 2
  etaT_inf := fun _ => Or.inl rfl
  etaT_pos := fun _ => rfl
  Sch := fun _ _ => HG D →ₗ[ℂ] HG D
  fact := fun _ _ => Set.univ
  kfin := fun _ _ => ⊤
  th := fun _ W _ _ => thG D W
  Xs := fun t => (tow D t).Xs
  Xs_rank := fun t => (tow D t).Xs_rank
  Xs_sig := fun t => (tow D t).Xs_sig
  Ys := fun t => (tow D t).Ys
  Ys_rank := fun t => (tow D t).Ys_rank
  Ys_sig := fun t => (tow D t).Ys_sig
  iXYs := fun t => (tow D t).iXYs
  iXYs_isom := fun t => (tow D t).iXYs_isom
  iYXm := fun t => (tow D t).iYXm
  iYXm_isom := fun t => (tow D t).iYXm_isom
  YsLow := ysLow D
  YsLow_zero := fun _ _ => rfl
  Xs_rec := fun j _ => by rw [tow_rec]; rfl
  Ys_rec := fun j _ => by rw [tow_rec]; rfl
  conjAF := fun _ => cj (HG D)
  conjAF_add := fun _ => cj_add _
  conjAF_smul := fun _ => cj_smul _
  conjAF_conjAF := fun _ => cj_cj _
  conjAF_cusp := fun _ _ _ => Submodule.mem_top
  Pos := fun _ _ _ => PUnit
  FJd := fun _ _ _ => PUnit
  Bper := fun _ _ _ _ _ φ F => inner ℂ φ (F : HG D)
  Bper_right := fun _ _ _ _ _ φ => ⟨fun G G' => inner_add_right _ _ _, fun c G => inner_smul_right _ _ _⟩
  Bper_add_left := fun _ _ _ _ _ _ _ _ => inner_add_left _ _ _
  Bper_smul_left := fun _ _ _ _ _ _ _ _ => inner_smul_left _ _ _
  Bper_odd := fun _ _ _ _ _ _ _ _ _ => rfl
  Btop := fun _ _ _ φ F => inner ℂ φ (F : HG D)
  Btop_right := fun _ _ _ φ => ⟨fun G G' => inner_add_right _ _ _, fun c G => inner_smul_right _ _ _⟩
  Btop_add_left := fun _ _ _ _ _ _ => inner_add_left _ _ _
  Btop_smul_left := fun _ _ _ _ _ _ => inner_smul_left _ _ _
  pos1 := fun _ => PUnit.unit
  posSym := fun _ => PUnit.unit
  colAF := fun u _ _ => toTopG D (colJ D u)
  rowAF := fun μ j => toTopG D (rowJ D μ j)
  PhiY := fun μ j => (rowJ D μ j).comp ((D.what₂.io μ j).comp (rowQ D μ (j + 1)))
  PhiYup := fun _ _ => 0
  mY := fun _ _ => 1
  mY_pos := fun _ _ => one_pos
  adelicDataRowMeasureScale_trivialTuple := fun _ => rfl
  mY_zero := fun _ => rfl
def muOf (P : TPar D) (j : ℕ) : Multiplicative (D.what₂.Tau → ℚ) :=
  Multiplicative.ofAdd fun τ => if h : 1 ≤ j ∧ j ≤ D.R.m then -P.e τ ⟨j - 1, by omega⟩ else 0
end Formalism.BasicNotions.Examples₂.NZ


