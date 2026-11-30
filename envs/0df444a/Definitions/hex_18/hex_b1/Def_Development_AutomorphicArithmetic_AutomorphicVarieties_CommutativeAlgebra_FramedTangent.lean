-- Prove2me | Definitions.hex_18.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTangent
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTangent
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:17:28.840409+00:00
-- url     : https://prove2.me/theorems/18b192e8-351c-5e19-be8d-83cb41fc3249
-- title:
--   Framed Tangent
-- statement:
--   Definitions and structural lemmas for Framed Tangent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/FramedTangent.lean

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_21.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSpan
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_c7.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhGroup
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_4e.hex_4b.Thm_UpperTheory_V_Alg_co_res
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
noncomputable section
namespace UpperTheory.V.Alg.FramedTangent
section Abstract
variable {O : Type} [CommRing O] [IsLocalRing O] {R : Type} [CommRing R] [Algebra O R] [IsCO O R]
  {B : Type} [CommRing B] [Algebra O B] [IsCO O B] (i : B →ₐ[O] R)
theorem res_k (x : ResidueField O) :
    haveI := (co_res O).1
    res O (ResidueField O) x = x := by
  haveI := (co_res O).1
  obtain ⟨a, rfl⟩ := residue_surjective x
  exact (res O (ResidueField O)).commutes a
theorem res_dual (x : DualNumber (ResidueField O)) :
    haveI := (co_res O).2
    res O (DualNumber (ResidueField O)) x = x.fst := by
  haveI := (co_res O).1
  haveI := (co_res O).2
  rw [← res_map (TrivSqZeroExt.fstHom O (ResidueField O) (ResidueField O)), res_k]
  rfl
end Abstract
section Mat
open Matrix TrivSqZeroExt
variable {k ι : Type} [CommRing k] [Fintype ι] [DecidableEq ι]
def mk (A B : Matrix ι ι k) : Matrix ι ι (DualNumber k) := Matrix.of fun a b => (A a b, B a b)
omit [Fintype ι] [DecidableEq ι] in
theorem fst_mk (A B : Matrix ι ι k) : (mk A B).map fst = A := rfl
omit [Fintype ι] [DecidableEq ι] in
theorem snd_mk (A B : Matrix ι ι k) : (mk A B).map snd = B := rfl
omit [Fintype ι] [DecidableEq ι] in
theorem mext {M M' : Matrix ι ι (DualNumber k)} (h1 : M.map fst = M'.map fst) (h2 : M.map snd = M'.map snd) :
    M = M' := by
  ext a b
  · exact congrFun (congrFun h1 a) b
  · exact congrFun (congrFun h2 a) b
omit [DecidableEq ι] in
theorem mfst_mul (M M' : Matrix ι ι (DualNumber k)) : (M * M').map fst = M.map fst * M'.map fst := by
  ext a b
  simp [Matrix.mul_apply, fst_sum]
omit [DecidableEq ι] in
theorem msnd_mul (M M' : Matrix ι ι (DualNumber k)) :
    (M * M').map snd = M.map fst * M'.map snd + M.map snd * M'.map fst := by
  ext a b
  simp [Matrix.mul_apply, snd_sum, Finset.sum_add_distrib, mul_comm]
omit [Fintype ι] in
theorem mfst_one : (1 : Matrix ι ι (DualNumber k)).map fst = 1 := by
  ext a b
  by_cases e : a = b <;> simp [Matrix.one_apply, e]
omit [Fintype ι] in
theorem msnd_one : (1 : Matrix ι ι (DualNumber k)).map snd = 0 := by
  ext a b
  by_cases e : a = b <;> simp [Matrix.one_apply, e]
omit [Fintype ι] [DecidableEq ι] [CommRing k] in
theorem lc_mat [Finite ι] {Γ : Type} [TopologicalSpace Γ] {c : Γ → Matrix ι ι k}
    (h : ∀ a b, IsLocallyConstant fun s => c s a b) : IsLocallyConstant c := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have : ∀ᶠ y in nhds x, ∀ a b, c y a b = c x a b := by
    simp only [Filter.eventually_all]
    exact fun a b => (IsLocallyConstant.iff_eventually_eq _).1 (h a b) x
  exact this.mono fun y hy => Matrix.ext hy
variable {X : Type} [AddCommGroup X] (w : ι → X)
open Classical in
def mask (j : X) (Y : Matrix ι ι k) : Matrix ι ι k := Matrix.of fun a b => if w a - w b = j then Y a b else 0
variable {O : Type} [CommRing O] [Algebra O k] {w} (Φ : FormData O w)
end Mat
section Dual
open Matrix TrivSqZeroExt
variable {O : Type} [CommRing O] [IsLocalRing O] {ι X : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup X] {w : ι → X}
  (Φ : FormData O w) [IsCO O (ResidueField O)] [IsCO O (DualNumber (ResidueField O))]
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {rbar : Γ →* Matrix ι ι (ResidueField O)}
omit [IsCO O (ResidueField O)] in
theorem lift_fst (r : Lift O rbar (DualNumber (ResidueField O))) (s : Γ) : (r.hom s).map fst = rbar s := by
  ext a b
  rw [← r.red, res_dual]; rfl
omit [IsCO O (ResidueField O)] in
theorem lift_lc (r : Lift O rbar (DualNumber (ResidueField O))) : IsLocallyConstant r.hom := by
  refine lc_mat fun a b => IsLocallyConstant.desc _ _ (r.cont a b 2) ?_
  rw [RingHom.injective_iff_ker_eq_bot, Ideal.mk_ker, sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [← res_eq_zero_iff O, res_dual] at hx hy
  rw [Ideal.mem_bot]
  ext <;> simp [hx, hy]
variable [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (r0 : Lift O rbar O)
end Dual
section Framed
open Matrix TrivSqZeroExt
variable {O : Type} [CommRing O] [IsLocalRing O] {ι X : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup X] {w : ι → X}
  (Φ : FormData O w) [IsCO O (ResidueField O)] [IsCO O (DualNumber (ResidueField O))]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] {rbar : Γ →* Matrix ι ι (ResidueField O)}
  [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (r0 : Lift O rbar O)
  (F : Frame Γ) (L : ∀ q, Cond O (rbar.comp (F.ψ q)))
  {B : Type} [CommRing B] [Algebra O B] [IsCO O B] (ρ : ∀ v, Lift O (rbar.comp (F.φ v)) B)
variable {Φ} (hbar : Φ.Normalises rbar)
def ell (j : X) : (Γ × ι × ι) ⊕ (F.T × ι × ι) →
    Module.Dual (ResidueField O) (F.H1c (FormData.adRep hbar j))
  | .inl (s, a, b) =>
    { toFun := fun x => ((x.1.1 s).1 * rbar s) a b
      map_add' := fun x y => by simp [add_mul]
      map_smul' := fun c x => by simp }
  | .inr (v, a, b) =>
    { toFun := fun x => -(x.1.2 v).1 a b
      map_add' := fun x y => by simp [add_comm]
      map_smul' := fun c x => by simp }
include r0 in
theorem rbar_lc : IsLocallyConstant rbar := by
  have := (lift_lc (r0.map (Algebra.ofId O (DualNumber (ResidueField O))))).comp fun M => M.map fst
  convert this using 1
  funext s
  exact (lift_fst _ s).symm
def liftOf (j : X) (x : F.H1c (FormData.adRep hbar j)) : Lift O rbar (DualNumber (ResidueField O)) where
  hom :=
    { toFun := fun s => mk (rbar s) ((x.1.1 s).1 * rbar s)
      map_one' := by
        have h : x.1.1 1 = 0 := by simpa using x.2.2.1 1 1
        refine mext ?_ ?_
        · rw [fst_mk, mfst_one, map_one]
        · rw [snd_mk, msnd_one, h]; simp
      map_mul' := fun s t => by
        have h : (x.1.1 (s * t)).1 = (x.1.1 s).1 + rbar s * (x.1.1 t).1 * rbar s⁻¹ :=
          congrArg Subtype.val (x.2.2.1 s t)
        refine mext ?_ ?_
        · rw [mfst_mul, fst_mk, fst_mk, fst_mk, map_mul]
        · rw [msnd_mul, fst_mk, fst_mk, snd_mk, snd_mk, snd_mk, h, add_mul, mul_assoc _ (rbar s⁻¹), ← map_mul,
            inv_mul_cancel_left, map_mul, add_comm]
          simp only [mul_assoc] }
  cont a b N := (x.2.1.prodMk (rbar_lc r0)).comp fun p =>
    Ideal.Quotient.mk (maximalIdeal (DualNumber (ResidueField O)) ^ N) (mk p.2 (p.1.1 * p.2) a b)
  red s a b := res_dual _
end Framed
end UpperTheory.V.Alg.FramedTangent


