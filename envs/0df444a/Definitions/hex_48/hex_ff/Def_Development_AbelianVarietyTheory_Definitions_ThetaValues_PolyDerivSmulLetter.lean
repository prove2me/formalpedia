-- Prove2me | Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PolyDerivSmulLetter
-- name    : Development_AbelianVarietyTheory_Definitions_ThetaValues_PolyDerivSmulLetter
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:41:09.372152+00:00
-- url     : https://prove2.me/theorems/48ff61bc-6e7b-5cdc-93dd-c263df2f003e
-- title:
--   Poly Deriv Smul Letter
-- statement:
--   Definitions and structural lemmas for Poly Deriv Smul Letter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/PolyDerivSmulLetter.lean

import Mathlib
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_56.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsIntegralCc
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_02.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PolyDerivMonomialOne
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Theorems.hex_35.hex_cd.Thm_GlobalTheory_Harm_partOf_eq_add
import Theorems.hex_18.hex_c1.Thm_GlobalTheory_HyperbolicCusp_hyperbolicFlagData_base_point
import Theorems.hex_33.hex_bc.Thm_P2M_GlobalTheory_HyperbolicCusp_flagData__0_7f44c0f7e92f
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ce.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_FD_cc_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f8.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_I2_polyDeriv_add
import Theorems.hex_5b.hex_6b.Thm_ReciprocityTheory_ChartRestriction_G_I2_polyDeriv_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
namespace GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
def per (x : Frame X.Ψ r) (v : Fin r → E) : X.Ψ × Fin r → ℂ := fun p =>
  if (p.2 : ℕ) < X.p0 then hermC p.1.1 X.Gm (FD.col (mat x p.1) p.2) (Data.emb p.1.1 v)
  else ((mat x p.1)⁻¹ *ᵥ Data.emb p.1.1 v) p.2
def rowType (p : X.Ψ × Fin r) : E →+* ℂ :=
  if (p.2 : ℕ) < X.p0 then ComplexEmbedding.conjugate p.1.1 else p.1.1
theorem per_of_lt (x : Frame X.Ψ r) (v : Fin r → E) (τ : X.Ψ) {a : Fin r} (h : (a : ℕ) < X.p0) :
    per X x v (τ, a) = hermC τ.1 X.Gm (FD.col (mat x τ) a) (Data.emb τ.1 v) := if_pos h
theorem per_of_le (x : Frame X.Ψ r) (v : Fin r → E) (τ : X.Ψ) {a : Fin r} (h : X.p0 ≤ (a : ℕ)) :
    per X x v (τ, a) = ((mat x τ)⁻¹ *ᵥ Data.emb τ.1 v) a := if_neg (not_lt.2 h)
theorem per_add (x : Frame X.Ψ r) (u v : Fin r → E) :
    per X x (u + v) = per X x u + per X x v := by
  funext p
  have h : Data.emb p.1.1 (u + v) = Data.emb p.1.1 u + Data.emb p.1.1 v := by
    funext a; simp [Data.emb]
  simp only [per, Pi.add_apply, h]
  split_ifs
  · simp [hermC, mul_add, Finset.sum_add_distrib]
  · rw [mulVec_add, Pi.add_apply]
theorem per_smul (x : Frame X.Ψ r) (α : E) (v : Fin r → E) (p : X.Ψ × Fin r) :
    per X x (α • v) p = rowType X p α * per X x v p := by
  have h : Data.emb p.1.1 (α • v) = p.1.1 α • Data.emb p.1.1 v := by
    funext a; simp [Data.emb]
  simp only [per, rowType, h]
  split_ifs
  · simp only [hermC, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum,
      ComplexEmbedding.conjugate_coe_eq]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
theorem per_ratSmul (x : Frame X.Ψ r) (q : ℚ) (v : Fin r → E) :
    per X x (q • v) = q • per X x v := by
  funext p
  rw [← Rat.cast_smul_eq_qsmul E, per_smul, map_ratCast, Pi.smul_apply, Rat.smul_def]
def perLin (x : Frame X.Ψ r) : (Fin r → E) →ₗ[ℚ] (X.Ψ × Fin r → ℂ) where
  toFun := per X x
  map_add' := per_add X x
  map_smul' := per_ratSmul X x
@[simp] theorem perLin_apply (x : Frame X.Ψ r) (v : Fin r → E) : perLin X x v = per X x v := rfl
@[simp] theorem per_zero (x : Frame X.Ψ r) : per X x 0 = 0 := map_zero (perLin X x)
def EF (u v : Fin r → E) : ℚ := EFf (X.κ0 / 2) X.Gm u v
theorem EF_def (u v : Fin r → E) :
    EF X u v = Algebra.trace ℚ E (-(X.κ0 / 2) * herm X.Gm u v) := rfl
variable {g : ℕ}
def IsSympl (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) : Prop :=
  ∀ a b, EF X (bas a) (bas b) = -(omegaStd a b : ℤ)
section Periods
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r)
def perMat (s : Fin g → Fin g ⊕ Fin g) (x : Frame X.Ψ r) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun i k => per X x (bas (Pi.single (s k) 1)) (idx i)
def hMat (x : Frame X.Ψ r) : Matrix (Fin g) (Fin g) ℂ := (perMat X bas idx Sum.inl x)⁻¹
def tauMat (x : Frame X.Ψ r) : Matrix (Fin g) (Fin g) ℂ :=
  hMat X bas idx x * perMat X bas idx Sum.inr x
def imInv (x : Frame X.Ψ r) : Matrix (Fin g) (Fin g) ℂ :=
  (((tauMat X bas idx x).map Complex.im)⁻¹).map fun t : ℝ => (t : ℂ)
@[simp] theorem perMat_apply (s : Fin g → Fin g ⊕ Fin g) (x : Frame X.Ψ r) (i k : Fin g) :
    perMat X bas idx s x i k = per X x (bas (Pi.single (s k) 1)) (idx i) := rfl
def canFn (a b : Fin g → ℝ) (x : Frame X.Ψ r) (z : Fin g → ℂ) : ℂ :=
  cexp (Real.pi / 2 * ((hMat X bas idx x *ᵥ z) ⬝ᵥ imInv X bas idx x *ᵥ (hMat X bas idx x *ᵥ z))) *
    thetaChar (tauMat X bas idx x) (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (hMat X bas idx x *ᵥ z)
end Periods
section Rows
def rowIdx {p q r : ℕ} (hr : p + q = r) : Fin q ⊕ Fin p ≃ Fin r :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr hr)))
@[simp] theorem rowIdx_inl {p q r : ℕ} (hr : p + q = r) (i : Fin q) :
    (rowIdx hr (Sum.inl i) : ℕ) = p + i := rfl
@[simp] theorem rowIdx_inr {p q r : ℕ} (hr : p + q = r) (i : Fin p) :
    (rowIdx hr (Sum.inr i) : ℕ) = p - 1 - i := by
  change p - (i + 1) = _
  omega
variable {q0 : ℕ} (hr : X.p0 + q0 = r)
def rowOf : X.Ψ × (Fin q0 ⊕ Fin X.p0) ≃ X.Ψ × Fin r := Equiv.prodCongr (Equiv.refl _) (rowIdx hr)
@[simp] theorem rowOf_apply (τ : X.Ψ) (ρ : Fin q0 ⊕ Fin X.p0) :
    rowOf X hr (τ, ρ) = (τ, rowIdx hr ρ) := rfl
def wtOf (c : X.Ψ → Fin q0 → ℕ) (c' : X.Ψ → Fin X.p0 → ℕ) (n : ℕ) : Wt X.Ψ r := fun τ a =>
  Sum.elim (fun i => (Harm.partOf (c τ) i : ℤ) + (n / 2 : ℕ))
    (fun i => -(Harm.partOf (c' τ) i : ℤ) - (n / 2 : ℕ)) ((rowIdx hr).symm a)
@[simp] theorem wtOf_inl (c : X.Ψ → Fin q0 → ℕ) (c' : X.Ψ → Fin X.p0 → ℕ) (n : ℕ) (τ : X.Ψ)
    (i : Fin q0) :
    wtOf X hr c c' n τ (rowIdx hr (Sum.inl i)) = (Harm.partOf (c τ) i : ℤ) + (n / 2 : ℕ) := by
  rw [wtOf, Equiv.symm_apply_apply, Sum.elim_inl]
@[simp] theorem wtOf_inr (c : X.Ψ → Fin q0 → ℕ) (c' : X.Ψ → Fin X.p0 → ℕ) (n : ℕ) (τ : X.Ψ)
    (i : Fin X.p0) :
    wtOf X hr c c' n τ (rowIdx hr (Sum.inr i)) = -(Harm.partOf (c' τ) i : ℤ) - (n / 2 : ℕ) := by
  rw [wtOf, Equiv.symm_apply_apply, Sum.elim_inr]
end Rows
section Series
variable {q0 : ℕ} (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
  (idx : Fin g ≃ X.Ψ × Fin r)
def letterDir {n : ℕ} (l : Harm.Var X.Ψ q0 X.p0 (Fin n)) : Fin n → Fin g → ℂ :=
  Pi.single l.2.2 (Pi.single (idx.symm (rowOf X hr (l.1, l.2.1))) 1)
def thFr (n : ℕ) (a b : Fin n → Fin g → ℝ) (P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n))
    (x : Frame X.Ψ r) : ℂ :=
  (hMat X bas idx x).det ^ (n / 2) *
    polyDeriv P (letterDir X hr idx) (fun z => ∏ k, canFn X bas idx (a k) (b k) x (z k)) 0
variable (n : ℕ) (a b : Fin n → Fin g → ℝ)
theorem thFr_add (P Q : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)) :
    thFr X hr bas idx n a b (P + Q) = thFr X hr bas idx n a b P + thFr X hr bas idx n a b Q := by
  funext x
  simp only [thFr, I2.polyDeriv_add, mul_add, Pi.add_apply]
theorem thFr_smul (c : ℂ) (P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)) :
    thFr X hr bas idx n a b (c • P) = c • thFr X hr bas idx n a b P := by
  funext x
  simp only [thFr, I2.polyDeriv_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
def thFrLin : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n) →ₗ[ℂ] (Frame X.Ψ r → ℂ) where
  toFun := thFr X hr bas idx n a b
  map_add' := thFr_add X hr bas idx n a b
  map_smul' := thFr_smul X hr bas idx n a b
@[simp] theorem thFrLin_apply (P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)) :
    thFrLin X hr bas idx n a b P = thFr X hr bas idx n a b P := rfl
@[simp] theorem thFr_zero : thFr X hr bas idx n a b 0 = 0 := map_zero (thFrLin X hr bas idx n a b)
end Series
section Diagonal
def diagFr (d : X.Ψ → Fin r → ℂ) : Frame X.Ψ r := fun τ => Matrix.diagonal (d τ)
def rowFac (d : X.Ψ → Fin r → ℂ) (p : X.Ψ × Fin r) : ℂ :=
  if (p.2 : ℕ) < X.p0 then d p.1 p.2 else (d p.1 p.2)⁻¹
variable {X} {d : X.Ψ → Fin r → ℂ} (hd : ∀ τ a, d τ a ≠ 0)
include hd
theorem rowFac_ne_zero (p : X.Ψ × Fin r) : rowFac X d p ≠ 0 := by
  unfold rowFac
  split_ifs
  · exact hd _ _
  · exact inv_ne_zero (hd _ _)
theorem per_rmul_diagFr (x : Frame X.Ψ r) (v : Fin r → E) (p : X.Ψ × Fin r) :
    per X (rmul x (diagFr X d)) v p = rowFac X d p * per X x v p := by
  have hm : mat (rmul x (diagFr X d)) p.1 = mat x p.1 * Matrix.diagonal (d p.1) := rfl
  have hi : (Matrix.diagonal (d p.1))⁻¹ = Matrix.diagonal fun a => (d p.1 a)⁻¹ :=
    Matrix.inv_eq_left_inv (by simp [diagonal_mul_diagonal, hd])
  simp only [per, rowFac, hm]
  split_ifs
  · simp only [hermC, FD.col, mul_diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [Matrix.mul_inv_rev, ← mulVec_mulVec, hi, mulVec_diagonal]
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (x : Frame X.Ψ r)
theorem perMat_rmul_diagFr (s : Fin g → Fin g ⊕ Fin g) :
    perMat X bas idx s (rmul x (diagFr X d)) =
      Matrix.diagonal (fun i => rowFac X d (idx i)) * perMat X bas idx s x := by
  ext i k
  rw [diagonal_mul, perMat_apply, perMat_apply, per_rmul_diagFr hd]
theorem hMat_rmul_diagFr : hMat X bas idx (rmul x (diagFr X d)) =
    hMat X bas idx x * Matrix.diagonal fun i => (rowFac X d (idx i))⁻¹ := by
  rw [hMat, perMat_rmul_diagFr hd, Matrix.mul_inv_rev, hMat]
  congr 1
  exact Matrix.inv_eq_left_inv (by simp [diagonal_mul_diagonal, rowFac_ne_zero hd])
end Diagonal
namespace Gauss
open HyperbolicCusp
open ReciprocityTheory.ChartRestriction.G.I2.TiledBoundaries (E4)
def vec (m : Fin 2 ⊕ Fin 2 → ℤ) : Fin 2 → E4 :=
  ![m (Sum.inl 0) - m (Sum.inr 0) * ii, m (Sum.inl 1) + m (Sum.inr 1) * ii]
theorem vec_mem (m : Fin 2 ⊕ Fin 2 → ℤ) : vec m ∈ flagData.Λ := by
  rw [flagData_Λ]
  intro a
  fin_cases a
  · exact (isIntegral_intCast _).sub ((isIntegral_intCast _).mul ii_isIntegral)
  · exact (isIntegral_intCast _).add ((isIntegral_intCast _).mul ii_isIntegral)
theorem EF_vec (m m' : Fin 2 ⊕ Fin 2 → ℤ) :
    EF flagData (vec m) (vec m') = -(omegaStd m m' : ℤ) := by
  have hc (a : ℤ) : cc (a : E4) = a := map_intCast (IsCMField.complexConj E4) a
  have hadd (u v : E4) : cc (u + v) = cc u + cc v := map_add (IsCMField.complexConj E4) u v
  have h := trace_eq (-(m (.inl 0) * m' (.inl 0) + m (.inr 0) * m' (.inr 0) -
    m (.inl 1) * m' (.inl 1) - m (.inr 1) * m' (.inr 1) : ℤ)) (-(omegaStd m m' : ℤ))
  rw [← h, EF_def, flagData_κ0, flagData_Gm, herm_gm]
  congr 1
  simp only [vec, cons_val_zero, cons_val_one, cc_sub, hadd, cc_mul, hc, cc_ii, omegaStd,
    Fin.sum_univ_two]
  push_cast
  linear_combination (ii / 2 * (-(m (.inr 0) * m' (.inr 0) : E4) + m (.inr 1) * m' (.inr 1))) *
    ii_mul_ii
def vecLin : (Fin 2 ⊕ Fin 2 → ℤ) →ₗ[ℤ] flagData.Λ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun m => ⟨vec m, vec_mem m⟩
      map_zero' := by ext a; fin_cases a <;> simp [vec]
      map_add' := fun m m' => by ext a; fin_cases a <;> simp [vec] <;> ring }
theorem vecLin_bijective : Function.Bijective vecLin := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro m hm
    have h0 : vec m = 0 := congrArg Subtype.val hm
    have h (m' : Fin 2 ⊕ Fin 2 → ℤ) : omegaStd m m' = 0 := by
      have := EF_vec m m'
      rw [h0, EF_def] at this
      simpa [herm] using this
    funext j
    rcases j with j | j
    · simpa [omegaStd, Pi.single_apply] using h (Pi.single (Sum.inr j) 1)
    · simpa [omegaStd, Pi.single_apply] using h (Pi.single (Sum.inl j) 1)
  · rintro ⟨v, hv⟩
    have hv' : v ∈ lat := flagData_Λ ▸ hv
    obtain ⟨m₀, n₀, h₀⟩ := exists_int_of_isIntegral (hv' 0)
    obtain ⟨m₁, n₁, h₁⟩ := exists_int_of_isIntegral (hv' 1)
    refine ⟨Sum.elim ![m₀, m₁] ![-n₀, n₁], Subtype.ext ?_⟩
    change vec _ = v
    funext a
    fin_cases a <;> simp [vec, h₀, h₁]
def bas : (Fin 2 ⊕ Fin 2 → ℤ) ≃ₗ[ℤ] flagData.Λ := LinearEquiv.ofBijective vecLin vecLin_bijective
instance : Unique flagData.Ψ :=
  have hne : Nonempty flagData.Ψ := by
    obtain ⟨τ⟩ : Nonempty (E4 →+* ℂ) := inferInstance
    by_cases h : τ ∈ flagData.Ψ
    · exact ⟨⟨τ, h⟩⟩
    · exact ⟨⟨_, not_not.1 (mt (flagData.cmType τ).2 h)⟩⟩
  { default := Classical.choice hne
    uniq := fun τ => Subtype.ext <| RingHom.ext fun z => by
      obtain ⟨p, q, rfl⟩ := exists_rat z
      simp [emb_ii_eq] }
def idx : Fin 2 ≃ flagData.Ψ × Fin 2 := (Equiv.uniqueProd _ _).symm
theorem hr : flagData.p0 + 1 = 2 := by rw [hyperbolicFlagData_base_point]
def one : Frame flagData.Ψ 2 := fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)
theorem per_one (v : Fin 2 → E4) (τ : flagData.Ψ) :
    per flagData one v (τ, 0) = conj (τ.1 (v 0)) ∧ per flagData one v (τ, 1) = τ.1 (v 1) := by
  have hm : mat one τ = 1 := rfl
  rw [per_of_lt _ _ _ _ (by simp [hyperbolicFlagData_base_point]), per_of_le _ _ _ _ (by simp [hyperbolicFlagData_base_point]), hm,
    flagData_Gm]
  simp [hermC, FD.col, gm, Data.emb, Fin.sum_univ_two]
theorem perMat_one : perMat flagData bas idx Sum.inl one = 1 ∧
    perMat flagData bas idx Sum.inr one = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h0 (m) : per flagData one (bas m) (idx 0) = _ := (per_one (vec m) default).1
  have h1 (m) : per flagData one (bas m) (idx 1) = _ := (per_one (vec m) default).2
  constructor <;> ext i k <;> fin_cases i <;> fin_cases k <;> simp [h0, h1, vec, emb_ii_eq]
theorem hMat_one : hMat flagData bas idx one = 1 := by rw [hMat, perMat_one.1, inv_one]
end Gauss
example : rowIdx (show 2 + 1 = 3 from rfl) (Sum.inr 0) = 1 ∧
    rowIdx (show 2 + 1 = 3 from rfl) (Sum.inr 1) = 0 ∧
    rowIdx (show 2 + 1 = 3 from rfl) (Sum.inl 0) = 2 := by decide
example (τ : HyperbolicCusp.flagData.Ψ) :
    wtOf HyperbolicCusp.flagData Gauss.hr (fun _ _ => 3) (fun _ _ => 5) 4 τ = ![-7, 5] := by
  have hp := HyperbolicCusp.hyperbolicFlagData_base_point
  funext a
  obtain ⟨i | i, rfl⟩ := (rowIdx Gauss.hr).surjective a
  · have : rowIdx Gauss.hr (Sum.inl i) = 1 := Fin.ext (by simp [hp])
    rw [wtOf_inl, this, Harm.partOf_eq_add, dif_neg (by omega)]
    rfl
  · have : rowIdx Gauss.hr (Sum.inr i) = 0 := Fin.ext (by simp [hp])
    rw [wtOf_inr, this, Harm.partOf_eq_add, dif_neg (by omega)]
    rfl
example : EF HyperbolicCusp.flagData ![1, 0] ![-HyperbolicCusp.ii, 0] = -1 := by
  simpa [Gauss.vec, omegaStd] using
    Gauss.EF_vec (Pi.single (Sum.inl 0) 1) (Pi.single (Sum.inr 0) 1)
example : hMat HyperbolicCusp.flagData Gauss.bas Gauss.idx
    (rmul Gauss.one (diagFr _ fun _ => ![2, 3])) = Matrix.diagonal ![2⁻¹, 3] := by
  rw [hMat_rmul_diagFr (fun _ a => by fin_cases a <;> simp), Gauss.hMat_one, Matrix.one_mul]
  congr 1
  funext i
  fin_cases i <;> simp [rowFac, Gauss.idx, HyperbolicCusp.hyperbolicFlagData_base_point]
end
end GlobalTheory.ThFr


