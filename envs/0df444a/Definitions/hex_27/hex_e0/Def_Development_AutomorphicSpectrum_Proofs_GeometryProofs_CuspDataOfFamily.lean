-- Prove2me | Definitions.hex_27.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspDataOfFamily
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspDataOfFamily
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:52:39.686737+00:00
-- url     : https://prove2.me/theorems/27e0a717-5669-5e69-a498-6a88e0a3c5e9
-- title:
--   Cusp Data Of Family
-- statement:
--   Definitions and structural lemmas for Cusp Data Of Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspDataOfFamily.lean

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b2.hex_23.Thm_LevelTowerAlt_ip_conj
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
section Ip
variable (R : RiemLat E g Λ)
theorem ip_add_right (x y y' : Fin g → ℂ) : R.ip x (y + y') = R.ip x y + R.ip x y' := by
  simp [RiemLat.ip, add_dotProduct]
theorem ip_smul_right (c : ℂ) (x y : Fin g → ℂ) : R.ip x (c • y) = c * R.ip x y := by
  simp [RiemLat.ip, smul_dotProduct]
theorem ip_conj (x y : Fin g → ℂ) : starRingEnd ℂ (R.ip x y) = R.ip y x := by
  show star (y ⬝ᵥ R.Hm *ᵥ star x) = x ⬝ᵥ R.Hm *ᵥ star y
  rw [← star_dotProduct_star, star_mulVec, star_star, R.herm.eq, dotProduct_mulVec]
def ipL (x : Fin g → ℂ) : (Fin g → ℂ) →ₗ[ℂ] ℂ where
  toFun := R.ip x
  map_add' := ip_add_right R x
  map_smul' c y := ip_smul_right R c x y
theorem ip_add_left (x x' y : Fin g → ℂ) : R.ip (x + x') y = R.ip x y + R.ip x' y := by
  rw [← ip_conj R y, ip_add_right, map_add, ip_conj, ip_conj]
theorem ip_smul_left (c : ℂ) (x y : Fin g → ℂ) : R.ip (c • x) y = starRingEnd ℂ c * R.ip x y := by
  rw [← ip_conj R y, ip_smul_right, map_mul, ip_conj]
theorem ip_self_pos {x : Fin g → ℂ} (hx : x ≠ 0) : 0 < (R.ip x x).re := R.pos x hx
theorem ip_self_nonneg (x : Fin g → ℂ) : 0 ≤ (R.ip x x).re := by
  by_cases hx : x = 0
  · subst hx
    simp [RiemLat.ip]
  · exact (ip_self_pos R hx).le
theorem ip_self_eq_zero {x : Fin g → ℂ} (h : R.ip x x = 0) : x = 0 := by
  by_contra hx
  have := ip_self_pos R hx
  rw [h] at this
  simp at this
def TanSp (_ : RiemLat E g Λ) : Type := Fin g → ℂ
instance : AddCommGroup (TanSp R) := inferInstanceAs (AddCommGroup (Fin g → ℂ))
instance : Module ℂ (TanSp R) := inferInstanceAs (Module ℂ (Fin g → ℂ))
def core : InnerProductSpace.Core ℂ (TanSp R) where
  inner x y := R.ip x y
  conj_inner_symm x y := ip_conj R y x
  re_inner_nonneg x := ip_self_nonneg R x
  add_left x y z := ip_add_left R x y z
  smul_left x y r := ip_smul_left R r x y
  definite x h := ip_self_eq_zero R h
theorem exists_frame (S : Submodule ℂ (Fin g → ℂ)) (m : ℕ) (h : Module.finrank ℂ S = m) :
    ∃ e : Fin m → Fin g → ℂ, (∀ c, e c ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∑ c, starRingEnd ℂ (R.ip (e c) x) * R.ip (e c) y = R.ip x y := by
  letI : NormedAddCommGroup (TanSp R) := (core R).toNormedAddCommGroup
  letI : InnerProductSpace ℂ (TanSp R) := InnerProductSpace.ofCore (core R).toCore
  letI : FiniteDimensional ℂ (TanSp R) := inferInstanceAs (FiniteDimensional ℂ (Fin g → ℂ))
  let S' : Submodule ℂ (TanSp R) := S
  have h' : Module.finrank ℂ S' = m := h
  let b := (stdOrthonormalBasis ℂ S').reindex (finCongr h')
  refine ⟨fun c => ((b c : S') : TanSp R), fun c => (b c).2, fun x hx y hy => ?_⟩
  have key := b.sum_inner_mul_inner (⟨x, hx⟩ : S') (⟨y, hy⟩ : S')
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) key
  exact congrArg (· * R.ip (((b c : S') : TanSp R)) y) (ip_conj R (((b c : S') : TanSp R)) x)
end Ip
section Eig
variable (R : RiemLat E g Λ)
omit [IsCMField E] in

theorem emb_injective (s : 𝓞 E →+* ℂ) : Function.Injective s := by
  have hc : (RingHom.ker s).comap (algebraMap ℤ (𝓞 E)) = ⊥ := by
    rw [RingHom.comap_ker]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective_int _)
  exact (RingHom.injective_iff_ker_eq_bot s).2 (Ideal.eq_bot_of_comap_eq_bot hc)
def extEmb (s : 𝓞 E →+* ℂ) : E →+* ℂ := IsFractionRing.lift (emb_injective s)
open Classical in

def frame (s : 𝓞 E →+* ℂ) (m : ℕ) : Fin m → Fin g → ℂ :=
  if h : Module.finrank ℂ (eigSp R.B s) = m then (exists_frame R _ m h).choose else 0
def lieOf (s : 𝓞 E →+* ℂ) (m : ℕ) (v : Λ) : Fin m → ℂ :=
  fun c => R.ip (frame R s m c) (eigComp R.B s (R.P v))
def lieL (s : 𝓞 E →+* ℂ) (m : ℕ) : (Fin g → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
  LinearMap.pi fun c => ipL R (frame R s m c)
end Eig
section Family
variable {K : Type} {J : K → Type} {Ψ : Type}
open Classical in

def normFam (T : Set ((Σ k, J k) → ℂ)) (R : ((Σ k, J k) → ℂ) → RiemLat E g Λ) (w : (Σ k, J k) → ℂ) (v : Λ) : ℝ :=
  if w ∈ T then (R w).normSq v else 0
open Classical in

def lieFam (T : Set ((Σ k, J k) → ℂ)) (R : ((Σ k, J k) → ℂ) → RiemLat E g Λ) (emb : Ψ → (𝓞 E →+* ℂ)) (m : ℕ)
    (w : (Σ k, J k) → ℂ) (τ : Ψ) (v : Λ) : Fin m → ℂ :=
  if w ∈ T then lieOf (R w) (emb τ) m v else 0
variable {T : Set ((Σ k, J k) → ℂ)} {R : ((Σ k, J k) → ℂ) → RiemLat E g Λ} {w : (Σ k, J k) → ℂ}
end Family
end GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin


