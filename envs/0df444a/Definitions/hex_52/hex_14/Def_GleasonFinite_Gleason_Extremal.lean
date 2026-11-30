-- Prove2me | Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
-- name    : GleasonFinite_Gleason_Extremal
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:39:33.307322+00:00
-- url     : https://prove2.me/theorems/52141154-a613-4145-aba8-4e43d150f314
-- title:
--   Extremal
-- statement:
--   Definitions and structural lemmas for Extremal, from Zayn Blore (zblore/gleason-finite-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Gleason's theorem in finite-dimensional complex Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Theorems.hex_7b.hex_90.Thm_Gleason_IsFrameFunction_add
public import Theorems.hex_65.hex_bf.Thm_Gleason_IsFrameFunction_sum_triple
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_4b.hex_bf.Thm_Gleason_eq_pole_of_latitude_eq_one
public import Theorems.hex_ff.hex_21.Thm_Gleason_inner_cross_cross
public import Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left
public import Theorems.hex_ae.hex_5a.Thm_Gleason_latitude_le_one
public import Theorems.hex_92.hex_da.Thm_Gleason_norm_sq_add_of_inner_zero
public import Theorems.hex_1b.hex_21.Thm_Gleason_orthonormal_cross
public import Theorems.hex_fc.hex_46.Thm_Gleason_orthonormal_triple_iff
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply


set_option autoImplicit false
@[expose] public section
@[expose] public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
namespace Gleason
noncomputable def rot (p s : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ⟪p, s⟫_ℝ • p + cross p s
lemma norm_eq_one_of_real_inner_self {v : EuclideanSpace ℝ (Fin 3)} (h : ⟪v, v⟫_ℝ = 1) :
    ‖v‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg v]
section Rot
variable {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1)
include hp
lemma inner_rot_rot (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪rot p x, rot p y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have h1 : ⟪cross p x, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_cross_left p x
  have hpp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  simp only [rot, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hpp,
    inner_cross_left, h1, inner_cross_cross, RCLike.conj_to_real]
  rw [real_inner_comm x p]
  ring
end Rot
namespace IsFrameFunction
variable {f g : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}
theorem comp_inner (hf : IsFrameFunction ℝ f W)
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hT : ∀ x y, ⟪T x, T y⟫_ℝ = ⟪x, y⟫_ℝ) : IsFrameFunction ℝ (fun s => f (T s)) W := by
  intro b
  have hb : Orthonormal ℝ fun i => T (b i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hT]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  exact hf.sum_triple hb
end IsFrameFunction
noncomputable def symmetrise (p : EuclideanSpace ℝ (Fin 3)) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  g s + g (rot p s)
section Symmetrise
variable {p : EuclideanSpace ℝ (Fin 3)} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W m M : ℝ}
theorem IsFrameFunction.symmetrise (hg : IsFrameFunction ℝ g W) (hp : ‖p‖ = 1) :
    IsFrameFunction ℝ (Gleason.symmetrise p g) (W + W) :=
  hg.add (hg.comp_inner (inner_rot_rot hp))
end Symmetrise
noncomputable def meridianParam (p q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (1 - ⟪p, q⟫_ℝ ^ 2) / ⟪p, q⟫_ℝ
lemma tangent_ofReal (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    tangent e₁ e₂ (r : ℂ) = r • e₁ := by
  simp [tangent]
lemma inner_lt_one_of_ne {p q : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hq : q ∈ northern p)
    (hqp : q ≠ p) : ⟪p, q⟫_ℝ < 1 := by
  have h1 := latitude_le_one hp hq.1
  rcases eq_or_lt_of_le h1 with h | h
  · exact absurd (eq_pole_of_latitude_eq_one hp hq h) hqp
  · rw [latitude] at h
    nlinarith [hq.2]
theorem exists_motion {p e₀ e₁ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₀, e₁])
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ‖q‖ = 1) (hpq : 0 < ⟪p, q⟫_ℝ) (hqp : q ≠ p) :
    ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ x y, ⟪T x, T y⟫_ℝ = ⟪x, y⟫_ℝ) ∧ T p = q ∧
        T (lift p (tangent e₀ e₁ (meridianParam p q : ℂ))) = p := by
  obtain ⟨hp, he₀, he₁, hpe₀, hpe₁, he₀e₁⟩ := orthonormal_triple_iff.mp he
  have hpp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀]; norm_num
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
  have he₀p : ⟪e₀, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact hpe₀
  have he₁p : ⟪e₁, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact hpe₁
  have he₁e₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₀e₁
  -- the coefficients `a = ⟪p, q⟫`, `b = √(1 − a²)`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ⟪p, q⟫_ℝ := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ hpq
  have ha1 : a < 1 := ha ▸ inner_lt_one_of_ne hp ⟨hq, hpq.le⟩ hqp
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Real.sqrt (1 - a ^ 2) := ⟨_, rfl⟩
  have hb0 : 0 < b := hb ▸ Real.sqrt_pos.mpr ha2
  have hab : a ^ 2 + b ^ 2 = 1 := by rw [hb, Real.sq_sqrt ha2.le]; ring
  -- `w = q − a p ⟂ p` has norm `b`
  have hqp' : ⟪q, p⟫_ℝ = a := by rw [real_inner_comm, ha]
  have hw : ⟪p, q - a • p⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, hpp, ← ha]; ring
  have hwn : ‖q - a • p‖ = b := by
    have h : ‖q - a • p‖ ^ 2 = b ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, hqp', norm_smul, hq, hp, Real.norm_eq_abs,
        abs_of_pos ha0]
      linear_combination (-1 : ℝ) * hab
    exact (sq_eq_sq₀ (norm_nonneg _) hb0.le).mp h
  -- the first frame `(c, d, e₁)` and the second `(p, d', p × d')`
  obtain ⟨c, hc⟩ : ∃ c : EuclideanSpace ℝ (Fin 3), c = a • p + b • e₀ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : EuclideanSpace ℝ (Fin 3), d = (-b) • p + a • e₀ := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d' : EuclideanSpace ℝ (Fin 3), d' = b⁻¹ • (a • p - q) := ⟨_, rfl⟩
  have hcc : ⟪c, c⟫_ℝ = 1 := by
    simp only [hc, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hpp, h00,
      hpe₀, he₀p, RCLike.conj_to_real]
    linear_combination hab
  have hdd : ⟪d, d⟫_ℝ = 1 := by
    simp only [hd, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hpp, h00,
      hpe₀, he₀p, RCLike.conj_to_real]
    linear_combination hab
  have hcd : ⟪c, d⟫_ℝ = 0 := by
    simp only [hc, hd, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hpp,
      h00, hpe₀, he₀p, RCLike.conj_to_real]
    ring
  have hce₁ : ⟪c, e₁⟫_ℝ = 0 := by
    simp only [hc, inner_add_left, inner_smul_left, hpe₁, he₀e₁, RCLike.conj_to_real]; ring
  have hde₁ : ⟪d, e₁⟫_ℝ = 0 := by
    simp only [hd, inner_add_left, inner_smul_left, hpe₁, he₀e₁, RCLike.conj_to_real]; ring
  have h1 : Orthonormal ℝ ![c, d, e₁] :=
    orthonormal_triple_iff.mpr ⟨norm_eq_one_of_real_inner_self hcc,
      norm_eq_one_of_real_inner_self hdd, he₁, hcd, hce₁, hde₁⟩
  have hd'n : ‖d'‖ = 1 := by
    rw [hd', norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb0), ← neg_sub, norm_neg,
      hwn, inv_mul_cancel₀ hb0.ne']
  have hpd' : ⟪p, d'⟫_ℝ = 0 := by
    rw [hd', inner_smul_right, ← neg_sub, inner_neg_right, hw]; ring
  have h2 : Orthonormal ℝ ![p, d', cross p d'] := orthonormal_cross hp hd'n hpd'
  -- the isometry sending the first frame to the second
  obtain ⟨T, hT⟩ : ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      T = (orthonormalBasisOfTriple h1).equiv (orthonormalBasisOfTriple h2) (Equiv.refl _) :=
    ⟨_, rfl⟩
  have hTc : T c = p := by
    have := (orthonormalBasisOfTriple h1).equiv_apply_basis (orthonormalBasisOfTriple h2)
      (Equiv.refl _) 0
    simpa [hT, coe_orthonormalBasisOfTriple] using this
  have hTd : T d = d' := by
    have := (orthonormalBasisOfTriple h1).equiv_apply_basis (orthonormalBasisOfTriple h2)
      (Equiv.refl _) 1
    simpa [hT, coe_orthonormalBasisOfTriple] using this
  -- `p = a c − b d`, so `T p = a p − b d' = q`
  have hpcd : p = a • c - b • d := by
    rw [hc, hd, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      show b * -b = -(b * b) by ring, neg_smul, mul_comm b a]
    calc p = (a * a + b * b) • p := by
          rw [show a * a + b * b = 1 by nlinarith [hab], one_smul]
      _ = _ := by rw [add_smul]; abel
  refine ⟨T, fun x y => T.inner_map_map x y, ?_, ?_⟩
  · rw [hpcd, map_sub, map_smul, map_smul, hTc, hTd, hd', smul_smul, mul_inv_cancel₀ hb0.ne',
      one_smul]
    abel
  · -- `c` is the lift of the meridian point
    have hr : meridianParam p q = b / a := by rw [meridianParam, ← ha, ← hb]
    have hlift : lift p (tangent e₀ e₁ (meridianParam p q : ℂ)) = c := by
      rw [tangent_ofReal, hr]
      have hv : ⟪p, (b / a) • e₀⟫_ℝ = 0 := by rw [inner_smul_right, hpe₀, mul_zero]
      have hn2 : ‖p + (b / a) • e₀‖ ^ 2 = (a⁻¹) ^ 2 := by
        rw [norm_sq_add_of_inner_zero hp hv, norm_smul, he₀, mul_one, Real.norm_eq_abs,
          abs_of_pos (div_pos hb0 ha0), div_pow, inv_pow, inv_eq_one_div,
          eq_div_iff (pow_ne_zero 2 ha0.ne'), add_mul, one_mul,
          div_mul_cancel₀ _ (pow_ne_zero 2 ha0.ne')]
        exact hab
      have hn : ‖p + (b / a) • e₀‖ = a⁻¹ :=
        (sq_eq_sq₀ (norm_nonneg _) (inv_pos.mpr ha0).le).mp hn2
      rw [lift, hn, inv_inv, smul_add, smul_smul, mul_div_cancel₀ _ ha0.ne', hc]
    rw [hlift, hTc]
open Classical in
/-- **The rigid motion**, as a total function: the choice of `exists_motion` where its
hypotheses hold, the identity elsewhere. -/
noncomputable def motion (p e₀ e₁ q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  if h : Orthonormal ℝ ![p, e₀, e₁] ∧ ‖q‖ = 1 ∧ 0 < ⟪p, q⟫_ℝ ∧ q ≠ p then
    Classical.choose (exists_motion h.1 h.2.1 h.2.2.1 h.2.2.2)
  else id
section Motion
variable {p e₀ e₁ q : EuclideanSpace ℝ (Fin 3)}
end Motion
namespace IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}
end IsFrameFunction
end Gleason
end


