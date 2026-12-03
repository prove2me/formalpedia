-- Prove2me | solution 1 for GlobalTheory.UnApprox.weak_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:29:54.048583+00:00
-- url     : https://prove2.me/submissions/320db2d7-cb32-4768-92e2-f120b7febfb0

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Theorems.hex_9f.hex_3d.Thm_GlobalTheory_UnApprox_exists_seq
import Theorems.hex_24.hex_c5.Thm_GlobalTheory_UnApprox_tendsto_abv
import Theorems.hex_29.hex_c4.Thm_GlobalTheory_UnApprox_exists_denom
import Theorems.hex_eb.hex_9d.Thm_GlobalTheory_UnApprox_conj_mem
import Theorems.hex_57.hex_61.Thm_GlobalTheory_UnApprox_herm_eq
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.UnApprox
open Filter Topology IsDedekindDomain
noncomputable section
namespace GlobalTheory.UnApprox
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (𝔪 : Ideal (𝓞 E)), 𝔪 ≠ ⊥ → IsCoprime 𝔪 (conjI 𝔪) → ∀ (A : GL (Fin r) E) (N : ℕ), ∃ ga : GL (Fin r) E, IsUn X ga ∧ ∃ s : 𝓞 E, IsCoprime (Ideal.span {s}) 𝔪 ∧ ∀ i j, ∃ b ∈ 𝔪 ^ N, (s : E) * ((ga : Matrix (Fin r) (Fin r) E) i j - (A : Matrix (Fin r) (Fin r) E) i j) = (b : E) := by
  intro E _ _ _ r X 𝔪 h𝔪 hco A N
  classical
  obtain ⟨m, hm, m', hm', hmm⟩ := Ideal.isCoprime_iff_exists.1 hco
  have hc : ∀ k : ℕ, IsCoprime (m ^ k) (m' ^ k) := fun k =>
    (show IsCoprime m m' from ⟨1, 1, by rw [_root_.one_mul, _root_.one_mul, hmm]⟩).pow
  choose u u' hu using hc
  let e : ℕ → E := fun k => ((u' k * m' ^ k : 𝓞 E) : E)
  have hG : X.Gmᴴ = X.Gm := by
    ext a b
    rw [Matrix.conjTranspose_apply]
    exact X.Gm_herm b a
  obtain ⟨h, hun, hconv⟩ := exists_seq hG X.Gm_det ((A : Matrix (Fin r) (Fin r) E)ᵀ) e
  have hv1 : ∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal ∣ 𝔪 → ∀ i j,
      Tendsto (fun k => NumberField.HeightOneSpectrum.adicAbv E v
        (h k i j - (A : Matrix (Fin r) (Fin r) E)ᵀ i j)) atTop (𝓝 0) := by
    intro v hv
    have h𝔪v : 𝔪 ≤ v.asIdeal := Ideal.dvd_iff_le.1 hv
    apply hconv
    · refine (tendsto_abv (v := v) (h𝔪v hm) (fun k => -u k)).congr (fun k => ?_)
      congr 1
      have := congrArg (fun z : 𝓞 E => (z : E)) (hu k)
      simp only [e]
      push_cast at this ⊢
      linear_combination (-1 : E) * this
    · refine (tendsto_abv (v := v) (h𝔪v (conj_mem hm'))
        (fun k => IsCMField.ringOfIntegersComplexConj E (u' k))).congr (fun k => ?_)
      congr 1
      rw [← map_pow, ← map_mul, IsCMField.coe_ringOfIntegersComplexConj]
      rfl
  have hN : 𝔪 ^ N ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact pow_ne_zero N (by rwa [Ideal.zero_eq_bot])
  obtain ⟨mu, hmu, hmu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have hmuE : (mu : E) ≠ 0 := by exact_mod_cast hmu0
  have hmupos : ∀ v : HeightOneSpectrum (𝓞 E), 0 < NumberField.HeightOneSpectrum.adicAbv E v (mu : E) :=
    fun v => AbsoluteValue.pos _ hmuE
  have hfin := Ideal.finite_factors (R := 𝓞 E) (I := 𝔪) (by rwa [Ideal.zero_eq_bot])
  have hev : ∀ᶠ k in atTop, ∀ v ∈ {v : HeightOneSpectrum (𝓞 E) | v.asIdeal ∣ 𝔪}, ∀ i j,
      NumberField.HeightOneSpectrum.adicAbv E v (h k i j - (A : Matrix (Fin r) (Fin r) E)ᵀ i j) <
        NumberField.HeightOneSpectrum.adicAbv E v (mu : E) := by
    rw [Filter.eventually_all_finite hfin]
    intro v hv
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    exact (tendsto_order.1 (hv1 v hv i j)).2 _ (hmupos v)
  obtain ⟨k, hk⟩ := hev.exists
  set g : Matrix (Fin r) (Fin r) E := (h k)ᵀ with hgdef
  have hug : gᵀ * X.Gm * g.map star = X.Gm := by
    rw [hgdef, Matrix.transpose_transpose]
    exact hun k
  have hdet : g.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hug
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at this
    exact X.Gm_det this.symm
  have hstar : ∀ z : Fin r → E, star (g *ᵥ z) = g.map star *ᵥ star z := by
    intro z
    ext i
    simp [Matrix.mulVec, dotProduct, star_sum, star_mul']
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero g hdet, ?_, ?_⟩
  · intro x y
    show herm X.Gm (g *ᵥ x) (g *ᵥ y) = herm X.Gm x y
    rw [herm_eq, herm_eq, hstar, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose g x,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc, hug]
  · let y : Fin r × Fin r → E := fun p => (g p.1 p.2 - (A : Matrix (Fin r) (Fin r) E) p.1 p.2) / (mu : E)
    have hy : ∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal ∣ 𝔪 → ∀ p,
        NumberField.HeightOneSpectrum.adicAbv E v (y p) ≤ 1 := by
      intro v hv p
      simp only [y, map_div₀]
      rw [div_le_one (hmupos v)]
      exact (hk v hv p.2 p.1).le
    obtain ⟨s, hs, hsb⟩ := exists_denom h𝔪 y hy
    refine ⟨s, hs, fun i j => ?_⟩
    obtain ⟨b, hb⟩ := hsb (i, j)
    refine ⟨b * mu, Ideal.mul_mem_left _ _ hmu, ?_⟩
    show (s : E) * (g i j - (A : Matrix (Fin r) (Fin r) E) i j) = ((b * mu : 𝓞 E) : E)
    push_cast
    have hb' : (s : E) * ((g i j - (A : Matrix (Fin r) (Fin r) E) i j) / (mu : E)) = b := hb
    rw [mul_div_assoc', div_eq_iff hmuE] at hb'
    linear_combination hb'
end GlobalTheory.UnApprox
