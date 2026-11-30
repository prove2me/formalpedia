-- Prove2me | solution 1 for GlobalTheory.UnApprox.exists_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:43:54.252131+00:00
-- url     : https://prove2.me/submissions/25aec328-7656-43c6-b802-79830ca125b6

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.UnApprox
open Filter Topology IsDedekindDomain
noncomputable section
section Algebra
variable {K : Type} [Field K] {r : ℕ}
variable [StarRing K]
end Algebra
section Arith
variable {E : Type} [Field E] [NumberField E]
private lemma exists_not_mem_mul_isInteger_of_adicAbv_le_one {E : Type} [Field E] [NumberField E] {J : Type} [Fintype J]
    (v : HeightOneSpectrum (𝓞 E)) (y : J → E)
    (hy : ∀ i, NumberField.HeightOneSpectrum.adicAbv E v (y i) ≤ 1) :
    ∃ b : 𝓞 E, b ∉ v.asIdeal ∧ ∀ i, IsLocalization.IsInteger (𝓞 E) ((b : E) * y i) := by
  classical
  have hb := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  obtain ⟨a, ha, j, -, hj⟩ := Ideal.exist_integer_multiples_notMem (K := E) v.isPrime.ne_top
    (Finset.univ : Finset (Option J)) (fun o => o.elim 1 y) (Finset.mem_univ none) one_ne_zero
  obtain ⟨a', ha'⟩ := ha none (Finset.mem_univ _)
  have ha1 : a = (a' : E) := by simpa using ha'.symm
  refine ⟨a', fun hmem => hj ?_, fun i => ?_⟩
  · obtain ⟨c, hc⟩ := ha j (Finset.mem_univ _)
    refine (FractionalIdeal.mem_coeIdeal _).2 ⟨c, ?_, hc⟩
    have hlt : NumberField.HeightOneSpectrum.adicAbv E v (a' : E) < 1 :=
      (IsDedekindDomain.HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := E) v hb a').2 hmem
    have hfj : NumberField.HeightOneSpectrum.adicAbv E v ((fun o : Option J => o.elim 1 y) j) ≤ 1 := by
      cases j with
      | none => simp
      | some i => exact hy i
    apply (IsDedekindDomain.HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := E) v hb c).1
    show NumberField.HeightOneSpectrum.adicAbv E v (algebraMap (𝓞 E) E c) < 1
    rw [hc, map_mul]
    calc _ ≤ NumberField.HeightOneSpectrum.adicAbv E v a * 1 :=
          mul_le_mul_of_nonneg_left hfj (AbsoluteValue.nonneg _ _)
      _ < 1 := by rw [_root_.mul_one, ha1]; exact hlt
  · have := ha (some i) (Finset.mem_univ _)
    rw [ha1] at this
    exact this
variable [IsCMField E]
end Arith
end
end GlobalTheory.UnApprox
end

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
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.UnApprox
theorem _root_.solution {J : Type} [Fintype J] {𝔪 : Ideal (𝓞 E)} (h𝔪 : 𝔪 ≠ ⊥) (y : J → E)
    (hy : ∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal ∣ 𝔪 → ∀ i, NumberField.HeightOneSpectrum.adicAbv E v (y i) ≤ 1) :
    ∃ s : 𝓞 E, IsCoprime (Ideal.span {s}) 𝔪 ∧ ∀ i, ∃ b : 𝓞 E, (s : E) * y i = (b : E) := by
  classical
  let Q : Ideal (𝓞 E) :=
    { carrier := {s | ∀ i, IsLocalization.IsInteger (𝓞 E) ((s : E) * y i)}
      add_mem' := fun {a b} ha hb i => by
        have := IsLocalization.isInteger_add (ha i) (hb i)
        push_cast
        rwa [add_mul]
      zero_mem' := fun i => by
        simpa using (IsLocalization.isInteger_zero : IsLocalization.IsInteger (𝓞 E) (0 : E))
      smul_mem' := fun c {s} hs i => by
        have := IsLocalization.isInteger_smul (a := c) (hs i)
        simp only [smul_eq_mul]
        push_cast
        rw [Algebra.smul_def, ← _root_.mul_assoc] at this
        exact this }
  have htop : Q ⊔ 𝔪 = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have hPbot : P ≠ ⊥ := fun h => h𝔪 (eq_bot_iff.2 (h ▸ le_sup_right.trans hle))
    let v : HeightOneSpectrum (𝓞 E) := ⟨P, hP.isPrime, hPbot⟩
    have hv : v.asIdeal ∣ 𝔪 := Ideal.dvd_iff_le.2 (le_sup_right.trans hle)
    obtain ⟨b, hbv, hbi⟩ := exists_not_mem_mul_isInteger_of_adicAbv_le_one v y (fun i => hy v hv i)
    exact hbv (hle (Ideal.mem_sup_left (show b ∈ Q from hbi)))
  have h1 : (1 : 𝓞 E) ∈ Q ⊔ 𝔪 := by rw [htop]; exact Submodule.mem_top
  obtain ⟨s, hs, m, hm, hsm⟩ := Submodule.mem_sup.1 h1
  refine ⟨s, Ideal.isCoprime_iff_exists.2 ⟨s, Ideal.mem_span_singleton_self s, m, hm, hsm⟩, fun i => ?_⟩
  obtain ⟨b, hb⟩ := hs i
  exact ⟨b, hb.symm⟩
end GlobalTheory.UnApprox
