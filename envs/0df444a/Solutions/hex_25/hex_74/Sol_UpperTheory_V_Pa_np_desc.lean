-- Prove2me | solution 1 for UpperTheory.V.Pa.np_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:41:02.33752+00:00
-- url     : https://prove2.me/submissions/da6dea06-339a-4688-a62b-7d93e66b487d

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_e2.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_CocPl
import Definitions.hex_5b.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_RhoHom
import Definitions.hex_5e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_AmFin
import Definitions.hex_b0.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_NpDesc
import Theorems.hex_4b.hex_0b.Thm_P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_da.hex_32.Thm_UpperTheory_V_Pa_DD_map_a
import Theorems.hex_79.hex_88.Thm_UpperTheory_V_Pa_DD_map_ep
import Theorems.hex_f5.hex_5d.Thm_UpperTheory_V_Pa_DD_map_eta
import Theorems.hex_00.hex_81.Thm_UpperTheory_V_Pa_am_fin
import Theorems.hex_bd.hex_32.Thm_UpperTheory_V_Pa_coc_pl
import Theorems.hex_7f.hex_cd.Thm_UpperTheory_V_Pa_rho_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_07.hex_50.Thm_UpperTheory_V_W_Det_mem_ker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Pa.DD.map_a
attribute [local simp] UpperTheory.V.Pa.DD.map_ep
attribute [local simp] UpperTheory.V.Pa.DD.map_eta
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
private theorem np_desc_sep {K : Type} [Field K] (a : PowerSeries K)
    (h : ∀ m : ℕ, a ∈ (Ideal.span {(PowerSeries.X : PowerSeries K)}) ^ m) : a = 0 := by
  ext i
  have := h (i + 1)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at this
  simpa using this i (Nat.lt_succ_self i)
end

set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G' : Glob l L) (g : G.Hom G') (n : ℕ) (x : NP G.frame n) (k : Kap x) (H : Subgroup G.Γ) [H.Normal], IsOpen (H : Set G.Γ) → H ≤ G.η.ker → x.UnipOn H → g.p.ker = PL l H → (∃ ρ' : G'.G₀ →* GL (Fin n) x.A, ∀ a, ρ' (g.p₀ a) = x.ρ a) ∧ ∃ κ' : Fin k.g → G'.G₀ → Matrix (Fin n) (Fin n) x.A, ∀ j a, κ' j (g.p₀ a) = k.κ j a := by
  intro l _ L G G' g n x k H _ hH hη hU hker
  have hρ : ∀ d, x.ρX x.A d = mat x.ρ d := by
    intro d
    ext i j
    simp [NP.ρX]
  obtain ⟨hR, -, -, -⟩ := rho_hom l G.frame n x k x.A
  have hl : (l : x.A) = 0 := by
    have := (am_fin l G.frame n x 0 0).2.2.2.2.1
    simpa using this
  have hunip : ∀ (m : ℕ) (h : G.G₀), (h : G.Γ) ∈ H → ∃ e, ∀ i j,
      (x.ρX x.A (h ^ l ^ e) - 1) i j ∈ (Ideal.span {algebraMap x.A x.A x.t}) ^ m := by
    intro m h hh
    obtain ⟨e, he⟩ := hU m h hh
    refine ⟨e, fun i j => ?_⟩
    rw [hρ, show algebraMap x.A x.A x.t = x.t from rfl, Ideal.span_singleton_pow]
    exact he i j
  have sep : ∀ a : x.A, (∀ m, a ∈ (Ideal.span {algebraMap x.A x.A x.t}) ^ m) → a = 0 :=
    fun a h => np_desc_sep a h
  have key : ∀ d : G.G₀, g.p₀ d = 1 → x.ρ d = 1 ∧ ∀ j, k.κ j d = 0 := by
    intro d hd
    have hdP : (d : G.Γ) ∈ PL l H := by
      rw [← hker, MonoidHom.mem_ker, ← Glob.Hom.coe_p₀, hd]
      rfl
    constructor
    · have h0 := (coc_pl l L G n x.A _ (x.ρX x.A) (fun _ => 0) H hH hη hl hR.1 hR.2.1 hR.2.2 hunip
        (fun i j N => IsLocallyConstant.const _) (fun a b => by simp)).2 d hdP
      apply Units.ext
      have hm : x.ρX x.A d = 1 :=
        Matrix.ext fun i j => sub_eq_zero.mp (sep _ (fun m => (h0 m i j).1))
      rw [hρ] at hm
      exact hm
    · intro j
      have hj := (coc_pl l L G n x.A _ (x.ρX x.A) (k.κ j) H hH hη hl hR.1 hR.2.1 hR.2.2 hunip
        (k.mem j).2.1 (k.mem j).2.2.1).2 d hdP
      exact Matrix.ext fun a b => sep _ (fun m => (hj m a b).2)
  have hkerρ : g.p₀.ker ≤ x.ρ.ker := fun d hd => (key d hd).1
  let e := QuotientGroup.quotientKerEquivOfSurjective g.p₀ g.p₀_surj
  refine ⟨⟨(QuotientGroup.lift g.p₀.ker x.ρ hkerρ).comp e.symm.toMonoidHom, fun a => ?_⟩,
    ⟨fun j b => k.κ j (Classical.choose (g.p₀_surj b)), fun j a => ?_⟩⟩
  · have hs : e.symm (g.p₀ a) = (QuotientGroup.mk a : G.G₀ ⧸ g.p₀.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    show QuotientGroup.lift g.p₀.ker x.ρ hkerρ (e.symm (g.p₀ a)) = x.ρ a
    rw [hs]
    rfl
  · have hc : g.p₀ (Classical.choose (g.p₀_surj (g.p₀ a))) = g.p₀ a :=
      Classical.choose_spec (g.p₀_surj (g.p₀ a))
    set c := Classical.choose (g.p₀_surj (g.p₀ a))
    have hd : g.p₀ (c⁻¹ * a) = 1 := by rw [map_mul, map_inv, hc, inv_mul_cancel]
    have h3 := (k.mem j).2.2.1 c (c⁻¹ * a)
    rw [mul_inv_cancel_left, (key _ hd).2 j] at h3
    simp at h3
    exact h3.symm
end UpperTheory.V.Pa
