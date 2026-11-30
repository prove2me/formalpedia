-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.Asm.lvl_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:58:18.041282+00:00
-- url     : https://prove2.me/submissions/34112033-603e-4708-a63f-135f8abd69f6

import Definitions.hex_e6.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_StepForm
import Definitions.hex_6b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnipotentBounds_UnipBLeDerUnipOne
import Theorems.hex_78.hex_19.Thm_PositivityTheory_RgUd_Form_Asm_scalAt_eq
import Theorems.hex_e2.hex_84.Thm_PositivityTheory_RgUd_Form_Asm_blkAt_comm_aDiag
import Theorems.hex_0e.hex_23.Thm_PositivityTheory_RgUd_Form_Asm_continuous_blkAt
import Theorems.hex_84.hex_91.Thm_PositivityTheory_RgUd_Form_Asm_twKer_lvl_le
import Theorems.hex_f3.hex_6d.Thm_PositivityTheory_RgUd_Form_Asm_nabs_nonneg
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin N) k) V)
variable (hψc : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψc hψ1
namespace PositivityTheory.RgUd.Form.Asm
theorem _root_.solution (hS : StepForm k) (hsm : IsSmooth π) (m : ℕ) (hm : m + 2 ≤ N) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hB : Lvl ψ π (m + 1) hm B) : ∃ B', Lvl ψ π m (by omega) B' := by
  obtain ⟨hpsd, hK, hM, hrad, hsum⟩ := hB
  obtain ⟨B', hpsd', hK', hrad', hM', hdom, hsum'⟩ := hS ψ hψc hψ1 m N hm V π hsm _ B hpsd hK hM
  refine ⟨B', hpsd', hK', ?_, ?_, ?_⟩
  · have e : ((N : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) + 1 = (N : ℝ) - m - 1 := by push_cast; ring
    rw [e] at hM'
    exact hM'
  · intro v hv
    refine (sup_le (twKer_lvl_le π ψ (m + 1)) ?_) (hrad' v hv)
    intro u hu
    exact hrad u (by rw [LinearMap.mem_ker.1 hu]; rfl)
  · intro m₂ h1 h2 z hz v
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · refine (hsum' z hz v).congr (fun i => ?_)
      rw [scalAt_eq]
      congr 1
      have e : ((i * (m + 1) * (N - (m + 1) - 1) : ℕ) : ℝ) =
          (i : ℝ) * ((m : ℝ) + 1) * ((N : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.sub_sub, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [Real.rpow_neg (nabs_nonneg z), ← e, Real.rpow_natCast]
    · have hs := hsum m₂ hlt h2 z hz v
      let K : Subgroup (GL (Fin (m + 1)) k) := (stab π v).comap (blkAt k (m + 1) N (by omega))
      have hKo : IsOpen (K : Set (GL (Fin (m + 1)) k)) :=
        (hsm v).preimage (continuous_blkAt (m + 1) N (by omega))
      obtain ⟨C, hC⟩ := hdom K hKo
      refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (hs.mul_left (max C 0))
      · exact mul_nonneg (inv_nonneg.2 (pow_nonneg (nabs_nonneg z) _)) (hpsd'.2 _)
      · have hfix : ∀ g ∈ K, π (blkAt k (m + 1) N (by omega) g) (π (aDiag k N m₂ (z ^ i)) v) =
            π (aDiag k N m₂ (z ^ i)) v := by
          intro g hg
          have hg' : π (blkAt k (m + 1) N (by omega) g) v = v := hg
          rw [← Module.End.mul_apply, ← map_mul, blkAt_comm_aDiag (m + 1) m₂ N (by omega), map_mul,
            Module.End.mul_apply, hg']
        have h3 := hC _ hfix
        have hw : 0 ≤ (nabs k z ^ (i * m₂ * (N - m₂ - 1)))⁻¹ := inv_nonneg.2 (pow_nonneg (nabs_nonneg z) _)
        have hb := hpsd.2 (π (aDiag k N m₂ (z ^ i)) v)
        calc _ ≤ (nabs k z ^ (i * m₂ * (N - m₂ - 1)))⁻¹ * (C * (B (π (aDiag k N m₂ (z ^ i)) v)
                (π (aDiag k N m₂ (z ^ i)) v)).re) := mul_le_mul_of_nonneg_left h3 hw
          _ ≤ (nabs k z ^ (i * m₂ * (N - m₂ - 1)))⁻¹ * (max C 0 * (B (π (aDiag k N m₂ (z ^ i)) v)
                (π (aDiag k N m₂ (z ^ i)) v)).re) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hb) hw
          _ = _ := by ring
end PositivityTheory.RgUd.Form.Asm
