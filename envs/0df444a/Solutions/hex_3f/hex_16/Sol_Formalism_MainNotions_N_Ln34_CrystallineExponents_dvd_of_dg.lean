-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CrystallineExponents.dvd_of_dg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:28:03.174794+00:00
-- url     : https://prove2.me/submissions/68dea1cc-d3cd-45e6-9aea-dc977d886f52

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
import Theorems.hex_11.hex_d2.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_LB_smulS
import Theorems.hex_e0.hex_c8.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_smulS_X_pow
import Theorems.hex_42.hex_cf.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_smulS_mul
import Theorems.hex_39.hex_3b.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_smulS_sub_cc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
variable {r : ℕ} {Fil : ℤ → Submodule LL E} (hFa : Antitone Fil) (D : Submodule LL E)
  [FiniteDimensional LL D] {e : Fin r → ℤ → E}
include hFa
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
theorem _root_.solution (a₁ : ℤ) (h₁ : D ⊓ Fil a₁ = ⊥) (he : ∀ m k, e m k ∈ D ⊓ Fil (-k))
    (hind : ∀ c : Fin r → LL, (∀ j, ∑ m, c m • e m j ∈ Fil (-j + 1)) → c = 0) :
    ∀ (k : ℕ) (g : Fin r → PowerSeries LL),
      (∀ j : ℤ, ∑ m, smulS (g m) (e m) j ∈ Fil ((k : ℤ) - j)) → ∀ m, PowerSeries.X ^ k ∣ g m := by
  have hvan : ∀ m, LB (1 - a₁) (e m) := by
    intro m k hk
    have h := Submodule.mem_inf.mp (he m k)
    have h' : e m k ∈ D ⊓ Fil a₁ :=
      Submodule.mem_inf.mpr ⟨h.1, hFa (show a₁ ≤ -k by omega) h.2⟩
    rw [h₁] at h'
    exact (Submodule.mem_bot LL).mp h'
  intro k
  induction k with
  | zero => intro g _ m; simp
  | succ k ih =>
    intro g hg
    have hk : ∀ m, PowerSeries.X ^ k ∣ g m :=
      ih g fun j => hFa (show (k : ℤ) - j ≤ ((k + 1 : ℕ) : ℤ) - j by omega) (hg j)
    choose q hq using hk
    have hshift : ∀ m i, smulS (g m) (e m) i = smulS (q m) (e m) (i - k) := by
      intro m i
      rw [hq m, smulS_mul (hvan m), smulS_X_pow ((LB_smulS (hvan m)) (q m))]
    have hc : ∀ j : ℤ, ∑ m, PowerSeries.constantCoeff (q m) • e m j ∈ Fil (-j + 1) := by
      intro j
      have h1 := hg (j + k)
      simp only [hshift, add_sub_cancel_right] at h1
      rw [show ((k + 1 : ℕ) : ℤ) - (j + k) = -j + 1 by push_cast; ring] at h1
      have h2 : ∑ m, (smulS (q m) (e m) j - PowerSeries.constantCoeff (q m) • e m j) ∈ Fil (-j + 1) :=
        Submodule.sum_mem _ fun m _ =>
          smulS_sub_cc hFa (hvan m) (fun i => (Submodule.mem_inf.mp (he m i)).2) (q m) j
      rw [Finset.sum_sub_distrib] at h2
      have h3 := Submodule.sub_mem _ h1 h2
      rwa [sub_sub_cancel] at h3
    have h0 := hind (fun m => PowerSeries.constantCoeff (q m)) hc
    intro m
    have hm : PowerSeries.constantCoeff (q m) = 0 := by
      have := congrFun h0 m
      simpa using this
    obtain ⟨q', hq'⟩ := PowerSeries.X_dvd_iff.mpr hm
    exact ⟨q', by rw [hq m, hq', pow_succ, mul_assoc]⟩
end Formalism.MainNotions.N.Ln34.CrystallineExponents
