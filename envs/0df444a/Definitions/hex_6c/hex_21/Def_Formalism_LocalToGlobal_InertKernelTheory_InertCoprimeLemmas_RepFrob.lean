-- Prove2me | Definitions.hex_6c.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrob
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrob
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:44:15.272713+00:00
-- url     : https://prove2.me/theorems/6c210b74-12ec-510f-b38d-d7809028b49e
-- title:
--   Rep Frob
-- statement:
--   Definitions and structural lemmas for Rep Frob, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrob.lean

import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_48.hex_0d.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_FrobeniusSqIterateTeichmuller
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_1d.Thm_Formalism_L2_G_Pend_wToC_mem_Wp
import Theorems.hex_75.hex_e6.Thm_Formalism_L2_G_Pend_witt_fraction_to_Cp_algebraMap
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert.RepFrob
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.KerInert.RepFrame
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]
theorem wToC_mem_kur (x : WW p) : Formalism.L2.G.Pend.wToC p x ∈ MaximalUnramifiedExtension p := by
  have hx := Formalism.L2.G.Pend.wToC_mem_Wp p x
  have hpp : p.Prime := Fact.out
  have hle : Subring.closure {ζ : ℂ_[p] | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ ζ ^ n = 1} ≤
      (Subfield.closure {ζ : ℂ_[p] | ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ζ ^ n = 1}).toSubring := by
    rw [Subring.closure_le]
    rintro ζ ⟨n, hn, hc, hz⟩
    exact Subfield.subset_closure ⟨n, hn, (Nat.Prime.coprime_iff_not_dvd hpp).1 hc.symm, hz⟩
  have hsub : ((Subring.closure {ζ : ℂ_[p] | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ ζ ^ n = 1} : Subring ℂ_[p]) :
      Set ℂ_[p]) ⊆ ((Subfield.closure {ζ : ℂ_[p] | ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ζ ^ n = 1} : Subfield ℂ_[p]) :
      Set ℂ_[p]) := fun y hy => hle hy
  exact closure_mono hsub hx
variable (p) in

def wK : WW p →+* MaximalUnramifiedExtension p := (Formalism.L2.G.Pend.wToC p).codRestrict (MaximalUnramifiedExtension p) wToC_mem_kur
section Tw
variable (X : Sys p) (E : Formalism.L2.G.Pend.CEmbC X.G)
def twT (v : X.Pl) (t : ℕ) : X.G.P.Qq v →+* ℂ_[p] :=
  E.iK.comp ((X.G.P.ι v).comp (X.G.P.σ v ^ t : X.G.P.Qq v ≃+* X.G.P.Qq v).toRingHom)
theorem twT_alg (v : X.Pl) (t : ℕ) (x : X.G.P.W v) :
    twT X E v t (algebraMap (X.G.P.W v) (X.G.P.Qq v) x) = Formalism.L2.G.Pend.wToC p ((sigW p)^[t] (E.rd v x)) := by
  rw [← Formalism.L2.G.Pend.witt_fraction_to_Cp_algebraMap p]
  exact E.compat v t x
theorem twT_mem (v : X.Pl) (t : ℕ) (x : X.G.P.Qq v) : twT X E v t x ∈ MaximalUnramifiedExtension p := by
  have := (X.G.P.setting v).frac_alt
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := X.G.P.W v) x
  rw [map_div₀, twT_alg, twT_alg]
  exact div_mem (wToC_mem_kur _) (wToC_mem_kur _)
def twTK (v : X.Pl) (t : ℕ) : X.G.P.Qq v →+* MaximalUnramifiedExtension p := (twT X E v t).codRestrict (MaximalUnramifiedExtension p) (twT_mem X E v t)
end Tw
section abelian₂
variable (X : Sys p) (E : Formalism.L2.G.Pend.CEmbC X.G) (D : Formalism.BasicNotions.D7)
  (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
end abelian₂
end Formalism.L2.KerInert.RepFrob
section
set_option pp.fullNames true
end


