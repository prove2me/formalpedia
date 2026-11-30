-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.case_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:11:53.706656+00:00
-- url     : https://prove2.me/submissions/f6d1e1df-7173-4a13-8dd9-b165dd4046b4

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
import Definitions.hex_fa.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage
import Theorems.hex_d1.hex_99.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_enumD_mem
import Theorems.hex_85.hex_5c.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_term_chart
import Theorems.hex_3b.hex_80.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_eps_cases
import Theorems.hex_41.hex_7e.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_dl_eq
import Theorems.hex_bf.hex_5a.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
theorem _root_.solution {S : Finset (Fin d)} {k : Fin d} (hk : k ∈ S) {a : ℕ} (g : Gam n d)
    (D : {D : Finset (E n d) // D.card = a}) (hg : good g D.1) (hT : Tset g D.1 ⊆ S) :
    ∃ ω ∈ relOm K (I0 n K S) a, omMap (incl le_top) a ω = monW K g D := by
  let Q : Submodule K (Om K (Lr K n d) a) :=
    ((relOm K (I0 n K S) a).restrictScalars K).map (omMap (incl le_top) a)
  have hfun : (fun i => (dl (enumD D i) : Ω[Lr K n d⁄K])) =
      fun i => lam K (wv k (enumD D i)) + eps K k (enumD D i) := by
    funext i
    exact dl_eq k _
  have hw : monW K g D = monL K g • exteriorPower.ιMulti (Lr K n d) a
      (fun i => lam K (wv k (enumD D i)) + eps K k (enumD D i)) :=
    congrArg (fun v => monL K g • exteriorPower.ιMulti (Lr K n d) a v) hfun
  have hm : monW K g D ∈ Q.toAddSubmonoid := by
    rw [hw]
    refine expand (monL K g) (fun e => lam K (wv k e)) (enumD D) (Sum.inr k)
      (fun i => eps K k (enumD D i)) (fun i => eps_cases k _) Q.toAddSubmonoid fun s => ?_
    obtain ⟨ω, hω, h⟩ := term_chart (K := K) hk g D.1 hg hT (fun i => if i ∈ s then enumD D i else Sum.inr k)
      (fun i => by
        by_cases hi : i ∈ s
        · exact Or.inl (by simpa [hi] using enumD_mem D i)
        · exact Or.inr (by simp [hi]))
    exact ⟨ω, hω, h⟩
  obtain ⟨ω, hω, h⟩ := hm
  exact ⟨ω, hω, h⟩
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
