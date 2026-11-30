-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.kappaZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:40:20.530602+00:00
-- url     : https://prove2.me/submissions/32dff66b-bc47-4898-9e4c-6b787664afa0

import Definitions.hex_f8.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_DatSmul
import Definitions.hex_ed.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Vanish
import Definitions.hex_c5.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_GVanish
import Definitions.hex_a1.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_GOdd
import Definitions.hex_2a.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_KapRam
import Definitions.hex_5a.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_HsLaw
import Definitions.hex_4c.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_KappaZero
import Theorems.hex_1c.hex_05.Thm_UpperTheory_V_Z_Sym_Loc_datSmul
import Theorems.hex_fa.hex_ed.Thm_UpperTheory_V_Z_Sym_Loc_gOdd
import Theorems.hex_2b.hex_f5.Thm_UpperTheory_V_Z_Sym_Loc_gVanish
import Theorems.hex_98.hex_56.Thm_UpperTheory_V_Z_Sym_Loc_hsLaw
import Theorems.hex_30.hex_86.Thm_UpperTheory_V_Z_Sym_Loc_kapRam
import Theorems.hex_f1.hex_65.Thm_UpperTheory_V_Z_Sym_Loc_vanish


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution : UpperTheory.V.Z.Sym.Loc.KappaZero := by
  intro O K _ _ _ _ _ Δ τ L c d m h hno
  by_cases hτ : τ ∈ (algebraMap O K).range
  · have hodd : ¬ EvenVal O (2 + τ) := fun he => by
      have := (hsLaw O K Δ L).2.1 Δ (2 + τ) L.even he
      unfold hs at this
      split_ifs at this with h'
      · obtain ⟨a, b, e⟩ := h'
        exact hno ⟨⟨a, b⟩, by rw [← e, QuadraticAlgebra.norm_def]; ring⟩
      · norm_num at this
    refine ⟨(kapRam O K Δ τ L c d m h hτ hodd).2, fun j hj χ z hz => gOdd O K Δ τ L j χ z h.reg hj ?_⟩
    have hn : QuadraticAlgebra.norm (1 + ω : Etau K τ) = 2 + τ := by
      simp [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; ring
    rwa [hz, hn]
  · have h1 : ∀ t : Kˣ, lcount O c d ((t : K) • m) = 0 := fun t => by
      by_contra h'
      exact hτ (vanish O K Δ τ L c d _ (datSmul K Δ τ c d m h t) h').1
    refine ⟨by simp [kapSum, h1], fun j hj χ z hz => ?_⟩
    by_contra h'
    exact hτ (gVanish O K Δ τ L j hj χ z (.inr hz) h')
end UpperTheory.V.Z.Sym.Loc
