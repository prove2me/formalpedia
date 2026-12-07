-- Prove2me | solution 1 for UpperTheory.V.Ws.Gys.cupEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:05.161082+00:00
-- url     : https://prove2.me/submissions/a6e67f15-84f7-4890-a39c-ac1ca60eeb0a

import Definitions.hex_8c.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CoefFacts
import Definitions.hex_a6.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CupRaw
import Definitions.hex_98.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_OpenKer
import Definitions.hex_d4.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CupNorm
import Definitions.hex_87.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CupSwap
import Definitions.hex_ce.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_SuppMMono
import Definitions.hex_7a.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_DataAl
import Definitions.hex_e3.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_RootCharactersNeOneAtBasepoint
import Definitions.hex_84.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ContResQ
import Definitions.hex_7e.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_GysinPsOf
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_PadicCocycleLift_IsCocycleThree_sub
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_97.hex_40.Thm_UpperTheory_V_Ws_Gys_coefFacts
import Theorems.hex_3f.hex_e9.Thm_UpperTheory_V_Ws_Gys_cupNorm
import Theorems.hex_ef.hex_ea.Thm_UpperTheory_V_Ws_Gys_cupRaw
import Theorems.hex_5b.hex_6c.Thm_UpperTheory_V_Ws_Gys_gysT
import Theorems.hex_33.hex_c1.Thm_UpperTheory_V_Ws_Tower_Next_sub
import Theorems.hex_22.hex_91.Thm_UpperTheory_V_Ws_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws.Gys
theorem _root_.solution (P : CohomologyHyp) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
    (D : Raw Ω c) (T : Tower D) (hT : T.Fit) (k : Type) [Field k] (a : c.O →+* k) (ha : ∀ x ∈ maximalIdeal c.O, a x = 0)
    (W : Finset ℕ) (hW : ∀ w ∈ W, w.Prime ∧ T.Splits w) (w w' : ℤ × ℤ) (h1 : a ((T.fr W).rt w T.g0) ≠ 1)
    (h2 : a ((T.fr W).rt (w + w') T.g0) ≠ 1) (J : Type) [Finite J] (y : J → G T.F Ω → k)
    (hy : ∀ j, (T.fr W).Coc a w' (y j) ∧ y j T.g0 = 0) :
    ∃ W' : Finset ℕ, W ⊆ W' ∧ (∀ w ∈ W', w.Prime ∧ T.Splits w) ∧ (∀ j, (T.fr W').Coc a w' (y j)) ∧
      ∃ (x : G T.F Ω → k) (m : T.ι → k), (T.fr W').Coc a w x ∧ x T.g0 = 0 ∧ (T.fr W').LocTriv a w x m ∧ (∃ g, x g ≠ 0) ∧
        ∀ j, ∃ z, (T.fr W').Cup a w w' x (y j) z m ∧ z T.g0 = 0 := by
  obtain ⟨hc, hf⟩ := Gys.coefFacts c k a ha
  have hD : D.Good := hT.2.elim (fun h => h.1.1) fun h => h.1.1
  have ok := fun W => (std P D T hT W c le_rfl).2 k a ha
  obtain ⟨N', hN, x, m, hx, hm, ⟨g, g1, g2⟩, hz⟩ := Gys.cupRaw (T.fr W) a l hf (ok W) _ (Gys.gysT P D T hD W hW) w w' J y
    fun j => (hy j).1
  have hs := hN.sub
  obtain ⟨W', s1, s2, rfl⟩ := hN
  have hy' : ∀ j, (T.fr W').Coc a w' (y j) := fun j => ⟨(hy j).1.lc, (hy j).1.coc, fun g hg => (hy j).1.kill g (hs hg)⟩
  obtain ⟨x', m', b1, b2, b3, b4, b5⟩ := Gys.cupNorm (T.fr W') a (ok W') w w' h1 h2 J y (fun j => ⟨hy' j, (hy j).2⟩) x m hx hm hz
  exact ⟨W', s1, s2, hy', x', m', b1, b2, b3, ⟨g, (b4 g g1).symm ▸ g2⟩, b5⟩
end UpperTheory.V.Ws.Gys
