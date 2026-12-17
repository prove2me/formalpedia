-- Prove2me | solution 1 for IdentifyControl.theorem_4_11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:10:08.014605+00:00
-- url     : https://prove2.me/submissions/d055a5f5-0a03-4e5b-ac81-8dd2532a083a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget
import Theorems.hex_90.hex_be.Thm_IdentifyControl_theorem_C_4_hard
import Theorems.hex_ee.hex_47.Thm_IdentifyControl_theorem_4_11_mem
import Theorems.hex_59.hex_f0.Thm_IdentifyControl_bundle_gadget_correct
import Theorems.hex_7c.hex_c5.Thm_IdentifyControl_bundle_polytime
import Theorems.hex_27.hex_04.Thm_IdentifyControl_budgetInst_enc_injective
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp

set_option autoImplicit false

open IdentifyControl

theorem solution :
    BudgetCoreExchange.Sigma2Complete
      (yesLang BudgetInst.enc (fun I : BudgetInst =>
        ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
          IsIdentifying (I.G.toDigraph.Xpath I.s I.t) S)) := by
  refine ⟨theorem_4_11_mem, ?_⟩
  intro Sym' _ _ L hL
  obtain ⟨f, hf, hfR⟩ := theorem_C_4_hard Sym' L hL
  obtain ⟨h, hh, hhe⟩ := bundle_polytime
  refine ⟨fun x => BudgetInst.enc (bundleInst (f x)), ?_, ?_⟩
  · have hc := CookPvsNP.polyTimeComputable_comp _ _ hf hh
    have heq : (fun x => BudgetInst.enc (bundleInst (f x))) =
        h ∘ (fun x => CompletionInst.enc (f x)) := by
      funext x; simp [Function.comp, hhe]
    rw [heq]; exact hc
  · intro x
    rw [(hfR x).2]
    simp only
    rw [bundle_gadget_correct _ (hfR x).1]
    constructor
    · intro hY; exact ⟨_, hY, rfl⟩
    · rintro ⟨J, hJ, he⟩
      rw [budgetInst_enc_injective he]; exact hJ
