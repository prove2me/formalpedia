-- Prove2me | solution 1 for GlobalTheory.LBC.isLBC_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:00.342125+00:00
-- url     : https://prove2.me/submissions/524a72c9-f0fd-4b2c-a5bc-1decdd28194c

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsLevelProjLevelProj
import Theorems.hex_71.hex_04.Thm_GlobalTheory_LBC_isTwInt_of_triv
import Theorems.hex_78.hex_eb.Thm_GlobalTheory_LBC_charVal_of_triv
import Theorems.hex_7a.hex_b0.Thm_GlobalTheory_LBC_twCharVal_of_triv
import Theorems.hex_35.hex_49.Thm_GlobalTheory_LBC_ofChar_one_apply
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open scoped Topology
open GlobalTheory GlobalTheory.LBC
variable {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k'] [Algebra k k']
  {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.LBC
theorem _root_.solution (s : k' ≃ₐ[k] k') (hd : 0 < Module.finrank k k') :
    IsLBC s (SmGL.ofChar (1 : GL (Fin n) k →* ℂˣ)) (SmGL.ofChar (1 : GL (Fin n) k' →* ℂˣ)) :=
  ⟨(isSmooth_ofChar_iff _).2 isSmoothChar_one, isIrreducible_ofChar _,
    (isSmooth_ofChar_iff _).2 isSmoothChar_one, isIrreducible_ofChar _, LinearMap.id,
    isTwInt_of_triv s hd ofChar_one_apply, fun g' _ γ _ =>
      ⟨1, twCharVal_of_triv s ofChar_one_apply g', charVal_of_triv ofChar_one_apply γ⟩⟩
end GlobalTheory.LBC
