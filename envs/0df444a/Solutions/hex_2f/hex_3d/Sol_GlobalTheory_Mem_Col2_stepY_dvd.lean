-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.stepY_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:29:12.362143+00:00
-- url     : https://prove2.me/submissions/66b0a87c-aabc-40fb-9a42-240571ec133b

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_89.hex_18.Thm_GlobalTheory_Mem_Col2_stabAut_inj
import Theorems.hex_b1.hex_66.Thm_Formalism_L2_Col_posStar_of_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hX : X.Ok) (R : Ranks) (hn : n ∈ gamRanks R) (b : β) (p : (stepY ST y β Λ Θ pref).D b) :
    Nat.card (MulAction.stabilizer ((stepY ST y β Λ Θ pref).G b) p) ∣ DGam X.E R :=
  (Subgroup.card_dvd_of_injective _ (stabAut_inj y β Λ Θ pref b p)).trans
    (dvd_DGam (posStar_of_ok hX) R hn p.1.1.deco.2.lat p.1.1.deco.2.uni)
end GlobalTheory.Mem.Col2
