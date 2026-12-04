-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.extUH_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:35:33.462802+00:00
-- url     : https://prove2.me/submissions/0139893f-9ea1-445c-8c15-e9ee76742b26

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (γ : UF E n) (x : Sp E N) : (extUH hN γ).1 x (Br.iL hN) = x (Br.iL hN) := by
  subst hN
  exact extE_last γ.1 x
end GlobalTheory.Mem.Col2
