-- Prove2me | solution 1 for Formalism.L2.Col.CharT.WeilTied.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:49:46.224872+00:00
-- url     : https://prove2.me/submissions/4e936058-e2b0-441b-b3b0-b382cd302e54

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Theorems.hex_e8.hex_6f.Thm_Formalism_L2_Col_owedC_exists_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
namespace CharT.WeilTied
theorem _root_.solution (hPr : Pr.Ok) {Ps Ps' : CharT X Pr} {σ₀ : X.K →+* ℂ} {xi0 : X.E}
    (h : Ps.WeilTied σ₀ xi0) (h' : Ps'.WeilTied σ₀ xi0) : Ps = Ps' := by
  obtain ⟨ψ⟩ := Ps
  obtain ⟨ψ'⟩ := Ps'
  congr 1
  funext u P
  ext c
  obtain ⟨a, rfl⟩ := owedC_exists_int (hPr.T_prime u) (card_quotient_eq_prime hPr u P) c
  obtain ⟨b, hb⟩ := owedC_exists_int (hPr.T_prime u) (card_quotient_eq_prime hPr u P)
    (redP P.1 xi0 * (a : 𝓞 X.E ⧸ P.1.asIdeal))
  exact σ₀.injective ((h u P a b hb).trans (h' u P a b hb).symm)
end CharT.WeilTied
end Formalism.L2.Col
