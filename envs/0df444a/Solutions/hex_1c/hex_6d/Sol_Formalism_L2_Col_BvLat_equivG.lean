-- Prove2me | solution 1 for Formalism.L2.Col.BvLat_equivG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:48:48.69536+00:00
-- url     : https://prove2.me/submissions/4a425137-291b-4453-8294-387d64a17a5b

import Mathlib
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Theorems.hex_5f.hex_a1.Thm_Formalism_L2_Col_BvLat_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.LogVandermondeBounds
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) (j : ℕ) (Λ : LevFam X.E X.K (R.N j) Pr.vGs) (P : {P // P ∈ Pr.vT u})
    (g : (formGSD (colVal W u j (Pr.vT u) Pr.vGs) Λ).G) (d : (formGSD (colVal W u j (Pr.vT u) Pr.vGs) Λ).D) :
    BvLat W u j P (g • d) =
      (BvLat W u j P d).map (((formGSD (colVal W u j (Pr.vT u) Pr.vGs) Λ).ρ g).restrictScalars (𝓞 X.K)) := by
  obtain ⟨m, hm, hc⟩ := Λ.chr_root g.2
  exact (BvLat_smul W u j P (FormG.incl _ g) d).trans (map_root_smul _ _ hm hc).symm
end Formalism.L2.Col
