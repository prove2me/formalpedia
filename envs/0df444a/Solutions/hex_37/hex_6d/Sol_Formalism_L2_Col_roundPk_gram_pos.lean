-- Prove2me | solution 1 for Formalism.L2.Col.roundPk_gram_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:19:58.300031+00:00
-- url     : https://prove2.me/submissions/3546cc1b-9a81-473b-ac56-2be7f22feb2a

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_7e.hex_82.Thm_Formalism_L2_Col_nd_gramKd_one
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f2.hex_96.Thm_Formalism_L2_DIV_pairPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
open ComplexOrder
variable {X : Fields}
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n))
    (σ : X.K →+* ℂ) :
    (Matrix.of fun i j : VVIdx lam => σ ((roundPk X lam L).pair (bVV X.K lam i) (bVV X.K lam j))).PosDef := by
  refine pairPos X.K X.Tau n lam (gramKd X.emb 1) σ fun τ => ?_
  rw [nd_gramKd_one, Matrix.map_one _ (map_zero _) (map_one _)]
  exact Matrix.PosDef.one
end Formalism.L2.Col
