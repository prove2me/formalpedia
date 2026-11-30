-- Prove2me | solution 1 for Formalism.L2.DIV.nb_stab_nab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:01:19.289957+00:00
-- url     : https://prove2.me/submissions/68b4843c-c009-4816-9838-913dcb8a489a

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_b4.hex_9c.Thm_Formalism_L2_DIV_nb_mem_nabW
import Theorems.hex_97.hex_78.Thm_Formalism_L2_DIV_nb_stab_gen
import Theorems.hex_60.hex_1f.Thm_Formalism_L2_DIV_nb_map_sqAct
import Theorems.hex_51.hex_5f.Thm_Formalism_BasicNotions_factSqStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
namespace Formalism.L2.DIV
theorem _root_.solution (lam : ι → DomWeight n) : NbStab lam (nabStd K lam) := by
  intro w u g hg x hx
  rw [← nb_mem_nabW] at hx ⊢
  refine nb_stab_gen (Ow w) lam _ g ?_ x hx
  rintro τ _ ⟨f0, hf0, rfl⟩
  have hg' : g τ = Formalism.UG.bc (algebraMap (Ow w) K) (u τ) := Units.ext (hg τ).symm
  refine ⟨sqAct (Ow w) n (lam τ) (u τ) f0, (factSqStable (Ow w) n (lam τ) (u τ)).1 f0 hf0, ?_⟩
  rw [hg']
  exact nb_map_sqAct (algebraMap (Ow w) K) (lam τ) (u τ) f0
end Formalism.L2.DIV
