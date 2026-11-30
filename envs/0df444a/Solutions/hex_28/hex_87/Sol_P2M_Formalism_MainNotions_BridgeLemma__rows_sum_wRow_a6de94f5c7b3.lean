-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_sum_wRow_a6de94f5c7b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:58:47.807107+00:00
-- url     : https://prove2.me/submissions/e53062ac-fe23-4c44-9b2d-81bde643abbc

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {X}
open Classical
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (S : Finset (D.s.Pair u u')) :
    ∑ p ∈ S, X.wRow p =
      ∑ Λ ∈ Y.what₂, wRow D Y.F0 Λ * ((S.filter (fun p => X.abelian₂ (D.s.pfst p) = Λ)).card : ℕ) := by
  rw [Finset.sum_congr rfl (fun p _ => Y.wRow_eq p)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => X.abelian₂ (D.s.pfst p)) (t := Y.what₂)
    (fun p _ => Y.Lam_mem _)]
  refine Finset.sum_congr rfl (fun Λ _ => ?_)
  have hc : ∀ p ∈ S.filter (fun p => X.abelian₂ (D.s.pfst p) = Λ),
      wRow D Y.F0 (X.abelian₂ (D.s.pfst p)) = wRow D Y.F0 Λ :=
    fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
end Formalism.MainNotions.BridgeLemma₂
