-- Prove2me | solution 1 for GlobalTheory.LastVertexVac.om_vac_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:54:11.762423+00:00
-- url     : https://prove2.me/submissions/12ed83fe-3677-416a-a40c-9332a7c2c982

import Mathlib
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftEq
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitVacuumStandardLatticesDefinitePair
import Definitions.hex_57.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsThetaAtOfVac
import Definitions.hex_a7.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilFinitePointPreservesFockVacuum
import Definitions.hex_ba.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColShiftVacEqSmul
import Theorems.hex_44.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_selfDual
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_bf.hex_54.Thm_GlobalTheory_FockRealMove_compAt_mt_of_mem_GfC
import Theorems.hex_48.hex_04.Thm_GlobalTheory_FunObj_DefNode_inRange
import Theorems.hex_a9.hex_fe.Thm_GlobalTheory_FunObj_DefNode_selfDual
import Theorems.hex_7c.hex_08.Thm_GlobalTheory_FunObj_DefNode_sigOK
import Theorems.hex_5a.hex_c3.Thm_GlobalTheory_FunObj_DefPair_nodes
import Theorems.hex_86.hex_1b.Thm_GlobalTheory_FunObj_Std_selfDual
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_68.hex_ce.Thm_GlobalTheory_LastVertexInv_defPair_top
import Theorems.hex_43.hex_94.Thm_GlobalTheory_LastVertexInv_inRange_top
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_95.hex_c4.Thm_GlobalTheory_Member_LatSelfDual_selfDual
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_OrientedHeis_compAt_mt_of_mem_GfC
import Theorems.hex_0c.hex_dd.Thm_GlobalTheory_VacUnique_vacUniqueO
import Theorems.hex_71.hex_1b.Thm_GlobalTheory_WeilVacMove_isVacO_om
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_6e.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOrthogonality_selfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.LastVertexInv GlobalTheory.LastVertexMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.LastVertexVac
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
namespace GlobalTheory.LastVertexVac
theorem _root_.solution (S : GridChoice W U) (t : T) (j : Fin D.R.m)
    (q : GA D (G.V (.top (j : ℕ))) × GA D (G.V (.top ((j : ℕ) + 1)))) (hq1 : q.1 ∈ GfC _) (hq2 : q.2 ∈ GfC _)
    (hΛ : ∀ u, u ∈ stdLat S (.top t (j : ℕ)) ↔ ∃ u₀ ∈ stdLat S (.top t (j : ℕ)), u = actO _ _ q.1 q.2 u₀) :
    ∃ c : ℂ, W.om (.top t (j : ℕ)) q (S.Z.vac (.top t (j : ℕ))) = c • S.Z.vac (.top t (j : ℕ)) := by
  have hp : DefPair D.R.m (Pair.top t (j : ℕ)) := defPair_top t j
  have hIn : (Pair.top t (j : ℕ) : Pair T).InRange D.R.m := inRange_top t j
  have hn := hp.nodes
  have hvac : IsVacO W.ψ W.θ (G.V (.top (j : ℕ))) (G.V (.top ((j : ℕ) + 1))) (W.cart (.top (j : ℕ))) (W.cart (.top ((j : ℕ) + 1)))
      (colLat (S.N.fr (.top (j : ℕ))) : Set _) (colLat (S.N.fr (.top ((j : ℕ) + 1))) : Set _) (S.Z.vac (.top t (j : ℕ))) :=
    S.Z.vac_is _ hp
  have hW : IsWeilDatumO W.ψ (G.V (.top (j : ℕ))) (G.V (.top ((j : ℕ) + 1))) (G.chrS (.top t (j : ℕ))) (G.chrT (.top t (j : ℕ)))
      (W.om (.top t (j : ℕ))) := W.om_is _ hIn
  have hmove : IsVacO W.ψ W.θ (G.V (.top (j : ℕ))) (G.V (.top ((j : ℕ) + 1))) (W.cart (.top (j : ℕ))) (W.cart (.top ((j : ℕ) + 1)))
      (colLat (S.N.fr (.top (j : ℕ))) : Set _) (colLat (S.N.fr (.top ((j : ℕ) + 1))) : Set _)
      (W.om (.top t (j : ℕ)) (q.1, q.2) (S.Z.vac (.top t (j : ℕ)))) :=
    GlobalTheory.WeilVacMove.isVacO_om D W.ψ W.θ _ _ _ _ _ hW W.θ_is _ _ _ _ _ _ _ _ q.1 q.2
      (fun τ => by rw [GlobalTheory.FockRealMove.compAt_mt_of_mem_GfC _ _ _ hq1, Matrix.mul_one, Matrix.one_mul])
      (fun τ => by rw [GlobalTheory.FockRealMove.compAt_mt_of_mem_GfC _ _ _ hq2, Matrix.mul_one, Matrix.one_mul])
      hΛ _ hvac
  have hS1 : (G.V (.top (j : ℕ))).SigOK := hn.1.sigOK G
  have hS2 : (G.V (.top ((j : ℕ) + 1))).SigOK := hn.2.sigOK G
  have hC1 : ∀ τ, IsCartanInv (gramAt D (G.V (.top (j : ℕ))) τ) (W.cart (.top (j : ℕ)) τ) := fun τ => W.cart_is _ hn.1.inRange τ
  have hC2 : ∀ τ, IsCartanInv (gramAt D (G.V (.top ((j : ℕ) + 1))) τ) (W.cart (.top ((j : ℕ) + 1)) τ) :=
    fun τ => W.cart_is _ hn.2.inRange τ
  have hD1 : IsSelfDualC (G.V (.top (j : ℕ))) (colLat (S.N.fr (.top (j : ℕ)))) := S.N.selfDual hn.1
  have hD2 : IsSelfDualC (G.V (.top ((j : ℕ) + 1))) (colLat (S.N.fr (.top ((j : ℕ) + 1)))) := S.N.selfDual hn.2
  obtain ⟨c, -, hc⟩ := GlobalTheory.VacUnique.vacUniqueO D W.ψ W.θ hvac.1 W.θ_is _ _ _ _ hS1 hS2 hC1 hC2 _ _ hD1 hD2 _ _ hvac hmove
  exact ⟨c, hc⟩
end GlobalTheory.LastVertexVac
