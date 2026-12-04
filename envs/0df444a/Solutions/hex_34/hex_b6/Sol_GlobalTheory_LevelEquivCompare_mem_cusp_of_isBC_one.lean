-- Prove2me | solution 1 for GlobalTheory.LevelEquivCompare.mem_cusp_of_isBC_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:20:33.803018+00:00
-- url     : https://prove2.me/submissions/08bdd664-2959-4b2e-870f-9afc3f918a36

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_34.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefC
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_41.hex_db.Thm_Formalism_L2_Pj_goodEmb_ext
import Theorems.hex_c7.hex_37.Thm_Formalism_L2_Pj_laU_unfBC
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_6a.hex_db.Thm_Formalism_L2_Pj_rdU_unfBC
import Theorems.hex_ae.hex_ba.Thm_GlobalTheory_FieldBC_exists_emb_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelEquivCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.FieldBC GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ}
namespace GlobalTheory.LevelEquivCompare
theorem _root_.solution (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f' : Rul Xo c'}
    {f : Rul Xo c} (hf : f ∈ sec Xo c a n) (hf' : f' ∈ cusp Xo c' (unfBC hle U) a n)
    (h : IsBC hle f' (fun _ : Fin 1 => (1 : c'.F)) (fun _ => f)) : f ∈ cusp Xo c U a n := by
  rw [mem_cusp] at hf' ⊢
  refine ⟨hf, fun σ hσ => ?_⟩
  obtain ⟨σ', rfl⟩ := exists_emb_ext hle σ
  have := hf'.2 σ' (goodEmb_ext hle hσ rfl)
  rw [rdU_unfBC hle U σ' h, laU_unfBC, Fin.sum_univ_one, map_one, one_smul] at this
  exact this
end GlobalTheory.LevelEquivCompare
