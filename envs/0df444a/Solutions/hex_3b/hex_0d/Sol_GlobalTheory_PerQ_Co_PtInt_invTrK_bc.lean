-- Prove2me | solution 1 for GlobalTheory.PerQ.Co.PtInt.invTrK_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:04:51.795564+00:00
-- url     : https://prove2.me/submissions/dc549df7-2872-4ab6-802b-1463dec8af76

import Definitions.hex_3a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoP
import Definitions.hex_01.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalBasisRepLatticeIntegralCoordsSpecStatement
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHermitianFormDescentCoefficientFieldStatement
import Definitions.hex_c9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocWHlatIffStatement
import Definitions.hex_92.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocWDelAtrIffStatement
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralHyperplaneFormOfLocalCoordsIntegra
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_2c.hex_6b.Thm_GlobalTheory_LvT_BuiltChain_invTrK_embGL_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.Co GlobalTheory.PerQ.Co.PtInt
namespace GlobalTheory.PerQ.Co.PtInt
theorem _root_.solution {E K ι : Type} [Field E] [Field K] (emb : ι → E →+* K) (σ : K →+* ℂ) {n : ℕ} (γ : GL (Fin n) E) :
    (fun τ => Formalism.UG.bc σ (invTrK (embGL emb γ) τ)) = invTrK (embGL (embAt σ emb) γ) := by
  funext τ
  ext a b
  have h1 := GlobalTheory.LvT.BuiltChain.invTrK_embGL_apply emb γ τ a b
  have h2 := GlobalTheory.LvT.BuiltChain.invTrK_embGL_apply (embAt σ emb) γ τ a b
  rw [h2]
  show σ (((invTrK (embGL emb γ) τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b) = _
  rw [h1]
  rfl
end GlobalTheory.PerQ.Co.PtInt
