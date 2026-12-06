-- Prove2me | solution 2 for GlobalTheory.LvT.Built.Model.KerInh.nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:50:57.751865+00:00
-- url     : https://prove2.me/submissions/662c8edc-848c-4537-9464-0567544559c7

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe
import Theorems.hex_49.hex_44.Thm_GlobalTheory_LvT_Built_Model_KerInh_kk_rep
import Theorems.hex_a2.hex_db.Thm_GlobalTheory_LvT_Built_Model_KerInh_kk_eq
import Theorems.hex_41.hex_14.Thm_GlobalTheory_LvT_Built_Model_KerInh_ext_one
import Theorems.hex_02.hex_cf.Thm_Formalism_L2_Col_extV_ne_zero
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Model
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.LvT.Built.Model.KerInh
variable {D : D7} {u : D.what₂.Word} (B : Dat D u)
namespace GlobalTheory.LvT.Built.Model.KerInh
theorem _root_.solution (i : ℕ) (h0 : (B.I.S i).Free) (h1 : (B.I.S (i+1)).Free) (c : (B.I.S i).Cl) (c' : (B.I.S (i+1)).Cl)
    (hs : ∀ τ, 0 ≤ shiftOf (B.lam i) τ + B.ch.C.sSharp i τ) (ht : ∀ τ, shiftOf (B.lam (i+1)) τ = - B.ch.C.sDiv i τ) :
    ∃ k : (B' B).Ker i, Dat.KerEq k ∧ k ≠ 0 := by
  refine ⟨kk B i, kk_eq B i h0 h1 hs ht, fun e => ?_⟩
  have h := kk_rep B i h0 h1 c c' (extV _ _)
  have e' : kk B i = 0 := e
  rw [ext_one, one_smul, e'] at h
  exact extV_ne_zero _ h.symm
end GlobalTheory.LvT.Built.Model.KerInh
