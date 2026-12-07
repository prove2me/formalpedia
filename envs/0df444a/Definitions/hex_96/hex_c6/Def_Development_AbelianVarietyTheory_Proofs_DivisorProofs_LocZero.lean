-- Prove2me | Definitions.hex_96.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:43:21.72335+00:00
-- url     : https://prove2.me/theorems/96c652e4-7971-5f20-bba1-d1faf9e15176
-- title:
--   Loc Zero
-- statement:
--   Definitions and structural lemmas for Loc Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocZero.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_7e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityUnitaryGroupWPairVW
import Definitions.hex_3a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunctionStatement
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.InertAvg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Grp
variable {n : ℕ} {W : Spc F E n}
end Grp
section Loc
variable {a a' : ℕ} {B : Base F E} (G : Geo σ a a') {X : Chars F E}
open Classical in

def loc (om : Rep σ G.V G.W) (v : Pl F) (h : UA σ G.W.J) (φ : (Fin a × Fin (a + a') → Fv F v) → ℂ) :
    (Fin a × Fin (a + a') → Fv F v) → ℂ :=
  if hx : ∃ φ₁ ∈ SB (Fin a × Fin (a + a') → Fv F v), Acts (evFin F v) (om (1, h)) φ φ₁ then hx.choose else 0
variable {G} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
end Loc
end GlobalTheory.InertAvg


