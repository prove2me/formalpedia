-- Prove2me | solution 1 for Formalism.IndefR.CxPass.PassRep.toF_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:16:08.968509+00:00
-- url     : https://prove2.me/submissions/f06c1b15-64c1-4e4d-bfba-95d3ab1c1b2c

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_75.hex_33.Thm_Formalism_IndefR_CxPass_PassRep_toF_eq
import Theorems.hex_b3.hex_43.Thm_Formalism_IndefR_CxPass_PassRep_range_cv
import Theorems.hex_0c.hex_db.Thm_Formalism_IndefR_CxPass_PassRep_range_vE_le
import Theorems.hex_4d.hex_8c.Thm_Formalism_L2_DIV_BlockDat_range_vE_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0)
namespace Formalism.IndefR.CxPass.PassRep
theorem _root_.solution (X : Finset (G → K)) (P : Subgroup G) (ψ : P →* Kˣ) (Z : Submodule K B.S.Forms)
    (x : Fin (B.dZ ⟨X, P, ψ⟩ Z) → K) :
    ∃ y : Fin (B.dZ ⟨X, ⊥, 1⟩ Z) → K, B.toF ⟨X, ⊥, 1⟩ Z y = B.toF ⟨X, P, ψ⟩ Z x := by
  obtain ⟨hZ, hV⟩ := (range_cv B ⟨X, P, ψ⟩ Z _).1 ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := (range_cv B ⟨X, ⊥, 1⟩ Z _).2 ⟨hZ, range_vE_le B X P ψ hV⟩
  exact ⟨y, by rw [toF_eq, toF_eq, hy]⟩
end Formalism.IndefR.CxPass.PassRep
