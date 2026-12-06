-- Prove2me | solution 1 for GlobalTheory.Mem.Top.V4.Model.exists_muIsW_proper
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:20:51.206546+00:00
-- url     : https://prove2.me/submissions/73cec64f-c0af-41d0-b4ae-6d8e12173c95

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
import Definitions.hex_e4.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStagesClauses
import Definitions.hex_93.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHFrameDtPackPre
import Theorems.hex_bb.hex_13.Thm_GlobalTheory_Mem_BaseExt_exists_base
import Theorems.hex_71.hex_e2.Thm_GlobalTheory_Mem_PsiExist_exists_place_over
import Theorems.hex_2e.hex_c9.Thm_GlobalTheory_Mem_StagesInhab_exists_pre_hasLetters
import Theorems.hex_fc.hex_6d.Thm_GlobalTheory_Mem_Top_Inh_exists_family
import Theorems.hex_45.hex_cb.Thm_GlobalTheory_Mem_Top_TwFin_resChar_conj
import Theorems.hex_cb.hex_cb.Thm_GlobalTheory_Mem_Top_V4_Model_exists_muIsW
import Theorems.hex_dc.hex_9a.Thm_P2M_Formalism_BasicNotions_Examples__PlacesToy_prime_mem_unique_e91ad699f71a
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.BasicNotions.Examples₂
namespace PlacesToy
variable {K : Type} [Field K] [NumberField K]
end PlacesToy
end Formalism.BasicNotions.Examples₂
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.BasicNotions.Examples₂
namespace PlacesToy
variable {K : Type} [Field K] [NumberField K]
end PlacesToy
end Formalism.BasicNotions.Examples₂
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.BasicNotions.Examples₂
namespace PlacesToy
variable {K : Type} [Field K] [NumberField K]
end PlacesToy
end Formalism.BasicNotions.Examples₂
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4 GlobalTheory.Mem.Top.V4.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
variable (hH : DC.HostExQ) (hLP : LevelPrime) (hSP : SmallPrimeOne) (h2b : StandardLattice.SiegelMassRatioCM)
theorem solution : ∃ (X : Stages) (f : Fr X.B.toPre) (T : TwDat X.B) (Wt : Set X.B.places.Pl) (xi : X.C.Tup → HChar X.B.host.E),
    MuIsW X f T Wt xi ∧ (∃ w ∈ Wt, T.psi w ≠ 1) ∧ ∃ w, w ∉ Wt ∧ X.B.places.resChar w ∈ T.pl := by
  classical
  obtain ⟨P, hP, ⟨Y⟩, -⟩ := StagesInhab.exists_pre_hasLetters
  obtain ⟨f⟩ := P.nonempty_hframe Y.e_even
  obtain ⟨B, rfl, -⟩ := BaseExt.exists_base P ∅ ∅ ∅ (by simp) (by simp) (by simp)
  obtain ⟨Ξ, hΞ⟩ := Inh.exists_family _ f {2} fun _ => ∅
  obtain ⟨T, t1, -, t3, -⟩ := hΞ B rfl
  let T' : TwDat B := { T with pl := {2, 3}, off := fun w hw => T.off w (by rw [t1]; intro h; exact hw (by simp_all)) }
  have pl : ∀ l : ℕ, l.Prime → ∃ w : B.places.Pl, B.places.resChar w = l := fun l hl =>
    let ⟨w, hw⟩ := GlobalTheory.Mem.PsiExist.exists_place_over B.LL hl
    ⟨w, Examples₂.PlacesToy.prime_mem_unique w (Examples₂.PlacesToy.resCharW_prime _) hl (Examples₂.PlacesToy.resCharW_mem w) hw⟩
  obtain ⟨C, W, V, S, N, G, xi, h⟩ := exists_muIsW B hP f T' {w | B.places.resChar w = 2}
    (fun w => by simp only [Set.mem_setOf_eq, TwFin.resChar_conj]) (fun w hw => by simp_all [T'])
    (fun w hw => (T.off w (by rw [t1]; simpa using hw)).1)
  obtain ⟨w2, h2⟩ := pl 2 Nat.prime_two
  obtain ⟨w3, h3⟩ := pl 3 Nat.prime_three
  exact ⟨⟨B, C, W, V, S, N, G⟩, f, T', _, xi, h, ⟨w2, h2, t3 w2 (by simp [h2])⟩, w3, by simp [h3], by simp [T', h3]⟩
