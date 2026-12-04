-- Prove2me | solution 1 for GlobalTheory.CuspRep.CsdUnitary.isUnitary_of_isCsd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:12:45.661427+00:00
-- url     : https://prove2.me/submissions/4fae745c-466a-4d53-8dbf-433def544299

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_e3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfIsCsd
import Theorems.hex_db.hex_25.Thm_GlobalTheory_CuspRep_CsdUnitary_isUnitary_of_inf
import Theorems.hex_43.hex_29.Thm_GlobalTheory_CuspRep_CsdUnitary_norm_chiInf
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_CuspRep_CsdUnitary_dchi_theta
import Theorems.hex_85.hex_49.Thm_GlobalTheory_CuspRep_Central_exists_hasCentral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CsdUnitary
open Central
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
namespace GlobalTheory.CuspRep.CsdUnitary
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (a : ℕ) (π : GlobalTheory.CuspRep.CG L a),
    π.IsCsd → π.IsUnitary := by
  intro L _ _ _ a π hπ
  induction π using Quotient.inductionOn with
  | _ π =>
    obtain ⟨ω, h⟩ := exists_hasCentral L a π
    refine (CG.isUnitary_mk π).2 ⟨ω, isUnitary_of_inf ω (norm_chiInf ω fun z hz => ?_), h⟩
    have h1 := dchi_theta h hπ z
    rw [hz, map_neg] at h1
    linear_combination -h1 / 2
end GlobalTheory.CuspRep.CsdUnitary
