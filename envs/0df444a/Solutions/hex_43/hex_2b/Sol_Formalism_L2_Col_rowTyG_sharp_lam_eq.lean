-- Prove2me | solution 1 for Formalism.L2.Col.rowTyG_sharp_lam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:56:49.211024+00:00
-- url     : https://prove2.me/submissions/37bf5093-11cc-47fd-be7d-fda7c88f34b4

import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
import Theorems.hex_1a.hex_93.Thm_Formalism_L2_Col_gll_t_pos
import Theorems.hex_f9.hex_48.Thm_Formalism_L2_Col_gll_Nm
import Theorems.hex_9d.hex_db.Thm_Formalism_L2_Col_glm_lamGen
import Theorems.hex_3c.hex_54.Thm_Formalism_L2_Col_rowLevel_unipotent_character
import Theorems.hex_9b.hex_de.Thm_Formalism_L2_Col_rowLevel_unipotent_group
import Theorems.hex_65.hex_17.Thm_Formalism_L2_Col_rowTyG_sharp_H


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
open Formalism.L2.Forms (InJ aOf skipOf fcOf)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {k' : Type} [Field k']
namespace Formalism.L2.Col
theorem _root_.solution (w : Pr.vGs) (e : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* k') (σ₀ : X.K →+* ℂ)
    (M : GL (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)) (hM : M ∈ (rowTyG Ch (rPsharp Ch) w).H) :
    σ₀ (((rowTyG Ch (rPsharp Ch) w).lam ⟨M, hM⟩ : X.Kˣ) : X.K) =
      Formalism.L2.Forms.lamJ (glmPsi e σ₀ (Ch.psi0 w)) (fun s => glmChi e σ₀ (extChi (fun s => Ch.chi s w) s)) R.r R.t R.m (R.N R.m)
        ((M : Matrix (Fin (R.N R.m - 1)) (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)).map e) := by
  have h2 : M ∈ HJsharp (𝓞 X.E ⧸ w.1.asIdeal) (R.N R.m - 1) R.k R.r R.t R.m := (rowTyG_sharp_H Ch w) ▸ hM
  have h0 : M ∈ (rowTyG Ch (rP0 Ch) w).H := by rw [rowLevel_unipotent_group]; exact h2.1
  have e1 : (rowTyG Ch (rPsharp Ch) w).lam ⟨M, hM⟩ = (rowTyG Ch (rP0 Ch) w).lam ⟨M, h0⟩ := rfl
  rw [e1, rowLevel_unipotent_character Ch w M h0 h2.1]
  refine glm_lamGen e σ₀ _ _ (Finset.range (R.r - 1)) (gll_t_pos R) (by rw [gll_Nm]; omega) (fun x hx => ?_) ⟨M, h2.1⟩
  rw [Finset.mem_range]
  constructor
  · intro _; rw [gll_Nm]; omega
  · intro _; omega
end Formalism.L2.Col
