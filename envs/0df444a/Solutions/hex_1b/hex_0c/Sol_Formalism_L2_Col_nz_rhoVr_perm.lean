-- Prove2me | solution 1 for Formalism.L2.Col.nz_rhoVr_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:44:02.012802+00:00
-- url     : https://prove2.me/submissions/87000dc7-5aed-434b-8f7f-aa38bd1a759d

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Theorems.hex_22.hex_65.Thm_Formalism_L2_Col_nz_rhoK_perm
import Theorems.hex_50.hex_1e.Thm_Formalism_L2_Col_nz_embGL_perm
import Theorems.hex_97.hex_f2.Thm_Formalism_L2_Col_nz_invTrK_perm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable {E : Type} [Field E] (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ} (emb : ι → E →+* K)
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) (s : Equiv.Perm (Fin n)) (h1 : ∀ τ x, (lam τ).w (s x) = (lam τ).w x)
    (h2 : ∀ x, s x ≠ x → Even (∑ τ, (lam τ).w x)) :
    rhoVr emb lam (permGL E s) (nzExt K lam) = nzExt K lam := by
  show rhoK lam (invTrK (embGL emb (permGL E s))) (nzExt K lam) = nzExt K lam
  rw [nz_embGL_perm, nz_invTrK_perm]
  exact nz_rhoK_perm K lam s h1 h2
end Formalism.L2.Col
