-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.Ev.opOnC_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T02:38:47.151436+00:00
-- url     : https://prove2.me/submissions/545069f8-2151-46e7-ae82-722b43c8b29b

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv
import Theorems.hex_75.hex_88.Thm_Formalism_L2_Col_GFamS_Ev_opOn_comp
import Theorems.hex_3c.hex_0e.Thm_Formalism_L2_Col_GFam_Ev_opOn_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFamS.Ev
variable {F : GFamS K} {σ : K →+* ℂ} (E : F.Ev σ)
namespace Formalism.L2.Col.GFamS.Ev
theorem _root_.solution (hf : F.Free) (δ δ' : ∀ b, F.D b → F.D b)
    (hδ' : ∀ (b : F.β) (g : F.G b) (d : F.D b), δ' b (g • d) = g • δ' b d) :
    E.opOnC δ ∘ₗ E.opOnC δ' = E.opOnC fun b d => δ' b (δ b d) :=
  E.opOn_comp hf _ _ fun b g d => ⟨g, by rw [hδ'], rfl⟩
end Formalism.L2.Col.GFamS.Ev
