-- Prove2me | Definitions.hex_79.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabiliserBijectiveOfFinite
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabiliserBijectiveOfFinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T19:06:29.572622+00:00
-- url     : https://prove2.me/theorems/7999be76-6058-5c63-b152-be7f3a7b450a
-- title:
--   Stabiliser Bijective Of Finite
-- statement:
--   Definitions and structural lemmas for Stabiliser Bijective Of Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/StabiliserBijectiveOfFinite.lean

import Definitions.hex_7b.hex_e8.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabiliserBijectiveOfFixed
import Definitions.hex_ae.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassInjectiveOfSelfDual
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
def StabLF (Tf : FormsTiedSym D u Ch chOf) : Prop :=
  ∀ (c : (D.fm u).clsP) (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D D.R.m le_rfl)),
    γ ∈ ((Tf.cls D.R.m le_rfl (Or.inr rfl)).stabI ((D.fm u).til c)).range →
    mulLat γ.1.1 (clsCrd D u D.R.m le_rfl ((D.fm u).til c)) = clsCrd D u D.R.m le_rfl ((D.fm u).til c) ∧
    (∀ x ∈ Ld D u D.R.m le_rfl ((D.fm u).til c), γ.1.1 *ᵥ x ∈ Ld D u D.R.m le_rfl ((D.fm u).til c)) ∧
    ∀ (v : (D.mem u).A.vT) (x : ↥(Ld D u D.R.m le_rfl ((D.fm u).til c)))
      (hx : γ.1.1 *ᵥ x.1 ∈ Ld D u D.R.m le_rfl ((D.fm u).til c)),
      (D.fm u).fv D.R.m v ((D.fm u).til c) ((Tf.lv D.R.m le_rfl).pr v _ ⟨γ.1.1 *ᵥ x.1, hx⟩) =
        (D.fm u).fv D.R.m v ((D.fm u).til c) ((Tf.lv D.R.m le_rfl).pr v _ x)
end Formalism.L2.GlobalTheoryTheory.Br


