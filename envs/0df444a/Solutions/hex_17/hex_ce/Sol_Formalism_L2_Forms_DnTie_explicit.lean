-- Prove2me | solution 1 for Formalism.L2.Forms.DnTie.explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:41.644932+00:00
-- url     : https://prove2.me/submissions/f6ebc81e-7a0b-4201-886d-4c25911b1abb

import Definitions.hex_9b.hex_10.Def_Formalism_LocalToGlobal_HermitianForms_PrkSmul
import Definitions.hex_f2.hex_b9.Def_Formalism_LocalToGlobal_HermitianForms_Transport
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_f3.hex_ee.Def_Formalism_LocalToGlobal_HermitianForms_TransportT
import Theorems.hex_87.hex_a7.Thm_Formalism_L2_Forms_AdFun_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {A : AtTTied u} {i : ℕ} {hi : i ≤ D.R.m}
set_option maxHeartbeats 4000000
namespace Formalism.L2.Forms
namespace DnTie
theorem _root_.solution {P : LvTied u A i hi} {K : ClsTied u i hi} {W : ValTied u A.eV i hi K} (h : DnTie P K W)
    (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v c)) (hg0 : g ≠ 0) :
    ∃ (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi)) (κ : K.lev.U), ∀ f ∈ AdFun K.lev (embT D), ∀ s s',
      IsTr (atInf (embT D) γ.1.1) (W.eY s') (W.eY s) →
      (D.fm u).dnT i v c g (fun s => f (K.y ((D.fm u).dn i v c g)) (W.eY s)) s =
        (((K.lev.chi κ)⁻¹ : ℂˣ) : ℂ) * f (K.y ((D.fm u).dn i v c g)) (W.eY s') := by
  obtain ⟨γ, η, κ, _, heq, _, _, htr⟩ := h v c g hg0
  refine ⟨γ, κ, fun f hf s s' hs => ?_⟩
  rw [htr f hf]
  exact AdFun_transport K.lev (embT D) f hf γ.1 γ.2 (K.y c * η) _ κ heq _ _ hs
end DnTie
end Formalism.L2.Forms
