-- Prove2me | solution 1 for Formalism.L2.Forms.UpTie.explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:43.194804+00:00
-- url     : https://prove2.me/submissions/8d85b29a-733b-4bc4-88c0-f031bef47248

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
namespace UpTie
theorem _root_.solution {P : LvTied u A i hi} {K : ClsTied u i hi} {W : ValTied u A.eV i hi K} (h : UpTie P K W)
    (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) (z : ↥(Ld D u i hi c)) (hz : (D.fm u).fv i v c (P.pr v c z) = 1) :
    ∃ (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi)) (κ : K.lev.U), ∀ g ∈ AdFun K.lev (embT D), ∀ s s',
      IsTr (atInf (embT D) γ.1.1) (W.eY s') (W.eY s) →
      (D.fm u).upT i v c (P.pr v c z) (fun s => g (K.y ((D.fm u).up i v c (P.pr v c z))) (W.eY s)) s =
        (((K.lev.chi κ)⁻¹ : ℂˣ) : ℂ) * g (K.y ((D.fm u).up i v c (P.pr v c z))) (W.eY s') := by
  obtain ⟨γ, η, κ, _, heq, _, _, _, htr⟩ := h v c z hz
  refine ⟨γ, κ, fun g hg s s' hs => ?_⟩
  rw [htr g hg]
  exact AdFun_transport K.lev (embT D) g hg γ.1 γ.2 (K.y c * η) _ κ heq _ _ hs
end UpTie
end Formalism.L2.Forms
