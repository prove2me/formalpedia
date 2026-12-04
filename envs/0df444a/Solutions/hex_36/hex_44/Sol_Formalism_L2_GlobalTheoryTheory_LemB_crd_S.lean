-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.crd_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:20:42.153906+00:00
-- url     : https://prove2.me/submissions/0e7743eb-a9e4-44fc-9318-c9534bc2c74d

import Definitions.hex_7d.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_IsCrdExists
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_31.hex_be.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_CrdLBwLe
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_5c.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwG_Ld_coe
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LemB
theorem _root_.solution (T : Forms0 D u) (w : D.what₂.places.Pl) (hw : OverT D u w)
    (B : (D.mem u).C.cls 0 → GL (Fin (D.R.N 0)) D.host.E)
    (hB : ∀ c, IsLocBasis (D.mem u).A.T (Ld D u 0 (Nat.zero_le _) c : Set _) (B c))
    (x : ((D.fm u).lat 0).V) (hx : x ∈ (D.fm u).S 0 w) (c : (D.mem u).C.cls 0) :
    crd T B x c ∈ intSubm D w ((D.fm u).lam 0) := by
  have hB'' : IsLocBasis (D.what₂.places.resChar w)
      (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) (clsCrd D u 0 (Nat.zero_le _) c)) (B c) := by
    rw [← bwG_Ld_coe D u 0 (Nat.zero_le _) c]
    have hw' : D.what₂.places.resChar w = (D.mem u).A.T := hw
    rw [hw']
    exact hB c
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨P, hP, hPe⟩ := (T.val0.lat y).1 hy w c (B c) hB''
    rw [crd_eq T B (c := c) hPe]
    exact Submodule.subset_span hP
  | zero =>
    rw [show crd T B 0 c = 0 from congrFun (map_zero (crdL T B w)) c]
    exact Submodule.zero_mem _
  | add y y' _ _ hy hy' =>
    rw [show crd T B (y + y') c = crd T B y c + crd T B y' c from congrFun (crd_add T B y y') c]
    exact Submodule.add_mem _ hy hy'
  | smul r y _ hy =>
    rw [show crd T B (r • y) c = crd T B ((r : D.what₂.LL) • y) c from rfl, crd_smul T B (r : D.what₂.LL) y c]
    exact Submodule.smul_mem _ (⟨D.what₂.embLL (r : D.what₂.LL), ⟨r, r.2, rfl⟩⟩ : bwA_Ow D w) hy
end Formalism.L2.GlobalTheoryTheory.LemB
