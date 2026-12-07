-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PartialBesselProperness.pbWords_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:40:26.235477+00:00
-- url     : https://prove2.me/submissions/14b44fd4-1578-40dc-aa03-443bff9c2beb

import Definitions.hex_bb.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishKr
import Definitions.hex_58.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutoffExists
import Definitions.hex_c4.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDminNe
import Definitions.hex_ad.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LettersPassPartialBessel
import Theorems.hex_ff.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_pbF_congr_D
import Theorems.hex_d3.hex_b3.Thm_Formalism_FourierDecayAlt_P_JCx1_contDiff_Dmin
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_45.hex_17.Thm_Formalism_FourierDecayAlt_P_PBG_contDiff_Dmin
import Theorems.hex_fa.hex_03.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_cutoff_exists
import Theorems.hex_11.hex_b4.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_uwG_locSupp
import Theorems.hex_98.hex_bb.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_vLet_pb
import Theorems.hex_f1.hex_19.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_vanish_kr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_39.hex_e5.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_vLet_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PartialBesselProperness
theorem _root_.solution (Bj : B.RealPlaceData k ρ Wp Wq) (B0 : B.RealPlaceData k n Wp Wq) (e : p + ρ = n)
    (hzS : B0.z = D.castV e (liftVec k p ρ Bj.z)) (i : ℕ) (hi : i ≤ n) (H : B.Mat k n → (Wq →L[ℂ] Wp))
    (Cs : Set (B.Mat k n))
    (hL : ∀ g ∈ B.GV k n, Dmin k n B0.z B0.z' g ⟨i, by omega⟩ ≠ 0 → CapelliWordSumExpansion.Loc ⊤ H g)
    (hCs : IsCompact Cs) (hS : ∀ g ∈ B.GV k n, g ∉ Cs → H g = 0) (U : Set (B.Mat k n)) (hU : IsOpen U)
    (hD : ∀ g ∈ U, Dmin k n B0.z B0.z' g ⟨i, by omega⟩ ≠ 0) (hP : Proper Bj B0 e Cs U) :
    ∀ (w : List C.Letter) (ew : Wd.Ix (Fin w.length)), ∀ y ∈ U, y ∈ B.GV k n →
      D.uwG k n B0.z B0.z' (PBQ.pbF Bj B0 e H) i hi w ew y =
        PBQ.pbF Bj B0 e (D.uwG k n B0.z B0.z' H i hi w ew) y
  | [], _, _, _, _ => rfl
  | l :: w, ew, y, hyU, hy => by
    have ih := solution Bj B0 e hzS i hi H Cs hL hCs hS U hU hD hP w (fun a => ew a.succ)
    set H' := D.uwG k n B0.z B0.z' H i hi w (fun a => ew a.succ) with hH'
    obtain ⟨hL', hS'⟩ := uwG_locSupp B0.z B0.z' i hi hCs.isClosed hL hS w (fun a => ew a.succ)
    set c0 := Dmin k n B0.z B0.z' y ⟨i, by omega⟩ with hc0
    have hc0ne : c0 ≠ 0 := hD y hyU
    obtain ⟨Ht, hHt, hHtS, hHtE⟩ := cutoff_exists B0.z B0.z' i hi hL' hS' hc0ne
    have hDc : Continuous (fun g : B.Mat k n => Dmin k n B0.z B0.z' g ⟨i, by omega⟩) :=
      (Formalism.FourierDecayAlt.P.JCx1.contDiff_Dmin B0.z B0.z' ⟨i, by omega⟩).continuous
    set W0 := {g : B.Mat k n | dist (Dmin k n B0.z B0.z' g ⟨i, by omega⟩) c0 < ‖c0‖ / 4} with hW0
    have hW0o : IsOpen W0 := isOpen_lt (hDc.dist continuous_const) continuous_const
    have hyW0 : y ∈ W0 := by
      show dist c0 c0 < ‖c0‖ / 4
      rw [dist_self]; have := norm_pos_iff.mpr hc0ne; positivity
    have hV0o : IsOpen (U ∩ W0) := hU.inter hW0o

    have e1 : ∀ g ∈ U ∩ W0, g ∈ B.GV k n →
        D.uwG k n B0.z B0.z' (PBQ.pbF Bj B0 e H) i hi w (fun a => ew a.succ) g = PBQ.pbF Bj B0 e Ht g := by
      intro g hg hgG
      rw [ih g hg.1 hgG]
      exact pbF_congr_D Bj B0 e hzS i hi (fun g' hg' hd => (hHtE g' hg' hd).symm) hgG hg.2
    have hvK : VanishL Bj e (PBG.Kr B0 Ht) U := vanish_kr Bj B0 e hHtS hP
    show D.vLet k n B0.z B0.z' i hi l (ew 0) (D.uwG k n B0.z B0.z' (PBQ.pbF Bj B0 e H) i hi w fun a => ew a.succ) y =
      PBQ.pbF Bj B0 e (D.vLet k n B0.z B0.z' i hi l (ew 0) H') y
    rw [Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.vLet_congr B0.z B0.z' i hi l (ew 0) hV0o e1 y ⟨hyU, hyW0⟩ hy,
      vLet_pb Bj B0 e hzS hHt hCs hHtS hU hvK i hi l (ew 0) hyU hy hc0ne]
    refine pbF_congr_D Bj B0 e hzS i hi (r := ‖c0‖ / 4) (c0 := c0) (fun g hg hd => ?_) hy hyW0
    exact Formalism.FourierDecayAlt.P.SingleEntryHermitianProducts.vLet_congr B0.z B0.z' i hi l (ew 0) hW0o (fun g' hg' hg'G => hHtE g' hg'G hg') g hd hg
end Formalism.FourierDecayAlt.P.PartialBesselProperness
