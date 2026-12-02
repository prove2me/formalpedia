-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PluckerRel_proof_b51ab999c32c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:22:06.166801+00:00
-- url     : https://prove2.me/submissions/1c079d8c-f793-4e30-924e-057fb161671f

import Mathlib
import Definitions.hex_e7.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_XiPluckerRel
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_6d.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PPluckerRel
import Theorems.hex_2c.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_Inter_PluckerRelations_coord_base_7abc0b27051f
import Theorems.hex_0b.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Inter_PluckerRelations_rename_X_base_630ad48861ea
import Theorems.hex_70.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_Inter_PluckerRelations_key_71b309e14059
import Theorems.hex_00.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_multiConeMap_of_homog_3655d6d60990


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open PluckerRelations
namespace GroundTheory.Heights₂.Heights.Inter
namespace PluckerRel
theorem _root_.solution : PluckerRel.Statement := by
  intro D S
  classical
  choose d Q hQ hQ' hv using PluckerRelations.key S
  set N : ℕ := (Finset.univ.sup fun t : S.ι × S.ν × S.κ × S.κ => d t.1 t.2.1 t.2.2.1 t.2.2.2) + 1 with hN
  have hle : ∀ i l k m, d i l k m + 1 ≤ N := fun i l k m => by
    have := Finset.le_sup (f := fun t : S.ι × S.ν × S.κ × S.κ => d t.1 t.2.1 t.2.2.1 t.2.2.2)
      (Finset.mem_univ (i, l, k, m))
    simp only at this
    omega
  refine ⟨N, fun i l k m => Q i l k m * X ⟨T.YBlk.base, i⟩ ^ (N - (d i l k m + 1)), fun i l k m => ?_,
    fun i l k m => ?_⟩
  · have h := hle i l k m
    convert exHomog_mul (hQ i l k m) (exHomog_pow (exHomog_X (ι := S.YIdx) T.YBlk.base i) (N - (d i l k m + 1)))
      using 1
    funext b; cases b <;> simp; omega
  · have h := hle i l k m
    have hRF : IsMultiHomog (rename (T.yyEmb 0) (Q i l k m * X ⟨T.YBlk.base, i⟩ ^ (N - (d i l k m + 1))) :
        MRing S.WIdx) (Pi.single T.WBlk.base (N + 3)) := by
      rw [map_mul, map_pow, rename_X_base]
      convert exHomog_mul (hQ' i l k m) (exHomog_pow (exHomog_X (ι := S.WIdx) T.WBlk.base i)
        (N - (d i l k m + 1))) using 1
      funext b; cases b <;> simp; omega
    have hpl : IsMultiHomog (S.pluckerWW k m) (Pi.single T.WBlk.line0 1 + Pi.single T.WBlk.line1 1) :=
      exHomog_sub (exHomog_mul (exHomog_X (ι := S.WIdx) T.WBlk.line0 k) (exHomog_X (ι := S.WIdx) T.WBlk.line1 m))
        (exHomog_mul (exHomog_X (ι := S.WIdx) T.WBlk.line0 m) (exHomog_X (ι := S.WIdx) T.WBlk.line1 k))
    have hP : IsMultiHomog (S.g * rename (T.yyEmb 0) (Q i l k m * X ⟨T.YBlk.base, i⟩ ^ (N - (d i l k m + 1))) -
        S.h * S.pluckerWW k m * X ⟨.det, l⟩ * X ⟨.base, i⟩ ^ N)
        (T.wwDeg S.n 1 + Pi.single T.WBlk.base (N + 3)) := by
      refine exHomog_sub (exHomog_mul S.g_deg hRF) ?_
      convert exHomog_mul (exHomog_mul (exHomog_mul S.h_deg hpl) (exHomog_X (ι := S.WIdx) T.WBlk.det l))
        (exHomog_pow (exHomog_X (ι := S.WIdx) T.WBlk.base i) N) using 1
      funext b; cases b <;> simp [T.wwDeg] <;> omega
    have hF : aeval (T.wwCoord S.x S.δ S.e S.φ (S.a 0) (S.a 1)) (rename (T.yyEmb 0) (Q i l k m * X ⟨T.YBlk.base, i⟩ ^ (N - (d i l k m + 1)))) =
        algebraMap S.Ω S.Φ (S.x i ^ N * (wedgeVal S k m * S.δ l)) := by
      rw [map_mul, map_pow, rename_X_base, map_mul, map_pow, aeval_X, hv, coord_base, ← map_pow, ← map_mul]
      congr 1
      conv_rhs => rw [← Nat.sub_add_cancel h, pow_add]
      ring
    have hpv : aeval (T.wwCoord S.x S.δ S.e S.φ (S.a 0) (S.a 1)) (S.pluckerWW k m) = (S.a 1 - S.a 0) * algebraMap S.Ω S.Φ (wedgeVal S k m) := by
      simp only [ProjectiveLineBundle.pluckerWW, map_sub, map_mul, aeval_X, T.wwCoord, T.lineVal, wedgeVal]
      ring
    show _ ∈ RingHom.ker (T.multiConeMap (T.wwCoord S.x S.δ S.e S.φ (S.a 0) (S.a 1)))
    rw [RingHom.mem_ker, DiagRAux.multiConeMap_of_homog _ _ _ hP]
    suffices h0 : aeval (T.wwCoord S.x S.δ S.e S.φ (S.a 0) (S.a 1)) (S.g * rename (T.yyEmb 0) (Q i l k m * X ⟨T.YBlk.base, i⟩ ^ (N - (d i l k m + 1))) -
        S.h * S.pluckerWW k m * X ⟨.det, l⟩ * X ⟨.base, i⟩ ^ N) = 0 by
      rw [h0, C_0, zero_mul]
    rw [map_sub, map_mul (aeval _) S.g, hF]
    simp only [map_mul, map_pow, aeval_X, hpv, S.quot]
    simp only [T.wwCoord, T.diagSec]
    ring
end PluckerRel
end GroundTheory.Heights₂.Heights.Inter
